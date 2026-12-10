mod blake2b;
mod keccak;
mod sha256;
mod sha512;
mod skein;

use std::hint::black_box;
use std::time::{Duration, Instant};

fn xor32(a: [u8; 32], b: [u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for i in 0..32 {
        out[i] = a[i] ^ b[i];
    }
    out
}

/// Fixed nothing-up-my-sleeve public parameters for unkeyed inner permutations.
const FIXED_SHA512_BLK: [u8; 128] = [0x5A; 128];
const FIXED_TF_KEY: [u64; 8] = sha512::IV;
const FIXED_TF_TWEAK: [u64; 2] = [0x5045_524D_434F_4D42, 0x0000_0000_0000_0001];

/// Arthur Breitman's 4-way salted XOR combiner (SHA-256 + SHA3-256 + BLAKE2b-256 + Skein-512-256).
/// Uses a stack buffer (zero heap allocation) for lengths <= 1024 bytes.
fn salted_xor_sha256(data: &[u8], use_hw: bool) -> [u8; 32] {
    let mut stack = [0u8; 1040];
    let n = data.len();
    stack[..n].copy_from_slice(data);

    stack[n..n + 4].copy_from_slice(b"sha2");
    let h1 = sha256::hash(&stack[..n + 4], use_hw);

    stack[n..n + 4].copy_from_slice(b"sha3");
    let h2 = keccak::sha3_256(&stack[..n + 4], use_hw);

    stack[n..n + 7].copy_from_slice(b"blake2b");
    let h3 = blake2b::blake2b_256(&stack[..n + 7]);

    stack[n..n + 5].copy_from_slice(b"skein");
    let h4 = skein::skein_512_256(&stack[..n + 5]);

    xor32(xor32(h1, h2), xor32(h3, h4))
}

/// Same 4-way salted XOR combiner using SHA-512 (truncated to 256 bits) instead of SHA-256.
fn salted_xor_sha512(data: &[u8], use_hw: bool) -> [u8; 32] {
    let mut stack = [0u8; 1040];
    let n = data.len();
    stack[..n].copy_from_slice(data);

    stack[n..n + 4].copy_from_slice(b"sha2");
    let h1_full = sha512::hash(&stack[..n + 4], use_hw);
    let h1: [u8; 32] = h1_full[..32].try_into().unwrap();

    stack[n..n + 4].copy_from_slice(b"sha3");
    let h2 = keccak::sha3_256(&stack[..n + 4], use_hw);

    stack[n..n + 7].copy_from_slice(b"blake2b");
    let h3 = blake2b::blake2b_256(&stack[..n + 7]);

    stack[n..n + 5].copy_from_slice(b"skein");
    let h4 = skein::skein_512_256(&stack[..n + 5]);

    xor32(xor32(h1, h2), xor32(h3, h4))
}

/// 2-way salted XOR combiner (SHA-512 truncated to 256 bits XOR Skein-512-256).
/// Direct 2-family baseline for the width-matched 2x512b sequential pair (SHA-512 + Threefish-512).
fn salted_xor2_sha512_skein(data: &[u8], use_hw: bool) -> [u8; 32] {
    let mut stack = [0u8; 1040];
    let n = data.len();
    stack[..n].copy_from_slice(data);

    stack[n..n + 4].copy_from_slice(b"sha2");
    let h1_full = sha512::hash(&stack[..n + 4], use_hw);
    let h1: [u8; 32] = h1_full[..32].try_into().unwrap();

    stack[n..n + 5].copy_from_slice(b"skein");
    let h2 = skein::skein_512_256(&stack[..n + 5]);

    xor32(h1, h2)
}

/// 2-way XOR combiner with zero block-spill (models precomputed IV / Skein personalization
/// domain separation, keeping both SHA-512 and Skein-512-256 at their exact 64-byte input cost:
/// 1 SHA-512 block + 2 Threefish-512 calls).
fn xor2_sha512_skein_nospill(data: &[u8], use_hw: bool) -> [u8; 32] {
    let h1_full = sha512::hash(data, use_hw);
    let h1: [u8; 32] = h1_full[..32].try_into().unwrap();
    let h2 = skein::skein_512_256(data);
    xor32(h1, h2)
}

/// Single-wrapper sequential unwrapped permutation step (1 call per family:
/// SHA-512 inner perm + Threefish-512 + BLAKE2b inner perm + Keccak-f[1600]).
/// Absorbs 128-byte blocks into a 1600-bit sponge (rate = 128B = 1024b, cap = 576b).
/// NOTE: Demonstrates raw unwrapped HW speed; applying narrower 512b/1024b permutations
/// to sub-slices of a 1600b state is subject to Trap B (lane-parallel obstruction) if
/// Keccak-f[1600] is trapdoored.
fn seq_perm_4_single_call(data: &[u8], use_hw: bool) -> [u8; 32] {
    const RATE: usize = 128;
    let mut state = [0u64; 25];
    let zero_m16 = [0u64; 16];

    let apply_step = |st: &mut [u64; 25]| {
        let mut s8: [u64; 8] = st[0..8].try_into().unwrap();
        sha512::perm_best(&mut s8, &FIXED_SHA512_BLK, use_hw);
        skein::threefish512_perm(&mut s8, &FIXED_TF_KEY, &FIXED_TF_TWEAK);
        st[0..8].copy_from_slice(&s8);

        let mut s16: [u64; 16] = st[0..16].try_into().unwrap();
        blake2b::perm(&mut s16, &zero_m16);
        st[0..16].copy_from_slice(&s16);

        keccak::perm_best(st, use_hw);
    };

    let mut offset = 0;
    while offset + RATE <= data.len() {
        for i in 0..16 {
            state[i] ^= u64::from_le_bytes(
                data[offset + 8 * i..offset + 8 * i + 8].try_into().unwrap(),
            );
        }
        apply_step(&mut state);
        offset += RATE;
    }
    let rem = data.len() - offset;
    let mut blk = [0u8; RATE];
    blk[..rem].copy_from_slice(&data[offset..]);
    blk[rem] ^= 0x06;
    blk[RATE - 1] ^= 0x80;
    for i in 0..16 {
        state[i] ^= u64::from_le_bytes(blk[8 * i..8 * i + 8].try_into().unwrap());
    }
    apply_step(&mut state);

    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    out
}

/// Unkeyed width-matched 512-bit sequential permutation:
///   Q(S) = Feistel_R(Keccak-f) ∘ Feistel_R(BLAKE2b) ∘ Threefish-512 ∘ SHA-512-perm
/// Every component is a provably bijective unkeyed 512-bit permutation on the ENTIRE
/// 512-bit state `S` (no partial-block message absorption!).
/// - `feistel_rounds = 4`: Luby-Rackoff (1988) SPRP minimum against chosen-ciphertext queries.
/// - `feistel_rounds = 6`: Minimum unbroken threshold past the 5-round indifferentiability
///   attack (CPS); provable full indifferentiability requires 8-10+ rounds (Dai-Steinberger 2016).
#[inline]
fn perm_512_feistel(state: &mut [u64; 8], feistel_rounds: u64, use_hw: bool) {
    // 1. Unkeyed 80-round SHA-512 inner permutation (512-bit bijection, HW SHA512H)
    sha512::perm_best(state, &FIXED_SHA512_BLK, use_hw);
    // 2. Unkeyed 72-round Threefish-512 permutation (512-bit bijection)
    skein::threefish512_perm(state, &FIXED_TF_KEY, &FIXED_TF_TWEAK);

    let mut l: [u64; 4] = state[0..4].try_into().unwrap();
    let mut r: [u64; 4] = state[4..8].try_into().unwrap();

    // 3. R-round Feistel-512 with BLAKE2b round function (512-bit bijection)
    for round in 0..feistel_rounds {
        let mut m = [0u64; 16];
        m[0..4].copy_from_slice(&r);
        m[4] = round ^ 0x424C_4B32_4645_4953;
        let mut v = [0u64; 16];
        v[0..8].copy_from_slice(&blake2b::IV);
        v[8..16].copy_from_slice(&blake2b::IV);
        v[12] ^= round;
        blake2b::perm(&mut v, &m);
        let mut next_r = [0u64; 4];
        for i in 0..4 {
            next_r[i] = l[i] ^ v[i] ^ v[i + 8];
        }
        l = r;
        r = next_r;
    }

    // 4. R-round Feistel-512 with Keccak-f[1600] round function (512-bit bijection)
    for round in 0..feistel_rounds {
        let mut ks = [0u64; 25];
        ks[0..4].copy_from_slice(&r);
        ks[4] = round ^ 0x4B45_434B_4645_4953;
        keccak::perm_best(&mut ks, use_hw);
        let mut next_r = [0u64; 4];
        for i in 0..4 {
            next_r[i] = l[i] ^ ks[i];
        }
        l = r;
        r = next_r;
    }

    state[0..4].copy_from_slice(&l);
    state[4..8].copy_from_slice(&r);
}

/// Unkeyed width-matched 2-family 512-bit sequential permutation:
///   Q_2(S) = Threefish-512 ∘ SHA-512-perm
/// Zero Feistel overhead because both inner permutations are natively 512 bits.
#[inline]
fn perm_512_native_pair(state: &mut [u64; 8], use_hw: bool) {
    sha512::perm_best(state, &FIXED_SHA512_BLK, use_hw);
    skein::threefish512_perm(state, &FIXED_TF_KEY, &FIXED_TF_TWEAK);
}

/// Standard 512-bit Sponge (rate = 32 B = 256 bits, capacity = 32 B = 256 bits, pad10*1)
/// over any unkeyed 512-bit permutation `perm_fn`.
/// Every bit of the message is XORed into `state[0..4]` BEFORE calling `perm_fn`, so
/// 1-of-k security holds even if k-1 components are replaced by the identity permutation.
fn sponge_512<F: FnMut(&mut [u64; 8])>(data: &[u8], mut perm_fn: F) -> [u8; 32] {
    const RATE: usize = 32;
    let mut state = [0u64; 8];
    let mut offset = 0;
    while offset + RATE <= data.len() {
        for i in 0..4 {
            state[i] ^= u64::from_le_bytes(
                data[offset + 8 * i..offset + 8 * i + 8].try_into().unwrap(),
            );
        }
        perm_fn(&mut state);
        offset += RATE;
    }
    let rem = data.len() - offset;
    let mut blk = [0u8; RATE];
    blk[..rem].copy_from_slice(&data[offset..]);
    blk[rem] ^= 0x06;
    blk[RATE - 1] ^= 0x80;
    for i in 0..4 {
        state[i] ^= u64::from_le_bytes(blk[8 * i..8 * i + 8].try_into().unwrap());
    }
    perm_fn(&mut state);

    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    out
}

/// Fixed-size 64-byte (512-bit) single-permutation feed-forward (DM/MMO-style) 2-to-1
/// compression for PQ Merkle tree internal nodes: `Trunc_256(Q(IV ^ m) ^ m)`.
/// Absorbs all 64 bytes into the 512-bit state BEFORE invoking the unkeyed permutation `Q`,
/// so 1 single call of `Q` suffices for a 64-byte Merkle node while preserving full 1-of-k security.
fn mmo_512_fixed64<F: FnMut(&mut [u64; 8])>(msg64: &[u8; 64], mut perm_fn: F) -> [u8; 32] {
    let mut m = [0u64; 8];
    let mut state = sha512::IV;
    for i in 0..8 {
        m[i] = u64::from_le_bytes(msg64[8 * i..8 * i + 8].try_into().unwrap());
        state[i] ^= m[i];
    }
    perm_fn(&mut state);
    for i in 0..8 {
        state[i] ^= m[i];
    }
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    out
}

/// CPU turbo-frequency warmup before any measurements.
fn global_warmup(use_hw: bool) {
    let start = Instant::now();
    let msg = [0x3Cu8; 64];
    let mut acc = [0u8; 32];
    while start.elapsed() < Duration::from_millis(250) {
        acc = xor32(acc, salted_xor_sha256(black_box(&msg), use_hw));
    }
    black_box(acc);
}

/// Measure median latency (ns / op) across 7 independent trials after per-target warmup.
fn bench_median_ns<F: FnMut(&[u8]) -> [u8; 32]>(mut f: F, input: &[u8], iters: usize) -> f64 {
    const TRIALS: usize = 7;
    let mut acc = [0u8; 32];
    for _ in 0..(iters / 5).max(500) {
        acc = xor32(acc, f(black_box(input)));
    }
    black_box(acc);

    let mut samples = [0.0f64; TRIALS];
    for sample in &mut samples {
        let t0 = Instant::now();
        for _ in 0..iters {
            acc = xor32(acc, f(black_box(input)));
        }
        let elapsed = t0.elapsed();
        black_box(acc);
        *sample = elapsed.as_nanos() as f64 / iters as f64;
    }
    samples.sort_by(|a, b| a.total_cmp(b));
    samples[TRIALS / 2]
}

/// Measure median latency (ns / unit) across 7 independent trials for a batch operation
/// processing `units` items per call.
fn bench_batch_median_ns<F: FnMut() -> [u8; 32]>(mut f: F, units: usize, rounds: usize) -> f64 {
    const TRIALS: usize = 7;
    let mut acc = [0u8; 32];
    for _ in 0..(rounds / 4).max(8) {
        acc = xor32(acc, f());
    }
    black_box(acc);

    let mut samples = [0.0f64; TRIALS];
    for sample in &mut samples {
        let t0 = Instant::now();
        for _ in 0..rounds {
            acc = xor32(acc, f());
        }
        let elapsed = t0.elapsed();
        black_box(acc);
        *sample = elapsed.as_nanos() as f64 / (rounds * units) as f64;
    }
    samples.sort_by(|a, b| a.total_cmp(b));
    samples[TRIALS / 2]
}

fn hash_batch_parallel<F>(nodes: &[[u8; 64]], out: &mut [[u8; 32]], threads: usize, f: F)
where
    F: Fn(&[u8; 64]) -> [u8; 32] + Sync,
{
    let n = nodes.len();
    let t = threads.max(1).min(n);
    if t == 1 {
        for (dst, src) in out.iter_mut().zip(nodes.iter()) {
            *dst = f(src);
        }
        return;
    }
    let chunk = (n + t - 1) / t;
    std::thread::scope(|s| {
        let f_ref = &f;
        for (out_chunk, in_chunk) in out.chunks_mut(chunk).zip(nodes.chunks(chunk)) {
            s.spawn(move || {
                for (dst, src) in out_chunk.iter_mut().zip(in_chunk.iter()) {
                    *dst = f_ref(src);
                }
            });
        }
    });
}

fn xor2_batch_two_pass(nodes: &[[u8; 64]], out: &mut [[u8; 32]], use_hw: bool) {
    let mut buf = [0u8; 69];
    for (dst, src) in out.iter_mut().zip(nodes.iter()) {
        buf[..64].copy_from_slice(src);
        buf[64..68].copy_from_slice(b"sha2");
        let h1 = sha512::hash(&buf[..68], use_hw);
        dst.copy_from_slice(&h1[..32]);
    }
    for (dst, src) in out.iter_mut().zip(nodes.iter()) {
        buf[..64].copy_from_slice(src);
        buf[64..69].copy_from_slice(b"skein");
        let h2 = skein::skein_512_256(&buf[..69]);
        *dst = xor32(*dst, h2);
    }
}

fn xor2_batch_split_2t(
    nodes: &[[u8; 64]],
    tmp_a: &mut [[u8; 32]],
    tmp_b: &mut [[u8; 32]],
    out: &mut [[u8; 32]],
    use_hw: bool,
) {
    std::thread::scope(|s| {
        s.spawn(|| {
            let mut buf = [0u8; 68];
            for (dst, src) in tmp_a.iter_mut().zip(nodes.iter()) {
                buf[..64].copy_from_slice(src);
                buf[64..68].copy_from_slice(b"sha2");
                let h1 = sha512::hash(&buf, use_hw);
                dst.copy_from_slice(&h1[..32]);
            }
        });
        s.spawn(|| {
            let mut buf = [0u8; 69];
            for (dst, src) in tmp_b.iter_mut().zip(nodes.iter()) {
                buf[..64].copy_from_slice(src);
                buf[64..69].copy_from_slice(b"skein");
                *dst = skein::skein_512_256(&buf);
            }
        });
    });
    for i in 0..nodes.len() {
        out[i] = xor32(tmp_a[i], tmp_b[i]);
    }
}

fn main() {
    #[cfg(target_arch = "aarch64")]
    let has_sha2 = std::arch::is_aarch64_feature_detected!("sha2");
    #[cfg(target_arch = "aarch64")]
    let has_sha3 = std::arch::is_aarch64_feature_detected!("sha3");
    #[cfg(not(target_arch = "aarch64"))]
    let (has_sha2, has_sha3) = (false, false);

    let use_hw = has_sha2 && has_sha3;
    global_warmup(use_hw);

    println!(
        "Arch: {} | ARMv8 sha2={} sha3/sha512={} | Timing: median of 7 trials",
        std::env::consts::ARCH,
        has_sha2,
        has_sha3
    );

    // 1. Raw single-call inner permutation latency (HW vs portable)
    println!("\n=== 1. Raw Unwrapped Inner Permutation Latency (ns / call) ===");
    let iters_perm = 100_000;
    let blk64 = [0x42u8; 64];
    let blk128 = [0x42u8; 128];
    let m16 = [0x4242_4242_4242_4242u64; 16];

    let mut st_s256 = sha256::IV;
    let t_s256_sw = bench_median_ns(|_| { sha256::perm_portable(&mut st_s256, &blk64); [st_s256[0] as u8; 32] }, &blk64, iters_perm);
    let t_s256_hw = bench_median_ns(|_| { sha256::perm_best(&mut st_s256, &blk64, has_sha2); [st_s256[0] as u8; 32] }, &blk64, iters_perm);

    let mut st_s512 = sha512::IV;
    let t_s512_sw = bench_median_ns(|_| { sha512::perm_portable(&mut st_s512, &blk128); [st_s512[0] as u8; 32] }, &blk128, iters_perm);
    let t_s512_hw = bench_median_ns(|_| { sha512::perm_best(&mut st_s512, &blk128, has_sha3); [st_s512[0] as u8; 32] }, &blk128, iters_perm);

    let mut st_kec = [0x11u64; 25];
    let t_kec_sw = bench_median_ns(|_| { keccak::perm_portable(&mut st_kec); [st_kec[0] as u8; 32] }, &blk64, iters_perm);
    #[cfg(target_arch = "aarch64")]
    let t_kec_hw = if has_sha3 {
        bench_median_ns(|_| { unsafe { keccak::perm_hw(&mut st_kec) }; [st_kec[0] as u8; 32] }, &blk64, iters_perm)
    } else {
        t_kec_sw
    };
    #[cfg(not(target_arch = "aarch64"))]
    let t_kec_hw = t_kec_sw;

    let mut st_b2 = [0x22u64; 16];
    let t_b2 = bench_median_ns(|_| { blake2b::perm(&mut st_b2, &m16); [st_b2[0] as u8; 32] }, &blk128, iters_perm);

    let mut st_tf = sha512::IV;
    let t_tf = bench_median_ns(|_| { skein::threefish512_perm(&mut st_tf, &FIXED_TF_KEY, &FIXED_TF_TWEAK); [st_tf[0] as u8; 32] }, &blk64, iters_perm);

    println!("  SHA-256 64r perm (256b):   portable = {:6.1} ns | HW = {:6.1} ns ({:.2}x)", t_s256_sw, t_s256_hw, t_s256_sw / t_s256_hw);
    println!("  SHA-512 80r perm (512b):   portable = {:6.1} ns | HW = {:6.1} ns ({:.2}x)", t_s512_sw, t_s512_hw, t_s512_sw / t_s512_hw);
    println!("  Keccak-f[1600]   (1600b):  portable = {:6.1} ns | HW = {:6.1} ns ({:.2}x)", t_kec_sw, t_kec_hw, t_kec_sw / t_kec_hw);
    println!("  BLAKE2b 12r perm (1024b):  portable = {:6.1} ns", t_b2);
    println!("  Threefish-512    (512b):   portable = {:6.1} ns", t_tf);

    // 2. Fixed-size 64-byte PQ 2-to-1 Merkle tree node compression (1-call MMO-512 vs XOR4)
    println!("\n=== 2. Fixed-Size 64-Byte PQ Merkle Node (MMO-512 1-Call vs Salted XOR4, ns / node) ===");
    let node64: [u8; 64] = std::array::from_fn(|i| (i.wrapping_mul(37).wrapping_add(13)) as u8);
    let iters_node = 40_000;
    let m_xor256 = bench_median_ns(|d| salted_xor_sha256(d, use_hw), &node64, iters_node);
    let m_xor512 = bench_median_ns(|d| salted_xor_sha512(d, use_hw), &node64, iters_node);
    let m_xor2 = bench_median_ns(|d| salted_xor2_sha512_skein(d, use_hw), &node64, iters_node);
    let m_xor2_ns = bench_median_ns(|d| xor2_sha512_skein_nospill(d, use_hw), &node64, iters_node);
    let m_raw1x = bench_median_ns(|d| seq_perm_4_single_call(d, use_hw), &node64, iters_node);
    let m_f4 = bench_median_ns(|d| mmo_512_fixed64(d.try_into().unwrap(), |s| perm_512_feistel(s, 4, use_hw)), &node64, iters_node);
    let m_f6 = bench_median_ns(|d| mmo_512_fixed64(d.try_into().unwrap(), |s| perm_512_feistel(s, 6, use_hw)), &node64, iters_node);
    let m_pair = bench_median_ns(|d| mmo_512_fixed64(d.try_into().unwrap(), |s| perm_512_native_pair(s, use_hw)), &node64, iters_node);
    println!("  Salted XOR4 (SHA-256 + SHA3 + BLAKE2b + Skein): {:7.1} ns (1.00x)", m_xor256);
    println!("  Salted XOR4 (SHA-512 + SHA3 + BLAKE2b + Skein): {:7.1} ns ({:.2}x)", m_xor512, m_xor512 / m_xor256);
    println!("  Salted XOR2 (SHA-512 + Skein, suffix salt 69B): {:7.1} ns ({:.2}x vs XOR4, {:.2}x vs Seq2)", m_xor2, m_xor2 / m_xor256, m_xor2 / m_pair);
    println!("  Salted XOR2 (SHA-512 + Skein, IV salt 64B):     {:7.1} ns ({:.2}x vs XOR4, {:.2}x vs Seq2)", m_xor2_ns, m_xor2_ns / m_xor256, m_xor2_ns / m_pair);
    println!("  Seq4 1x/family Sponge (width-mismatched):       {:7.1} ns ({:.2}x)", m_raw1x, m_raw1x / m_xor256);
    println!("  Seq512 Feed-Forward + 4r Feistel (SPRP):        {:7.1} ns ({:.2}x)", m_f4, m_f4 / m_xor256);
    println!("  Seq512 Feed-Forward + 6r Feistel (>5r indiff):  {:7.1} ns ({:.2}x)", m_f6, m_f6 / m_xor256);
    println!("  Seq512 Feed-Forward Native 2x512b (SHA512+TF):  {:7.1} ns ({:.2}x)", m_pair, m_pair / m_xor256);

    // 3. General Variable-Length Hash Combiners (Sponge-512 rate=32B, cap=32B vs Salted XOR4)
    println!("\n=== 3. Variable-Length Hash Combiners (Sponge-512 r=32B/c=32B vs XOR4, ns / hash) ===");
    println!(
        "{:>6} | {:>8} {:>8} {:>8} {:>8} {:>8} | {:>10} {:>11} {:>12} {:>12} {:>12}",
        "Bytes", "SHA256", "SHA512", "SHA3-256", "BLAKE2b", "Skein",
        "XOR4(S256)", "Seq4(1xRaw)", "Sp512(F4)", "Sp512(F6)", "Sp512(2Nat)"
    );
    for &(len, iters) in &[(32usize, 30_000usize), (64, 30_000), (128, 15_000), (1024, 3_000)] {
        let msg: Vec<u8> = (0..len).map(|i| (i.wrapping_mul(37).wrapping_add(13)) as u8).collect();
        let t_s256 = bench_median_ns(|d| sha256::hash(d, use_hw), &msg, iters);
        let t_s512 = bench_median_ns(|d| sha512::hash(d, use_hw)[..32].try_into().unwrap(), &msg, iters);
        let t_sha3 = bench_median_ns(|d| keccak::sha3_256(d, use_hw), &msg, iters);
        let t_b2b = bench_median_ns(blake2b::blake2b_256, &msg, iters);
        let t_sk = bench_median_ns(skein::skein_512_256, &msg, iters);

        let t_xor256 = bench_median_ns(|d| salted_xor_sha256(d, use_hw), &msg, iters);
        let t_seq1x = bench_median_ns(|d| seq_perm_4_single_call(d, use_hw), &msg, iters);
        let t_sp_f4 = bench_median_ns(|d| sponge_512(d, |s| perm_512_feistel(s, 4, use_hw)), &msg, iters);
        let t_sp_f6 = bench_median_ns(|d| sponge_512(d, |s| perm_512_feistel(s, 6, use_hw)), &msg, iters);
        let t_sp_pair = bench_median_ns(|d| sponge_512(d, |s| perm_512_native_pair(s, use_hw)), &msg, iters);

        println!(
            "{:>6} | {:>8.1} {:>8.1} {:>8.1} {:>8.1} {:>8.1} | {:>10.1} {:>11.1} {:>12.1} {:>12.1} {:>12.1}",
            len, t_s256, t_s512, t_sha3, t_b2b, t_sk,
            t_xor256, t_seq1x, t_sp_f4, t_sp_f6, t_sp_pair
        );
    }

    // 4. Batched PQ Merkle layer (Salted XOR2 vs Seq512 Native Pair)
    // Uses 16,384 nodes (height-14 subtree, 1 MiB) so multi-threaded batch time is multi-ms
    // and OS thread spawn overhead is negligible (<1%). Also checks 1,024-node 1T batching.
    const BATCH_1K: usize = 1024;
    const BATCH_16K: usize = 16_384;
    let n_cores = std::thread::available_parallelism().map(|n| n.get()).unwrap_or(1);
    println!(
        "\n=== 4. Batched 64-Byte PQ Merkle Layer (ns / node, available_parallelism={}) ===",
        n_cores
    );
    let nodes_1k: Vec<[u8; 64]> = (0..BATCH_1K)
        .map(|k| std::array::from_fn(|i| ((k * 131 + i * 37 + 13) & 0xff) as u8))
        .collect();
    let mut out_1k = vec![[0u8; 32]; BATCH_1K];

    let b1k_xor2_1t = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes_1k), &mut out_1k, 1, |d| {
                salted_xor2_sha512_skein(d, use_hw)
            });
            black_box(out_1k.as_slice());
            out_1k[BATCH_1K - 1]
        },
        BATCH_1K,
        40,
    );
    let b1k_xor2_2pass = bench_batch_median_ns(
        || {
            xor2_batch_two_pass(black_box(&nodes_1k), &mut out_1k, use_hw);
            black_box(out_1k.as_slice());
            out_1k[BATCH_1K - 1]
        },
        BATCH_1K,
        40,
    );
    let b1k_seq2_1t = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes_1k), &mut out_1k, 1, |d| {
                mmo_512_fixed64(d, |s| perm_512_native_pair(s, use_hw))
            });
            black_box(out_1k.as_slice());
            out_1k[BATCH_1K - 1]
        },
        BATCH_1K,
        40,
    );

    let nodes: Vec<[u8; 64]> = (0..BATCH_16K)
        .map(|k| std::array::from_fn(|i| ((k * 131 + i * 37 + 13) & 0xff) as u8))
        .collect();
    let mut out = vec![[0u8; 32]; BATCH_16K];
    let mut tmp_a = vec![[0u8; 32]; BATCH_16K];
    let mut tmp_b = vec![[0u8; 32]; BATCH_16K];

    let b_xor2_1t = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, 1, |d| salted_xor2_sha512_skein(d, use_hw));
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let b_seq2_1t = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, 1, |d| {
                mmo_512_fixed64(d, |s| perm_512_native_pair(s, use_hw))
            });
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let b_xor2_split2t = bench_batch_median_ns(
        || {
            xor2_batch_split_2t(black_box(&nodes), &mut tmp_a, &mut tmp_b, &mut out, use_hw);
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        6,
    );
    let b_xor2_2t = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, 2, |d| salted_xor2_sha512_skein(d, use_hw));
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        6,
    );
    let b_seq2_2t = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, 2, |d| {
                mmo_512_fixed64(d, |s| perm_512_native_pair(s, use_hw))
            });
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        6,
    );
    let b_xor2_all = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, n_cores, |d| salted_xor2_sha512_skein(d, use_hw));
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        16,
    );
    let b_seq2_all = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, n_cores, |d| {
                mmo_512_fixed64(d, |s| perm_512_native_pair(s, use_hw))
            });
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        16,
    );
    let b_xor2_ns_1t = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, 1, |d| xor2_sha512_skein_nospill(d, use_hw));
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let b_xor2_ns_split2t = bench_batch_median_ns(
        || {
            let src_nodes = black_box(nodes.as_slice());
            std::thread::scope(|s| {
                s.spawn(|| {
                    for (dst, src) in tmp_a.iter_mut().zip(src_nodes.iter()) {
                        let h1 = sha512::hash(src, use_hw);
                        dst.copy_from_slice(&h1[..32]);
                    }
                });
                s.spawn(|| {
                    for (dst, src) in tmp_b.iter_mut().zip(src_nodes.iter()) {
                        *dst = skein::skein_512_256(src);
                    }
                });
            });
            for i in 0..BATCH_16K {
                out[i] = xor32(tmp_a[i], tmp_b[i]);
            }
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        6,
    );
    let b_xor2_ns_2t = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, 2, |d| xor2_sha512_skein_nospill(d, use_hw));
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        6,
    );
    let b_xor2_ns_all = bench_batch_median_ns(
        || {
            hash_batch_parallel(black_box(&nodes), &mut out, n_cores, |d| xor2_sha512_skein_nospill(d, use_hw));
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        16,
    );
    println!("  [1,024 nodes, 1T]");
    println!("  1T  Salted XOR2 (suffix salt 69B, 1-pass):       {:7.1} ns/node ({:.2}x vs Seq2 1T)", b1k_xor2_1t, b1k_xor2_1t / b1k_seq2_1t);
    println!("  1T  Salted XOR2 (suffix salt 69B, 2-pass):       {:7.1} ns/node ({:.2}x vs Seq2 1T)", b1k_xor2_2pass, b1k_xor2_2pass / b1k_seq2_1t);
    println!("  1T  Seq512 Native 2x512b (SHA-512 + Threefish):  {:7.1} ns/node (1.00x)", b1k_seq2_1t);
    println!("  [16,384 nodes, 1T / 2T / {}T]", n_cores);
    println!("  1T  XOR2 (IV salt 64B, no block spill):          {:7.1} ns/node ({:.2}x vs Seq2 1T)", b_xor2_ns_1t, b_xor2_ns_1t / b_seq2_1t);
    println!("  1T  XOR2 (suffix salt 69B, 1-pass):              {:7.1} ns/node ({:.2}x vs Seq2 1T)", b_xor2_1t, b_xor2_1t / b_seq2_1t);
    println!("  1T  Seq512 Native 2x512b (SHA-512 + Threefish):  {:7.1} ns/node (1.00x)", b_seq2_1t);
    println!("  2T  XOR2 (IV salt 64B, 1T SHA512 || 1T Skein):   {:7.1} ns/node ({:.2}x vs Seq2 2T)", b_xor2_ns_split2t, b_xor2_ns_split2t / b_seq2_2t);
    println!("  2T  XOR2 (IV salt 64B, node-parallel 2T):        {:7.1} ns/node ({:.2}x vs Seq2 2T)", b_xor2_ns_2t, b_xor2_ns_2t / b_seq2_2t);
    println!("  2T  XOR2 (suffix salt 69B, 1T SHA512 || Skein):  {:7.1} ns/node ({:.2}x vs Seq2 2T)", b_xor2_split2t, b_xor2_split2t / b_seq2_2t);
    println!("  2T  XOR2 (suffix salt 69B, node-parallel 2T):    {:7.1} ns/node ({:.2}x vs Seq2 2T)", b_xor2_2t, b_xor2_2t / b_seq2_2t);
    println!("  2T  Seq512 Native 2x512b (node-parallel, 2T):    {:7.1} ns/node (1.00x)", b_seq2_2t);
    println!("  {:2}T XOR2 (IV salt 64B, node-parallel all):       {:7.1} ns/node ({:.2}x vs Seq2 {}T)", n_cores, b_xor2_ns_all, b_xor2_ns_all / b_seq2_all, n_cores);
    println!("  {:2}T XOR2 (suffix salt 69B, node-parallel all):   {:7.1} ns/node ({:.2}x vs Seq2 {}T)", n_cores, b_xor2_all, b_xor2_all / b_seq2_all, n_cores);
    println!("  {:2}T Seq512 Native 2x512b (node-parallel, all):   {:7.1} ns/node (1.00x)", n_cores, b_seq2_all);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn to_hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{:02x}", b)).collect()
    }

    #[test]
    fn test_sha256_kats_portable_and_hw() {
        let cases = [
            ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
            ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
            (
                "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
                "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
            ),
        ];
        for (msg, expected) in cases {
            let sw = sha256::hash(msg.as_bytes(), false);
            assert_eq!(to_hex(&sw), expected, "SHA-256 portable failed on {:?}", msg);
            #[cfg(target_arch = "aarch64")]
            if std::arch::is_aarch64_feature_detected!("sha2") {
                let hw = sha256::hash(msg.as_bytes(), true);
                assert_eq!(hw, sw, "SHA-256 HW diverged from portable on {:?}", msg);
            }
        }
    }

    #[test]
    fn test_sha512_kats_portable_and_hw() {
        let cases = [
            (
                "",
                "cf83e1357eefb8bdf1542850d66d8007d620e4050b5715dc83f4a921d36ce9ce\
                 47d0d13c5d85f2b0ff8318d2877eec2f63b931bd47417a81a538327af927da3e",
            ),
            (
                "abc",
                "ddaf35a193617abacc417349ae20413112e6fa4e89a97ea20a9eeee64b55d39a\
                 2192992a274fc1a836ba3c23a3feebbd454d4423643ce80e2a9ac94fa54ca49f",
            ),
        ];
        for (msg, expected) in cases {
            let sw = sha512::hash(msg.as_bytes(), false);
            assert_eq!(to_hex(&sw), expected, "SHA-512 portable failed on {:?}", msg);
            #[cfg(target_arch = "aarch64")]
            if std::arch::is_aarch64_feature_detected!("sha3") {
                let hw = sha512::hash(msg.as_bytes(), true);
                assert_eq!(hw, sw, "SHA-512 HW diverged from portable on {:?}", msg);
            }
        }
    }

    #[test]
    fn test_sha3_256_kats_portable_and_hw() {
        let cases = [
            ("", "a7ffc6f8bf1ed76651c14756a061d662f580ff4de43b49fa82d80a4b80f8434a"),
            ("abc", "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532"),
        ];
        for (msg, expected) in cases {
            let sw = keccak::sha3_256(msg.as_bytes(), false);
            assert_eq!(to_hex(&sw), expected, "SHA3-256 portable failed on {:?}", msg);
            #[cfg(target_arch = "aarch64")]
            if std::arch::is_aarch64_feature_detected!("sha3") {
                let mut s_sw = [0x1234_5678_9abc_def0u64; 25];
                let mut s_hw = s_sw;
                keccak::perm_portable(&mut s_sw);
                unsafe { keccak::perm_hw(&mut s_hw) };
                assert_eq!(s_hw, s_sw, "Keccak-f[1600] HW diverged from portable");
            }
        }
    }

    #[test]
    fn test_blake2b_256_kats() {
        assert_eq!(
            to_hex(&blake2b::blake2b_256(b"")),
            "0e5751c026e543b2e8ab2eb06099daa1d1e5df47778f7787faab45cdf12fe3a8"
        );
        assert_eq!(
            to_hex(&blake2b::blake2b_256(b"abc")),
            "bddd813c634239723171ef3fee98579b94964e3bb1cb3e427262c8c068d52319"
        );
    }

    #[test]
    fn test_skein_512_256_kat() {
        assert_eq!(
            to_hex(&skein::skein_512_256(b"")),
            "39ccc4554a8b31853b9de7a1fe638a24cce6b35a55f2431009e18780335d2621"
        );
    }

    #[test]
    fn test_sponge_and_mmo_absorb_all_input_bytes_even_when_outer_perms_are_identity() {
        // Verify 1-of-4 absorption: even if SHA-512, Threefish-512, and BLAKE2b are
        // replaced by identity, flipping any byte of a 64-byte input changes both
        // MMO-512 and Sponge-512 outputs under the remaining Keccak-f Feistel perm.
        let base = [0x11u8; 64];
        let mut flipped = base;
        flipped[63] ^= 0x01;

        let keccak_only_feistel = |state: &mut [u64; 8]| {
            let mut l: [u64; 4] = state[0..4].try_into().unwrap();
            let mut r: [u64; 4] = state[4..8].try_into().unwrap();
            for round in 0u64..4 {
                let mut ks = [0u64; 25];
                ks[0..4].copy_from_slice(&r);
                ks[4] = round ^ 0x4B45_434B_4645_4953;
                keccak::perm_portable(&mut ks);
                let mut next_r = [0u64; 4];
                for i in 0..4 {
                    next_r[i] = l[i] ^ ks[i];
                }
                l = r;
                r = next_r;
            }
            state[0..4].copy_from_slice(&l);
            state[4..8].copy_from_slice(&r);
        };

        assert_ne!(
            mmo_512_fixed64(&base, keccak_only_feistel),
            mmo_512_fixed64(&flipped, keccak_only_feistel),
        );
        assert_ne!(
            sponge_512(&base, keccak_only_feistel),
            sponge_512(&flipped, keccak_only_feistel),
        );
    }

    #[test]
    fn test_xor2_batch_variants_match() {
        let nodes: Vec<[u8; 64]> = (0..16)
            .map(|k| std::array::from_fn(|i| ((k * 131 + i * 37 + 13) & 0xff) as u8))
            .collect();
        let mut out_1p = vec![[0u8; 32]; 16];
        let mut out_2p = vec![[0u8; 32]; 16];
        let mut out_sp = vec![[0u8; 32]; 16];
        let mut tmp_a = vec![[0u8; 32]; 16];
        let mut tmp_b = vec![[0u8; 32]; 16];

        hash_batch_parallel(&nodes, &mut out_1p, 1, |d| salted_xor2_sha512_skein(d, false));
        xor2_batch_two_pass(&nodes, &mut out_2p, false);
        xor2_batch_split_2t(&nodes, &mut tmp_a, &mut tmp_b, &mut out_sp, false);
        assert_eq!(out_1p, out_2p);
        assert_eq!(out_1p, out_sp);
    }
}
