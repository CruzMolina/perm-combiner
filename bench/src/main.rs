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

/// XMSS-T style tweakable 512-bit sequential permutation combiner:
///   Q_T = Threefish-512_{PK.seed || ADRS, DOMAIN_TWEAK} ∘ SHA-512-perm_{PK.seed || ADRS || PAD}
///   Th(PK.seed, ADRS, m) = Trunc_256(Q_T(IV ^ m) ^ m)
/// Injects 32B PK.seed + 32B ADRS directly into SHA-512's 128B block and Threefish-512's 64B key
/// at zero extra permutation calls.
const XMSS_TF_DOMAIN_TWEAK: [u64; 2] = [0x584D_5353_5345_5135, 0x3132_4E4F_4445_0001];

#[inline(always)]
fn build_xmss_tweak_params(pk_seed: &[u8; 32], adrs: &[u8; 32]) -> ([u8; 128], [u64; 8]) {
    let mut sha_blk = [0x36u8; 128];
    sha_blk[..32].copy_from_slice(pk_seed);
    sha_blk[32..64].copy_from_slice(adrs);
    let mut tf_key = [0u64; 8];
    for i in 0..4 {
        tf_key[i] = u64::from_le_bytes(pk_seed[8 * i..8 * i + 8].try_into().unwrap());
        tf_key[i + 4] = u64::from_le_bytes(adrs[8 * i..8 * i + 8].try_into().unwrap());
    }
    (sha_blk, tf_key)
}

fn seq512_xmss_tweaked(pk_seed: &[u8; 32], adrs: &[u8; 32], msg64: &[u8; 64], use_hw: bool) -> [u8; 32] {
    let (sha_blk, tf_key) = build_xmss_tweak_params(pk_seed, adrs);
    mmo_512_fixed64(msg64, |state| {
        sha512::perm_best(state, &sha_blk, use_hw);
        skein::threefish512_perm(state, &tf_key, &XMSS_TF_DOMAIN_TWEAK);
    })
}

/// Tweaked XMSS-T XOR2 baseline (models precomputed PK.seed IV, absorbing 32B ADRS || 64B node = 96B):
/// SHA-512 stays at 1 block (96B <= 111B), while Skein-512-256 spills to 2 message blocks + 1 output block.
fn xor2_xmss_tweaked_iv(adrs: &[u8; 32], msg64: &[u8; 64], use_hw: bool) -> [u8; 32] {
    let mut buf = [0u8; 96];
    buf[..32].copy_from_slice(adrs);
    buf[32..96].copy_from_slice(msg64);
    let h1_full = sha512::hash(&buf, use_hw);
    let h1: [u8; 32] = h1_full[..32].try_into().unwrap();
    let h2 = skein::skein_512_256(&buf);
    xor32(h1, h2)
}

/// Heterogeneously fused tweaked XMSS-T XOR2 (96B = ADRS || node):
/// overlaps NEON SHA-512(96B) with Skein UBI msg block 1 (first 64B),
/// then runs Skein UBI msg block 2 (last 32B) + UBI output block.
fn xor2_xmss_tweaked_fused_single(adrs: &[u8; 32], msg64: &[u8; 64], use_hw: bool) -> [u8; 32] {
    const T_MSG_FIRST: u64 = (48u64 << 56) | (1u64 << 62);
    const T_MSG_FINAL: u64 = (48u64 << 56) | (1u64 << 63);
    const T_OUT_FIRST_FINAL: u64 = (63u64 << 56) | (1u64 << 62) | (1u64 << 63);

    // Padded 128-byte SHA-512 block for 96-byte message (96 * 8 = 768 = 0x0300 bits)
    let mut sha_blk = [0u8; 128];
    sha_blk[..32].copy_from_slice(adrs);
    sha_blk[32..96].copy_from_slice(msg64);
    sha_blk[96] = 0x80;
    sha_blk[126] = 0x03;
    sha_blk[127] = 0x00;

    let mut sha_st = sha512::IV;
    let mut blk1_u64 = [0u64; 8];
    for i in 0..8 {
        blk1_u64[i] = u64::from_le_bytes(sha_blk[8 * i..8 * i + 8].try_into().unwrap());
    }
    let mut tf_st = blk1_u64;
    sha512::perm_and_threefish_fused(
        &mut sha_st,
        &sha_blk,
        &mut tf_st,
        &skein::SKEIN_512_256_IV,
        &[64u64, T_MSG_FIRST],
        use_hw,
    );
    let mut chain = [0u64; 8];
    for i in 0..8 {
        chain[i] = tf_st[i] ^ blk1_u64[i];
    }

    let mut blk2 = [0u8; 64];
    blk2[..32].copy_from_slice(&msg64[32..64]);
    skein::ubi_block(&mut chain, &blk2, 96, T_MSG_FINAL);

    let mut out_st = [0u64; 8];
    skein::threefish512_perm(&mut out_st, &chain, &[8u64, T_OUT_FIRST_FINAL]);

    let mut out = [0u8; 32];
    for i in 0..4 {
        let h1_word = sha_st[i].wrapping_add(sha512::IV[i]).to_be_bytes();
        let h2_word = out_st[i].to_le_bytes();
        for b in 0..8 {
            out[8 * i + b] = h1_word[b] ^ h2_word[b];
        }
    }
    out
}

/// Single-node heterogeneously fused XOR2 (IV salt, 64 B):
/// overlaps NEON SHA-512(m) with Skein's 1st scalar Threefish-512 UBI message block in one loop,
/// then runs Skein's 2nd scalar Threefish-512 UBI output block.
fn xor2_nospill_fused_single(msg64: &[u8; 64], use_hw: bool) -> [u8; 32] {
    const T_MSG_FIRST_FINAL: u64 = (48u64 << 56) | (1u64 << 62) | (1u64 << 63);
    const T_OUT_FIRST_FINAL: u64 = (63u64 << 56) | (1u64 << 62) | (1u64 << 63);

    let sha_blk = sha512::pad_block_64(msg64);
    let mut sha_st = sha512::IV;
    let mut m_u64 = [0u64; 8];
    for i in 0..8 {
        m_u64[i] = u64::from_le_bytes(msg64[8 * i..8 * i + 8].try_into().unwrap());
    }
    let mut tf_st = m_u64;
    let tf_tweak = [64u64, T_MSG_FIRST_FINAL];

    sha512::perm_and_threefish_fused(
        &mut sha_st,
        &sha_blk,
        &mut tf_st,
        &skein::SKEIN_512_256_IV,
        &tf_tweak,
        use_hw,
    );

    let mut chain = [0u64; 8];
    for i in 0..8 {
        chain[i] = tf_st[i] ^ m_u64[i];
    }
    // Skein output UBI stage (zero message block, pos=8)
    let mut out_st = [0u64; 8];
    skein::threefish512_perm(&mut out_st, &chain, &[8u64, T_OUT_FIRST_FINAL]);

    let mut out = [0u8; 32];
    for i in 0..4 {
        let h1_word = sha_st[i].wrapping_add(sha512::IV[i]).to_be_bytes();
        let h2_word = out_st[i].to_le_bytes();
        for b in 0..8 {
            out[8 * i + b] = h1_word[b] ^ h2_word[b];
        }
    }
    out
}

/// 2-way intra-core interleaved XOR2 (IV salt, 64 B): pairs 2 independent nodes in 2-way HW SHA-512.
fn xor2_nospill_batch_2x(nodes: &[[u8; 64]], out: &mut [[u8; 32]], use_hw: bool) {
    let mut i = 0;
    while i + 2 <= nodes.len() {
        let (h1_0, h1_1) = sha512::hash_64b_2x(&nodes[i], &nodes[i + 1], use_hw);
        let h2_0 = skein::skein_512_256(&nodes[i]);
        let h2_1 = skein::skein_512_256(&nodes[i + 1]);
        out[i] = xor32(h1_0, h2_0);
        out[i + 1] = xor32(h1_1, h2_1);
        i += 2;
    }
    while i < nodes.len() {
        out[i] = xor2_sha512_skein_nospill(&nodes[i], use_hw);
        i += 1;
    }
}

/// Heterogeneously fused batch XOR2 (IV salt, 64 B): overlaps NEON SHA-512 with Skein UBI-1 per node.
fn xor2_nospill_batch_fused(nodes: &[[u8; 64]], out: &mut [[u8; 32]], use_hw: bool) {
    for (dst, src) in out.iter_mut().zip(nodes.iter()) {
        *dst = xor2_nospill_fused_single(src, use_hw);
    }
}

/// 2-way intra-core interleaved Seq512 Native Pair (2-way HW SHA-512 + 2x Threefish-512).
fn seq512_batch_2x(nodes: &[[u8; 64]], out: &mut [[u8; 32]], use_hw: bool) {
    let mut i = 0;
    while i + 2 <= nodes.len() {
        let mut m0 = [0u64; 8];
        let mut m1 = [0u64; 8];
        let mut s0 = sha512::IV;
        let mut s1 = sha512::IV;
        for w in 0..8 {
            m0[w] = u64::from_le_bytes(nodes[i][8 * w..8 * w + 8].try_into().unwrap());
            m1[w] = u64::from_le_bytes(nodes[i + 1][8 * w..8 * w + 8].try_into().unwrap());
            s0[w] ^= m0[w];
            s1[w] ^= m1[w];
        }
        #[cfg(target_arch = "aarch64")]
        if use_hw {
            unsafe { sha512::perm_hw_2x(&mut s0, &FIXED_SHA512_BLK, &mut s1, &FIXED_SHA512_BLK) };
        } else {
            sha512::perm_portable(&mut s0, &FIXED_SHA512_BLK);
            sha512::perm_portable(&mut s1, &FIXED_SHA512_BLK);
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            let _ = use_hw;
            sha512::perm_portable(&mut s0, &FIXED_SHA512_BLK);
            sha512::perm_portable(&mut s1, &FIXED_SHA512_BLK);
        }
        skein::threefish512_perm(&mut s0, &FIXED_TF_KEY, &FIXED_TF_TWEAK);
        skein::threefish512_perm(&mut s1, &FIXED_TF_KEY, &FIXED_TF_TWEAK);
        for w in 0..4 {
            out[i][8 * w..8 * w + 8].copy_from_slice(&(s0[w] ^ m0[w]).to_le_bytes());
            out[i + 1][8 * w..8 * w + 8].copy_from_slice(&(s1[w] ^ m1[w]).to_le_bytes());
        }
        i += 2;
    }
    while i < nodes.len() {
        out[i] = mmo_512_fixed64(&nodes[i], |s| perm_512_native_pair(s, use_hw));
        i += 1;
    }
}

/// 4-way shared-schedule intra-core interleaved Seq512 Native Pair.
fn seq512_batch_4x_shared(nodes: &[[u8; 64]], out: &mut [[u8; 32]], use_hw: bool) {
    let mut i = 0;
    while i + 4 <= nodes.len() {
        let mut msgs = [[0u64; 8]; 4];
        let mut states = [sha512::IV; 4];
        for lane in 0..4 {
            for w in 0..8 {
                msgs[lane][w] =
                    u64::from_le_bytes(nodes[i + lane][8 * w..8 * w + 8].try_into().unwrap());
                states[lane][w] ^= msgs[lane][w];
            }
        }
        #[cfg(target_arch = "aarch64")]
        if use_hw {
            unsafe { sha512::perm_hw_4x_shared_blk(&mut states, &FIXED_SHA512_BLK) };
        } else {
            for lane in 0..4 {
                sha512::perm_portable(&mut states[lane], &FIXED_SHA512_BLK);
            }
        }
        #[cfg(not(target_arch = "aarch64"))]
        {
            let _ = use_hw;
            for lane in 0..4 {
                sha512::perm_portable(&mut states[lane], &FIXED_SHA512_BLK);
            }
        }
        for lane in 0..4 {
            skein::threefish512_perm(&mut states[lane], &FIXED_TF_KEY, &FIXED_TF_TWEAK);
            for w in 0..4 {
                out[i + lane][8 * w..8 * w + 8]
                    .copy_from_slice(&(states[lane][w] ^ msgs[lane][w]).to_le_bytes());
            }
        }
        i += 4;
    }
    while i < nodes.len() {
        out[i] = mmo_512_fixed64(&nodes[i], |s| perm_512_native_pair(s, use_hw));
        i += 1;
    }
}

/// Software-pipelined heterogeneous Seq512 batch runner:
/// overlaps scalar Threefish-512(node i) with NEON SHA-512(node i+1) on the same core.
fn seq512_batch_pipelined_fused(nodes: &[[u8; 64]], out: &mut [[u8; 32]], use_hw: bool) {
    let n = nodes.len();
    if n == 0 {
        return;
    }
    let load_node = |node: &[u8; 64]| -> ([u64; 8], [u64; 8]) {
        let mut m = [0u64; 8];
        let mut s = sha512::IV;
        for w in 0..8 {
            m[w] = u64::from_le_bytes(node[8 * w..8 * w + 8].try_into().unwrap());
            s[w] ^= m[w];
        }
        (m, s)
    };

    // Prolog: SHA-512 on node 0
    let (mut cur_m, mut cur_s) = load_node(&nodes[0]);
    sha512::perm_best(&mut cur_s, &FIXED_SHA512_BLK, use_hw);

    // Steady state: Threefish(node i) || SHA-512(node i+1)
    for i in 0..n - 1 {
        let (next_m, mut next_s) = load_node(&nodes[i + 1]);
        sha512::perm_and_threefish_fused(
            &mut next_s,
            &FIXED_SHA512_BLK,
            &mut cur_s,
            &FIXED_TF_KEY,
            &FIXED_TF_TWEAK,
            use_hw,
        );
        for w in 0..4 {
            out[i][8 * w..8 * w + 8].copy_from_slice(&(cur_s[w] ^ cur_m[w]).to_le_bytes());
        }
        cur_m = next_m;
        cur_s = next_s;
    }

    // Epilog: Threefish on node n-1
    skein::threefish512_perm(&mut cur_s, &FIXED_TF_KEY, &FIXED_TF_TWEAK);
    for w in 0..4 {
        out[n - 1][8 * w..8 * w + 8].copy_from_slice(&(cur_s[w] ^ cur_m[w]).to_le_bytes());
    }
}

/// Software-pipelined heterogeneous XMSS-tweaked Seq512 (Q_T) batch runner:
/// overlaps scalar Threefish-512_{T_i}(node i) with NEON SHA-512_{T_{i+1}}(node i+1).
fn seq512_xmss_tweaked_batch_pipelined_fused(
    pk_seed: &[u8; 32],
    adrs_list: &[[u8; 32]],
    nodes: &[[u8; 64]],
    out: &mut [[u8; 32]],
    use_hw: bool,
) {
    let n = nodes.len();
    if n == 0 {
        return;
    }
    let load_node = |node: &[u8; 64]| -> ([u64; 8], [u64; 8]) {
        let mut m = [0u64; 8];
        let mut s = sha512::IV;
        for w in 0..8 {
            m[w] = u64::from_le_bytes(node[8 * w..8 * w + 8].try_into().unwrap());
            s[w] ^= m[w];
        }
        (m, s)
    };

    let (mut cur_m, mut cur_s) = load_node(&nodes[0]);
    let (cur_sha_blk, mut cur_tf_key) = build_xmss_tweak_params(pk_seed, &adrs_list[0]);
    sha512::perm_best(&mut cur_s, &cur_sha_blk, use_hw);

    for i in 0..n - 1 {
        let (next_m, mut next_s) = load_node(&nodes[i + 1]);
        let (next_sha_blk, next_tf_key) = build_xmss_tweak_params(pk_seed, &adrs_list[i + 1]);
        sha512::perm_and_threefish_fused(
            &mut next_s,
            &next_sha_blk,
            &mut cur_s,
            &cur_tf_key,
            &XMSS_TF_DOMAIN_TWEAK,
            use_hw,
        );
        for w in 0..4 {
            out[i][8 * w..8 * w + 8].copy_from_slice(&(cur_s[w] ^ cur_m[w]).to_le_bytes());
        }
        cur_m = next_m;
        cur_s = next_s;
        cur_tf_key = next_tf_key;
    }

    skein::threefish512_perm(&mut cur_s, &cur_tf_key, &XMSS_TF_DOMAIN_TWEAK);
    for w in 0..4 {
        out[n - 1][8 * w..8 * w + 8].copy_from_slice(&(cur_s[w] ^ cur_m[w]).to_le_bytes());
    }
}

fn hash_batch_chunked_parallel<F>(nodes: &[[u8; 64]], out: &mut [[u8; 32]], threads: usize, f: F)
where
    F: Fn(&[[u8; 64]], &mut [[u8; 32]]) + Sync,
{
    let n = nodes.len();
    let t = threads.max(1).min(n);
    if t == 1 {
        f(nodes, out);
        return;
    }
    let chunk = (n + t - 1) / t;
    std::thread::scope(|s| {
        let f_ref = &f;
        for (out_chunk, in_chunk) in out.chunks_mut(chunk).zip(nodes.chunks(chunk)) {
            s.spawn(move || f_ref(in_chunk, out_chunk));
        }
    });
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

    // 5. Intra-Core ILP (Single-Core Interleaving & NEON/Scalar Pipelining) + XMSS-T Tweaked Mode
    println!("\n=== 5. Intra-Core ILP & XMSS-T Tweaked Mode (16,384 nodes, ns / node) ===");
    let pk_seed: [u8; 32] = std::array::from_fn(|i| (i.wrapping_mul(53).wrapping_add(7)) as u8);
    let adrs_list: Vec<[u8; 32]> = (0..BATCH_16K)
        .map(|k| {
            let mut a = [0u8; 32];
            a[..8].copy_from_slice(&(k as u64).to_le_bytes());
            a[8] = 0x02; // tree-node type domain tag
            a
        })
        .collect();

    // Single-node latency: fused XOR2 (NEON SHA-512 || scalar Skein UBI-1) vs Seq512 untweaked & tweaked
    let s_xor2_fused = bench_median_ns(
        |d| xor2_nospill_fused_single(d.try_into().unwrap(), use_hw),
        &node64,
        iters_node,
    );
    let s_seq2_tweaked = bench_median_ns(
        |d| seq512_xmss_tweaked(&pk_seed, &adrs_list[0], d.try_into().unwrap(), use_hw),
        &node64,
        iters_node,
    );
    let s_xor2_tweaked = bench_median_ns(
        |d| xor2_xmss_tweaked_iv(&adrs_list[0], d.try_into().unwrap(), use_hw),
        &node64,
        iters_node,
    );

    // 1T batched intra-core ILP variants (16,384 nodes)
    let ilp_xor2_2x_1t = bench_batch_median_ns(
        || {
            xor2_nospill_batch_2x(black_box(&nodes), &mut out, use_hw);
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let ilp_xor2_fused_1t = bench_batch_median_ns(
        || {
            xor2_nospill_batch_fused(black_box(&nodes), &mut out, use_hw);
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let ilp_seq2_2x_1t = bench_batch_median_ns(
        || {
            seq512_batch_2x(black_box(&nodes), &mut out, use_hw);
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let ilp_seq2_4x_1t = bench_batch_median_ns(
        || {
            seq512_batch_4x_shared(black_box(&nodes), &mut out, use_hw);
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let ilp_seq2_pipe_1t = bench_batch_median_ns(
        || {
            seq512_batch_pipelined_fused(black_box(&nodes), &mut out, use_hw);
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );

    // 1T XMSS-T tweaked baselines (unique 32B ADRS per node)
    let xmss_xor2_1t = bench_batch_median_ns(
        || {
            let src_nodes = black_box(nodes.as_slice());
            let src_adrs = black_box(adrs_list.as_slice());
            for i in 0..BATCH_16K {
                out[i] = xor2_xmss_tweaked_iv(&src_adrs[i], &src_nodes[i], use_hw);
            }
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let xmss_xor2_fused_1t = bench_batch_median_ns(
        || {
            let src_nodes = black_box(nodes.as_slice());
            let src_adrs = black_box(adrs_list.as_slice());
            for i in 0..BATCH_16K {
                out[i] = xor2_xmss_tweaked_fused_single(&src_adrs[i], &src_nodes[i], use_hw);
            }
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let xmss_seq2_1t = bench_batch_median_ns(
        || {
            let src_nodes = black_box(nodes.as_slice());
            let src_adrs = black_box(adrs_list.as_slice());
            for i in 0..BATCH_16K {
                out[i] = seq512_xmss_tweaked(&pk_seed, &src_adrs[i], &src_nodes[i], use_hw);
            }
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );
    let xmss_seq2_pipe_1t = bench_batch_median_ns(
        || {
            seq512_xmss_tweaked_batch_pipelined_fused(
                &pk_seed,
                black_box(&adrs_list),
                black_box(&nodes),
                &mut out,
                use_hw,
            );
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        4,
    );

    // All-core (12T) with intra-core fused kernels
    let ilp_xor2_fused_all = bench_batch_median_ns(
        || {
            hash_batch_chunked_parallel(black_box(&nodes), &mut out, n_cores, |in_c, out_c| {
                xor2_nospill_batch_fused(in_c, out_c, use_hw);
            });
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        16,
    );
    let ilp_seq2_pipe_all = bench_batch_median_ns(
        || {
            hash_batch_chunked_parallel(black_box(&nodes), &mut out, n_cores, |in_c, out_c| {
                seq512_batch_pipelined_fused(in_c, out_c, use_hw);
            });
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        16,
    );
    let xmss_xor2_fused_all = bench_batch_median_ns(
        || {
            let src_nodes = black_box(nodes.as_slice());
            let src_adrs = black_box(adrs_list.as_slice());
            let chunk = (BATCH_16K + n_cores - 1) / n_cores;
            std::thread::scope(|s| {
                for ((out_c, in_c), adrs_c) in out
                    .chunks_mut(chunk)
                    .zip(src_nodes.chunks(chunk))
                    .zip(src_adrs.chunks(chunk))
                {
                    s.spawn(move || {
                        for i in 0..in_c.len() {
                            out_c[i] = xor2_xmss_tweaked_fused_single(&adrs_c[i], &in_c[i], use_hw);
                        }
                    });
                }
            });
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        16,
    );
    let xmss_seq2_pipe_all = bench_batch_median_ns(
        || {
            let src_nodes = black_box(nodes.as_slice());
            let src_adrs = black_box(adrs_list.as_slice());
            let chunk = (BATCH_16K + n_cores - 1) / n_cores;
            std::thread::scope(|s| {
                for ((out_c, in_c), adrs_c) in out
                    .chunks_mut(chunk)
                    .zip(src_nodes.chunks(chunk))
                    .zip(src_adrs.chunks(chunk))
                {
                    s.spawn(move || {
                        seq512_xmss_tweaked_batch_pipelined_fused(&pk_seed, adrs_c, in_c, out_c, use_hw);
                    });
                }
            });
            black_box(out.as_slice());
            out[BATCH_16K - 1]
        },
        BATCH_16K,
        16,
    );

    println!("  [Single-node 1T latency]");
    println!("  XOR2 (IV salt 64B, serial):                      {:7.1} ns", m_xor2_ns);
    println!("  XOR2 (IV salt 64B, NEON SHA512 || Skein UBI-1):  {:7.1} ns ({:.2}x vs serial XOR2)", s_xor2_fused, m_xor2_ns / s_xor2_fused);
    println!("  Seq512 Native Pair (untweaked):                  {:7.1} ns", m_pair);
    println!("  Seq512 XMSS-Tweaked Q_T (32B seed + 32B ADRS):   {:7.1} ns ({:.2}x vs untweaked)", s_seq2_tweaked, s_seq2_tweaked / m_pair);
    println!("  XOR2   XMSS-Tweaked IV (32B ADRS || 64B = 96B):  {:7.1} ns ({:.2}x vs Seq512 Q_T)", s_xor2_tweaked, s_xor2_tweaked / s_seq2_tweaked);

    println!("  [Batched 16,384 nodes, 1T intra-core ILP]");
    println!("  XOR2 (IV salt 64B) serial 1T:                    {:7.1} ns/node ({:.2}x vs Seq2 serial)", b_xor2_ns_1t, b_xor2_ns_1t / b_seq2_1t);
    println!("  XOR2 (IV salt 64B) 2-way interleaved SHA-512:    {:7.1} ns/node ({:.2}x vs serial XOR2)", ilp_xor2_2x_1t, b_xor2_ns_1t / ilp_xor2_2x_1t);
    println!("  XOR2 (IV salt 64B) NEON||Scalar fused:           {:7.1} ns/node ({:.2}x vs serial XOR2)", ilp_xor2_fused_1t, b_xor2_ns_1t / ilp_xor2_fused_1t);
    println!("  Seq512 Native Pair serial 1T:                    {:7.1} ns/node (1.00x)", b_seq2_1t);
    println!("  Seq512 Native Pair 2-way interleaved SHA-512:    {:7.1} ns/node ({:.2}x vs serial Seq2)", ilp_seq2_2x_1t, b_seq2_1t / ilp_seq2_2x_1t);
    println!("  Seq512 Native Pair 4-way shared-sched SHA-512:   {:7.1} ns/node ({:.2}x vs serial Seq2)", ilp_seq2_4x_1t, b_seq2_1t / ilp_seq2_4x_1t);
    println!("  Seq512 Native Pair NEON||Scalar pipelined:       {:7.1} ns/node ({:.2}x vs serial Seq2 | XOR2-fused/Seq2-pipe = {:.2}x)", ilp_seq2_pipe_1t, b_seq2_1t / ilp_seq2_pipe_1t, ilp_xor2_fused_1t / ilp_seq2_pipe_1t);

    println!("  [Batched 16,384 nodes, XMSS-T tweaked (unique 32B ADRS per node), 1T]");
    println!("  XOR2   XMSS-Tweaked IV (96B, serial):            {:7.1} ns/node ({:.2}x vs Seq2 Q_T serial)", xmss_xor2_1t, xmss_xor2_1t / xmss_seq2_1t);
    println!("  XOR2   XMSS-Tweaked IV (96B, NEON||Scalar):      {:7.1} ns/node ({:.2}x vs Seq2 Q_T pipe)", xmss_xor2_fused_1t, xmss_xor2_fused_1t / xmss_seq2_pipe_1t);
    println!("  Seq512 XMSS-Tweaked Q_T serial 1T:               {:7.1} ns/node (1.00x)", xmss_seq2_1t);
    println!("  Seq512 XMSS-Tweaked Q_T NEON||Scalar pipelined:  {:7.1} ns/node ({:.2}x vs serial Q_T | XOR2-XMSS-fused/Seq2-Q_T-pipe = {:.2}x)", xmss_seq2_pipe_1t, xmss_seq2_1t / xmss_seq2_pipe_1t, xmss_xor2_fused_1t / xmss_seq2_pipe_1t);

    println!("  [Batched 16,384 nodes, {}T node-parallel + intra-core fused]", n_cores);
    println!("  {:2}T XOR2   (IV salt 64B) NEON||Scalar fused:     {:7.1} ns/node ({:.2}x vs Seq2 pipe {}T)", n_cores, ilp_xor2_fused_all, ilp_xor2_fused_all / ilp_seq2_pipe_all, n_cores);
    println!("  {:2}T Seq512 Native Pair   NEON||Scalar pipelined: {:7.1} ns/node (1.00x)", n_cores, ilp_seq2_pipe_all);
    println!("  {:2}T XOR2   XMSS-Tweaked  NEON||Scalar fused:     {:7.1} ns/node ({:.2}x vs Seq2 Q_T pipe {}T)", n_cores, xmss_xor2_fused_all, xmss_xor2_fused_all / xmss_seq2_pipe_all, n_cores);
    println!("  {:2}T Seq512 XMSS-Tweaked  NEON||Scalar pipelined: {:7.1} ns/node ({:.2}x vs untweaked pipe)", n_cores, xmss_seq2_pipe_all, xmss_seq2_pipe_all / ilp_seq2_pipe_all);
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

    #[test]
    fn test_ilp_and_xmss_tweaked_kernels_match_reference() {
        #[cfg(target_arch = "aarch64")]
        let use_hw = std::arch::is_aarch64_feature_detected!("sha3");
        #[cfg(not(target_arch = "aarch64"))]
        let use_hw = false;

        let nodes: Vec<[u8; 64]> = (0..16)
            .map(|k| std::array::from_fn(|i| ((k * 131 + i * 37 + 13) & 0xff) as u8))
            .collect();
        let pk_seed: [u8; 32] = std::array::from_fn(|i| (i.wrapping_mul(53).wrapping_add(7)) as u8);
        let adrs_list: Vec<[u8; 32]> = (0..16)
            .map(|k| {
                let mut a = [0u8; 32];
                a[..8].copy_from_slice(&(k as u64).to_le_bytes());
                a[8] = 0x02;
                a
            })
            .collect();

        // 1. Verify XOR2 (IV salt, 64B) 2-way and NEON||Scalar fused match reference bit-for-bit
        let mut ref_xor2 = vec![[0u8; 32]; 16];
        let mut out_xor2_2x = vec![[0u8; 32]; 16];
        let mut out_xor2_fused = vec![[0u8; 32]; 16];
        hash_batch_parallel(&nodes, &mut ref_xor2, 1, |d| xor2_sha512_skein_nospill(d, use_hw));
        xor2_nospill_batch_2x(&nodes, &mut out_xor2_2x, use_hw);
        xor2_nospill_batch_fused(&nodes, &mut out_xor2_fused, use_hw);
        assert_eq!(out_xor2_2x, ref_xor2, "XOR2 2-way diverged from reference");
        assert_eq!(out_xor2_fused, ref_xor2, "XOR2 fused diverged from reference");

        // 2. Verify Seq512 Native Pair 2-way, 4-way shared, and pipelined fused match reference
        let mut ref_seq2 = vec![[0u8; 32]; 16];
        let mut out_seq2_2x = vec![[0u8; 32]; 16];
        let mut out_seq2_4x = vec![[0u8; 32]; 16];
        let mut out_seq2_pipe = vec![[0u8; 32]; 16];
        hash_batch_parallel(&nodes, &mut ref_seq2, 1, |d| {
            mmo_512_fixed64(d, |s| perm_512_native_pair(s, use_hw))
        });
        seq512_batch_2x(&nodes, &mut out_seq2_2x, use_hw);
        seq512_batch_4x_shared(&nodes, &mut out_seq2_4x, use_hw);
        seq512_batch_pipelined_fused(&nodes, &mut out_seq2_pipe, use_hw);
        assert_eq!(out_seq2_2x, ref_seq2, "Seq512 2-way diverged from reference");
        assert_eq!(out_seq2_4x, ref_seq2, "Seq512 4-way shared diverged from reference");
        assert_eq!(out_seq2_pipe, ref_seq2, "Seq512 pipelined fused diverged from reference");

        // 3. Verify XMSS-tweaked Seq512 Q_T pipelined and XOR2 tweaked fused match references bit-for-bit
        let mut ref_xmss = vec![[0u8; 32]; 16];
        let mut out_xmss_pipe = vec![[0u8; 32]; 16];
        for i in 0..16 {
            ref_xmss[i] = seq512_xmss_tweaked(&pk_seed, &adrs_list[i], &nodes[i], use_hw);
            assert_eq!(
                xor2_xmss_tweaked_fused_single(&adrs_list[i], &nodes[i], use_hw),
                xor2_xmss_tweaked_iv(&adrs_list[i], &nodes[i], use_hw),
                "XOR2 XMSS-tweaked fused diverged from reference"
            );
        }
        seq512_xmss_tweaked_batch_pipelined_fused(&pk_seed, &adrs_list, &nodes, &mut out_xmss_pipe, use_hw);
        assert_eq!(out_xmss_pipe, ref_xmss, "XMSS-tweaked Seq512 pipelined diverged");

        // 4. Verify tweak sensitivity (changing PK.seed or ADRS changes digest)
        let mut pk2 = pk_seed;
        pk2[31] ^= 0x01;
        let mut adrs2 = adrs_list[0];
        adrs2[31] ^= 0x01;
        assert_ne!(ref_xmss[0], seq512_xmss_tweaked(&pk2, &adrs_list[0], &nodes[0], use_hw));
        assert_ne!(ref_xmss[0], seq512_xmss_tweaked(&pk_seed, &adrs2, &nodes[0], use_hw));
    }
}
