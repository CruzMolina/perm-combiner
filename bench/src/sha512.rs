//! FIPS 180-4 SHA-512: portable + ARMv8.2 hardware (`sha3` feature includes SHA-512
//! intrinsics `vsha512hq_u64`/`vsha512h2q_u64` on aarch64), exposing both the full
//! hash and the unwrapped 80-round 512-bit inner permutation.

pub const IV: [u64; 8] = [
    0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
    0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179,
];

pub const K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

/// Portable unwrapped 80-round SHA-512 inner permutation (512-bit state, NO feed-forward).
#[inline]
pub fn perm_portable(state: &mut [u64; 8], block: &[u8; 128]) {
    let mut w = [0u64; 80];
    for i in 0..16 {
        w[i] = u64::from_be_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
    }
    for i in 16..80 {
        let s0 = w[i - 15].rotate_right(1) ^ w[i - 15].rotate_right(8) ^ (w[i - 15] >> 7);
        let s1 = w[i - 2].rotate_right(19) ^ w[i - 2].rotate_right(61) ^ (w[i - 2] >> 6);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..80 {
        let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
        let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
        let maj = (a & b) ^ (a & c) ^ (b & c);
        let t2 = s0.wrapping_add(maj);
        h = g;
        g = f;
        f = e;
        e = d.wrapping_add(t1);
        d = c;
        c = b;
        b = a;
        a = t1.wrapping_add(t2);
    }
    *state = [a, b, c, d, e, f, g, h];
}

/// ARMv8.2 hardware-accelerated unwrapped 80-round SHA-512 inner permutation
/// (uses `vsha512hq_u64`/`vsha512h2q_u64`/`vsha512su0q_u64`/`vsha512su1q_u64` directly).
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha3")]
pub unsafe fn perm_hw(state: &mut [u64; 8], block: &[u8; 128]) {
    use std::arch::aarch64::*;
    let mut ab = vld1q_u64(state.as_ptr());
    let mut cd = vld1q_u64(state.as_ptr().add(2));
    let mut ef = vld1q_u64(state.as_ptr().add(4));
    let mut gh = vld1q_u64(state.as_ptr().add(6));

    let load_be = |off: usize| -> uint64x2_t {
        let b = vld1q_u8(block.as_ptr().add(off));
        vreinterpretq_u64_u8(vrev64q_u8(b))
    };
    let mut w = [
        load_be(0), load_be(16), load_be(32), load_be(48),
        load_be(64), load_be(80), load_be(96), load_be(112),
    ];

    macro_rules! two_rounds {
        ($k_idx:expr, $wi:expr) => {{
            let kv = vld1q_u64(K.as_ptr().add($k_idx));
            let wk = vaddq_u64($wi, kv);
            let sum = vaddq_u64(gh, vextq_u64(wk, wk, 1));
            let ms = vsha512hq_u64(sum, vextq_u64(ef, gh, 1), vextq_u64(cd, ef, 1));
            let new_cd = vaddq_u64(cd, ms);
            let new_ab = vsha512h2q_u64(ms, cd, ab);
            gh = ef;
            ef = new_cd;
            cd = ab;
            ab = new_ab;
        }};
    }

    // 80 rounds in 40 pairs of 2 rounds; schedule update every pair for first 32 pairs
    for i in 0..40 {
        let idx = i & 7;
        two_rounds!(2 * i, w[idx]);
        if i < 32 {
            let w0 = w[idx];
            let w1 = w[(idx + 1) & 7];
            let w4 = w[(idx + 4) & 7];
            let w5 = w[(idx + 5) & 7];
            let w7 = w[(idx + 7) & 7];
            let t = vsha512su0q_u64(w0, w1);
            w[idx] = vsha512su1q_u64(t, w7, vextq_u64(w4, w5, 1));
        }
    }

    vst1q_u64(state.as_mut_ptr(), ab);
    vst1q_u64(state.as_mut_ptr().add(2), cd);
    vst1q_u64(state.as_mut_ptr().add(4), ef);
    vst1q_u64(state.as_mut_ptr().add(6), gh);
}

#[inline]
pub fn perm_best(state: &mut [u64; 8], block: &[u8; 128], use_hw: bool) {
    #[cfg(target_arch = "aarch64")]
    if use_hw {
        unsafe { perm_hw(state, block) };
        return;
    }
    let _ = use_hw;
    perm_portable(state, block);
}

/// Standard FIPS 180-4 SHA-512 (Davies-Meyer compression over `perm_best`).
pub fn hash(data: &[u8], use_hw: bool) -> [u8; 64] {
    let mut state = IV;
    let mut offset = 0;
    while offset + 128 <= data.len() {
        let block: &[u8; 128] = data[offset..offset + 128].try_into().unwrap();
        let saved = state;
        perm_best(&mut state, block, use_hw);
        for i in 0..8 {
            state[i] = state[i].wrapping_add(saved[i]);
        }
        offset += 128;
    }
    let rem = data.len() - offset;
    let mut buf = [0u8; 256];
    buf[..rem].copy_from_slice(&data[offset..]);
    buf[rem] = 0x80;
    let total_bits = (data.len() as u128) * 8;
    let pad_len = if rem + 1 + 16 <= 128 { 128 } else { 256 };
    buf[pad_len - 16..pad_len].copy_from_slice(&total_bits.to_be_bytes());

    let mut pos = 0;
    while pos < pad_len {
        let block: &[u8; 128] = buf[pos..pos + 128].try_into().unwrap();
        let saved = state;
        perm_best(&mut state, block, use_hw);
        for i in 0..8 {
            state[i] = state[i].wrapping_add(saved[i]);
        }
        pos += 128;
    }
    let mut out = [0u8; 64];
    for i in 0..8 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_be_bytes());
    }
    out
}

/// Build the single padded 128-byte SHA-512 block for any fixed 64-byte message.
#[inline(always)]
pub fn pad_block_64(msg: &[u8; 64]) -> [u8; 128] {
    let mut buf = [0u8; 128];
    buf[..64].copy_from_slice(msg);
    buf[64] = 0x80;
    // 64 bytes = 512 bits = 0x0200 in big-endian u128 at bytes 112..128
    buf[126] = 0x02;
    buf[127] = 0x00;
    buf
}

/// 2-way intra-core interleaved ARMv8.2 hardware SHA-512 inner permutation
/// (independent 512-bit states AND independent 128-byte message blocks).
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha3")]
pub unsafe fn perm_hw_2x(
    s0: &mut [u64; 8],
    b0: &[u8; 128],
    s1: &mut [u64; 8],
    b1: &[u8; 128],
) {
    use std::arch::aarch64::*;
    let mut ab0 = vld1q_u64(s0.as_ptr());
    let mut cd0 = vld1q_u64(s0.as_ptr().add(2));
    let mut ef0 = vld1q_u64(s0.as_ptr().add(4));
    let mut gh0 = vld1q_u64(s0.as_ptr().add(6));

    let mut ab1 = vld1q_u64(s1.as_ptr());
    let mut cd1 = vld1q_u64(s1.as_ptr().add(2));
    let mut ef1 = vld1q_u64(s1.as_ptr().add(4));
    let mut gh1 = vld1q_u64(s1.as_ptr().add(6));

    let load_be = |blk: &[u8; 128], off: usize| -> uint64x2_t {
        let b = vld1q_u8(blk.as_ptr().add(off));
        vreinterpretq_u64_u8(vrev64q_u8(b))
    };
    let mut w0 = [
        load_be(b0, 0), load_be(b0, 16), load_be(b0, 32), load_be(b0, 48),
        load_be(b0, 64), load_be(b0, 80), load_be(b0, 96), load_be(b0, 112),
    ];
    let mut w1 = [
        load_be(b1, 0), load_be(b1, 16), load_be(b1, 32), load_be(b1, 48),
        load_be(b1, 64), load_be(b1, 80), load_be(b1, 96), load_be(b1, 112),
    ];

    macro_rules! step_pair {
        ($k_idx:expr, $idx:expr) => {{
            let kv = vld1q_u64(K.as_ptr().add($k_idx));
            let wk0 = vaddq_u64(w0[$idx], kv);
            let wk1 = vaddq_u64(w1[$idx], kv);
            let sum0 = vaddq_u64(gh0, vextq_u64(wk0, wk0, 1));
            let sum1 = vaddq_u64(gh1, vextq_u64(wk1, wk1, 1));
            let ms0 = vsha512hq_u64(sum0, vextq_u64(ef0, gh0, 1), vextq_u64(cd0, ef0, 1));
            let ms1 = vsha512hq_u64(sum1, vextq_u64(ef1, gh1, 1), vextq_u64(cd1, ef1, 1));
            let new_cd0 = vaddq_u64(cd0, ms0);
            let new_cd1 = vaddq_u64(cd1, ms1);
            let new_ab0 = vsha512h2q_u64(ms0, cd0, ab0);
            let new_ab1 = vsha512h2q_u64(ms1, cd1, ab1);
            gh0 = ef0;
            ef0 = new_cd0;
            cd0 = ab0;
            ab0 = new_ab0;
            gh1 = ef1;
            ef1 = new_cd1;
            cd1 = ab1;
            ab1 = new_ab1;
        }};
    }

    for i in 0..40 {
        let idx = i & 7;
        step_pair!(2 * i, idx);
        if i < 32 {
            let t0 = vsha512su0q_u64(w0[idx], w0[(idx + 1) & 7]);
            let t1 = vsha512su0q_u64(w1[idx], w1[(idx + 1) & 7]);
            w0[idx] = vsha512su1q_u64(t0, w0[(idx + 7) & 7], vextq_u64(w0[(idx + 4) & 7], w0[(idx + 5) & 7], 1));
            w1[idx] = vsha512su1q_u64(t1, w1[(idx + 7) & 7], vextq_u64(w1[(idx + 4) & 7], w1[(idx + 5) & 7], 1));
        }
    }

    vst1q_u64(s0.as_mut_ptr(), ab0);
    vst1q_u64(s0.as_mut_ptr().add(2), cd0);
    vst1q_u64(s0.as_mut_ptr().add(4), ef0);
    vst1q_u64(s0.as_mut_ptr().add(6), gh0);

    vst1q_u64(s1.as_mut_ptr(), ab1);
    vst1q_u64(s1.as_mut_ptr().add(2), cd1);
    vst1q_u64(s1.as_mut_ptr().add(4), ef1);
    vst1q_u64(s1.as_mut_ptr().add(6), gh1);
}

/// 4-way intra-core interleaved ARMv8.2 hardware SHA-512 inner permutation
/// sharing one fixed 128-byte block (unkeyed Seq512 batching).
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha3")]
pub unsafe fn perm_hw_4x_shared_blk(states: &mut [[u64; 8]; 4], block: &[u8; 128]) {
    use std::arch::aarch64::*;
    let mut ab = [
        vld1q_u64(states[0].as_ptr()),
        vld1q_u64(states[1].as_ptr()),
        vld1q_u64(states[2].as_ptr()),
        vld1q_u64(states[3].as_ptr()),
    ];
    let mut cd = [
        vld1q_u64(states[0].as_ptr().add(2)),
        vld1q_u64(states[1].as_ptr().add(2)),
        vld1q_u64(states[2].as_ptr().add(2)),
        vld1q_u64(states[3].as_ptr().add(2)),
    ];
    let mut ef = [
        vld1q_u64(states[0].as_ptr().add(4)),
        vld1q_u64(states[1].as_ptr().add(4)),
        vld1q_u64(states[2].as_ptr().add(4)),
        vld1q_u64(states[3].as_ptr().add(4)),
    ];
    let mut gh = [
        vld1q_u64(states[0].as_ptr().add(6)),
        vld1q_u64(states[1].as_ptr().add(6)),
        vld1q_u64(states[2].as_ptr().add(6)),
        vld1q_u64(states[3].as_ptr().add(6)),
    ];

    let load_be = |off: usize| -> uint64x2_t {
        let b = vld1q_u8(block.as_ptr().add(off));
        vreinterpretq_u64_u8(vrev64q_u8(b))
    };
    let mut w = [
        load_be(0), load_be(16), load_be(32), load_be(48),
        load_be(64), load_be(80), load_be(96), load_be(112),
    ];

    for i in 0..40 {
        let idx = i & 7;
        let kv = vld1q_u64(K.as_ptr().add(2 * i));
        let wk = vaddq_u64(w[idx], kv);
        let wk_sw = vextq_u64(wk, wk, 1);

        let sum0 = vaddq_u64(gh[0], wk_sw);
        let sum1 = vaddq_u64(gh[1], wk_sw);
        let sum2 = vaddq_u64(gh[2], wk_sw);
        let sum3 = vaddq_u64(gh[3], wk_sw);

        let ms0 = vsha512hq_u64(sum0, vextq_u64(ef[0], gh[0], 1), vextq_u64(cd[0], ef[0], 1));
        let ms1 = vsha512hq_u64(sum1, vextq_u64(ef[1], gh[1], 1), vextq_u64(cd[1], ef[1], 1));
        let ms2 = vsha512hq_u64(sum2, vextq_u64(ef[2], gh[2], 1), vextq_u64(cd[2], ef[2], 1));
        let ms3 = vsha512hq_u64(sum3, vextq_u64(ef[3], gh[3], 1), vextq_u64(cd[3], ef[3], 1));

        let ncd0 = vaddq_u64(cd[0], ms0);
        let ncd1 = vaddq_u64(cd[1], ms1);
        let ncd2 = vaddq_u64(cd[2], ms2);
        let ncd3 = vaddq_u64(cd[3], ms3);

        let nab0 = vsha512h2q_u64(ms0, cd[0], ab[0]);
        let nab1 = vsha512h2q_u64(ms1, cd[1], ab[1]);
        let nab2 = vsha512h2q_u64(ms2, cd[2], ab[2]);
        let nab3 = vsha512h2q_u64(ms3, cd[3], ab[3]);

        gh[0] = ef[0]; ef[0] = ncd0; cd[0] = ab[0]; ab[0] = nab0;
        gh[1] = ef[1]; ef[1] = ncd1; cd[1] = ab[1]; ab[1] = nab1;
        gh[2] = ef[2]; ef[2] = ncd2; cd[2] = ab[2]; ab[2] = nab2;
        gh[3] = ef[3]; ef[3] = ncd3; cd[3] = ab[3]; ab[3] = nab3;

        if i < 32 {
            let t = vsha512su0q_u64(w[idx], w[(idx + 1) & 7]);
            w[idx] = vsha512su1q_u64(t, w[(idx + 7) & 7], vextq_u64(w[(idx + 4) & 7], w[(idx + 5) & 7], 1));
        }
    }

    for lane in 0..4 {
        vst1q_u64(states[lane].as_mut_ptr(), ab[lane]);
        vst1q_u64(states[lane].as_mut_ptr().add(2), cd[lane]);
        vst1q_u64(states[lane].as_mut_ptr().add(4), ef[lane]);
        vst1q_u64(states[lane].as_mut_ptr().add(6), gh[lane]);
    }
}

/// 2-way intra-core interleaved full FIPS 180-4 SHA-512 (truncated to 256 bits) for 64-byte inputs.
#[inline]
pub fn hash_64b_2x(m0: &[u8; 64], m1: &[u8; 64], use_hw: bool) -> ([u8; 32], [u8; 32]) {
    let b0 = pad_block_64(m0);
    let b1 = pad_block_64(m1);
    let mut s0 = IV;
    let mut s1 = IV;
    #[cfg(target_arch = "aarch64")]
    if use_hw {
        unsafe { perm_hw_2x(&mut s0, &b0, &mut s1, &b1) };
    } else {
        perm_portable(&mut s0, &b0);
        perm_portable(&mut s1, &b1);
    }
    #[cfg(not(target_arch = "aarch64"))]
    {
        let _ = use_hw;
        perm_portable(&mut s0, &b0);
        perm_portable(&mut s1, &b1);
    }
    let mut out0 = [0u8; 32];
    let mut out1 = [0u8; 32];
    for i in 0..4 {
        out0[8 * i..8 * i + 8].copy_from_slice(&s0[i].wrapping_add(IV[i]).to_be_bytes());
        out1[8 * i..8 * i + 8].copy_from_slice(&s1[i].wrapping_add(IV[i]).to_be_bytes());
    }
    (out0, out1)
}

/// Heterogeneous single-core fused loop: interleaves ARMv8.2 NEON SHA-512 inner perm
/// (40 round-pairs on NEON crypto pipes) with portable Threefish-512 (72 rounds on
/// scalar integer ALU pipes) in the same loop body, with disjoint register files.
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha3")]
pub unsafe fn perm_hw_and_threefish_fused(
    sha_state: &mut [u64; 8],
    sha_block: &[u8; 128],
    tf_state: &mut [u64; 8],
    tf_key: &[u64; 8],
    tf_tweak: &[u64; 2],
) {
    use crate::skein::{threefish_add_subkey, threefish_key_schedule, threefish_round, ROT};
    use std::arch::aarch64::*;

    let mut ab = vld1q_u64(sha_state.as_ptr());
    let mut cd = vld1q_u64(sha_state.as_ptr().add(2));
    let mut ef = vld1q_u64(sha_state.as_ptr().add(4));
    let mut gh = vld1q_u64(sha_state.as_ptr().add(6));

    let load_be = |off: usize| -> uint64x2_t {
        let b = vld1q_u8(sha_block.as_ptr().add(off));
        vreinterpretq_u64_u8(vrev64q_u8(b))
    };
    let mut w = [
        load_be(0), load_be(16), load_be(32), load_be(48),
        load_be(64), load_be(80), load_be(96), load_be(112),
    ];

    let (kw, tw) = threefish_key_schedule(tf_key, tf_tweak);
    let mut x = *tf_state;

    macro_rules! sha_pair {
        ($i:expr, update) => {{
            let idx = $i & 7;
            let kv = vld1q_u64(K.as_ptr().add(2 * $i));
            let wk = vaddq_u64(w[idx], kv);
            let sum = vaddq_u64(gh, vextq_u64(wk, wk, 1));
            let ms = vsha512hq_u64(sum, vextq_u64(ef, gh, 1), vextq_u64(cd, ef, 1));
            let new_cd = vaddq_u64(cd, ms);
            let new_ab = vsha512h2q_u64(ms, cd, ab);
            gh = ef;
            ef = new_cd;
            cd = ab;
            ab = new_ab;
            if $i < 32 {
                let t = vsha512su0q_u64(w[idx], w[(idx + 1) & 7]);
                w[idx] = vsha512su1q_u64(t, w[(idx + 7) & 7], vextq_u64(w[(idx + 4) & 7], w[(idx + 5) & 7], 1));
            }
        }};
        ($i:expr, final) => {{
            let idx = $i & 7;
            let kv = vld1q_u64(K.as_ptr().add(2 * $i));
            let wk = vaddq_u64(w[idx], kv);
            let sum = vaddq_u64(gh, vextq_u64(wk, wk, 1));
            let ms = vsha512hq_u64(sum, vextq_u64(ef, gh, 1), vextq_u64(cd, ef, 1));
            let new_cd = vaddq_u64(cd, ms);
            let new_ab = vsha512h2q_u64(ms, cd, ab);
            gh = ef;
            ef = new_cd;
            cd = ab;
            ab = new_ab;
        }};
    }

    // 18 Threefish subkey groups (72 rounds) overlapped with first 36 SHA-512 round-pairs
    for d in 0..18usize {
        let rbase = (d & 1) * 4;
        threefish_add_subkey(&mut x, &kw, &tw, d);
        sha_pair!(2 * d, update);
        threefish_round(&mut x, &ROT[rbase]);
        threefish_round(&mut x, &ROT[rbase + 1]);
        sha_pair!(2 * d + 1, update);
        threefish_round(&mut x, &ROT[rbase + 2]);
        threefish_round(&mut x, &ROT[rbase + 3]);
    }
    threefish_add_subkey(&mut x, &kw, &tw, 18);
    // Remaining 4 SHA-512 round-pairs (rounds 72..80)
    sha_pair!(36, final);
    sha_pair!(37, final);
    sha_pair!(38, final);
    sha_pair!(39, final);

    vst1q_u64(sha_state.as_mut_ptr(), ab);
    vst1q_u64(sha_state.as_mut_ptr().add(2), cd);
    vst1q_u64(sha_state.as_mut_ptr().add(4), ef);
    vst1q_u64(sha_state.as_mut_ptr().add(6), gh);
    *tf_state = x;
}

/// Safe wrapper for heterogeneous fused SHA-512 perm + Threefish-512 perm.
#[inline]
pub fn perm_and_threefish_fused(
    sha_state: &mut [u64; 8],
    sha_block: &[u8; 128],
    tf_state: &mut [u64; 8],
    tf_key: &[u64; 8],
    tf_tweak: &[u64; 2],
    use_hw: bool,
) {
    #[cfg(target_arch = "aarch64")]
    if use_hw {
        unsafe { perm_hw_and_threefish_fused(sha_state, sha_block, tf_state, tf_key, tf_tweak) };
        return;
    }
    let _ = use_hw;
    perm_portable(sha_state, sha_block);
    crate::skein::threefish512_perm(tf_state, tf_key, tf_tweak);
}
