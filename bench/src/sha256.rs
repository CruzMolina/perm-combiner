//! FIPS 180-4 SHA-256: portable + ARMv8 hardware (`sha2` intrinsics),
//! exposing both the full hash and the unwrapped 64-round inner permutation.

pub const IV: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

pub const K: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

/// Portable unwrapped 64-round SHA-256 inner permutation (NO Davies-Meyer feed-forward).
#[inline]
pub fn perm_portable(state: &mut [u32; 8], block: &[u8; 64]) {
    let mut w = [0u32; 64];
    for i in 0..16 {
        w[i] = u32::from_be_bytes([
            block[4 * i],
            block[4 * i + 1],
            block[4 * i + 2],
            block[4 * i + 3],
        ]);
    }
    for i in 16..64 {
        let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
        let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = *state;
    for i in 0..64 {
        let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let ch = (e & f) ^ ((!e) & g);
        let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[i]).wrapping_add(w[i]);
        let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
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

/// ARMv8 hardware-accelerated unwrapped 64-round SHA-256 inner permutation
/// (uses `vsha256hq_u32` / `vsha256h2q_u32` directly without feed-forward).
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha2")]
pub unsafe fn perm_hw(state: &mut [u32; 8], block: &[u8; 64]) {
    use std::arch::aarch64::*;
    let mut s0 = vld1q_u32(state.as_ptr());
    let mut s1 = vld1q_u32(state.as_ptr().add(4));

    let load_be = |off: usize| -> uint32x4_t {
        let b = vld1q_u8(block.as_ptr().add(off));
        vreinterpretq_u32_u8(vrev32q_u8(b))
    };
    let mut m0 = load_be(0);
    let mut m1 = load_be(16);
    let mut m2 = load_be(32);
    let mut m3 = load_be(48);

    macro_rules! four_rounds {
        ($k_off:expr, $msg:expr) => {{
            let kv = vld1q_u32(K.as_ptr().add($k_off));
            let t = vaddq_u32($msg, kv);
            let old_s0 = s0;
            s0 = vsha256hq_u32(s0, s1, t);
            s1 = vsha256h2q_u32(s1, old_s0, t);
        }};
    }
    macro_rules! sched_step {
        ($m0:expr, $m1:expr, $m2:expr, $m3:expr) => {{
            $m0 = vsha256su0q_u32($m0, $m1);
            $m0 = vsha256su1q_u32($m0, $m2, $m3);
        }};
    }

    four_rounds!(0, m0);  sched_step!(m0, m1, m2, m3);
    four_rounds!(4, m1);  sched_step!(m1, m2, m3, m0);
    four_rounds!(8, m2);  sched_step!(m2, m3, m0, m1);
    four_rounds!(12, m3); sched_step!(m3, m0, m1, m2);

    four_rounds!(16, m0); sched_step!(m0, m1, m2, m3);
    four_rounds!(20, m1); sched_step!(m1, m2, m3, m0);
    four_rounds!(24, m2); sched_step!(m2, m3, m0, m1);
    four_rounds!(28, m3); sched_step!(m3, m0, m1, m2);

    four_rounds!(32, m0); sched_step!(m0, m1, m2, m3);
    four_rounds!(36, m1); sched_step!(m1, m2, m3, m0);
    four_rounds!(40, m2); sched_step!(m2, m3, m0, m1);
    four_rounds!(44, m3); sched_step!(m3, m0, m1, m2);

    four_rounds!(48, m0);
    four_rounds!(52, m1);
    four_rounds!(56, m2);
    four_rounds!(60, m3);

    vst1q_u32(state.as_mut_ptr(), s0);
    vst1q_u32(state.as_mut_ptr().add(4), s1);
}

#[inline]
pub fn perm_best(state: &mut [u32; 8], block: &[u8; 64], use_hw: bool) {
    #[cfg(target_arch = "aarch64")]
    if use_hw {
        unsafe { perm_hw(state, block) };
        return;
    }
    let _ = use_hw;
    perm_portable(state, block);
}

/// Standard FIPS 180-4 SHA-256 (Davies-Meyer compression over `perm_best`).
pub fn hash(data: &[u8], use_hw: bool) -> [u8; 32] {
    let mut state = IV;
    let mut offset = 0;
    while offset + 64 <= data.len() {
        let block: &[u8; 64] = data[offset..offset + 64].try_into().unwrap();
        let saved = state;
        perm_best(&mut state, block, use_hw);
        for i in 0..8 {
            state[i] = state[i].wrapping_add(saved[i]);
        }
        offset += 64;
    }
    let rem = data.len() - offset;
    let mut buf = [0u8; 128];
    buf[..rem].copy_from_slice(&data[offset..]);
    buf[rem] = 0x80;
    let total_bits = (data.len() as u64) * 8;
    let pad_len = if rem + 1 + 8 <= 64 { 64 } else { 128 };
    buf[pad_len - 8..pad_len].copy_from_slice(&total_bits.to_be_bytes());

    let mut pos = 0;
    while pos < pad_len {
        let block: &[u8; 64] = buf[pos..pos + 64].try_into().unwrap();
        let saved = state;
        perm_best(&mut state, block, use_hw);
        for i in 0..8 {
            state[i] = state[i].wrapping_add(saved[i]);
        }
        pos += 64;
    }
    let mut out = [0u8; 32];
    for i in 0..8 {
        out[4 * i..4 * i + 4].copy_from_slice(&state[i].to_be_bytes());
    }
    out
}
