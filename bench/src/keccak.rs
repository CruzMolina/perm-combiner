//! FIPS 202 Keccak-f[1600] & SHA3-256: portable + ARMv8.2-SHA3 hardware
//! (`veor3q_u64`, `vrax1q_u64`, `vxarq_u64`, `vbcaxq_u64` via NEON 2-lane ops
//! or scalar-pair dispatch).

pub const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

/// Portable FIPS 202 Keccak-f[1600] permutation.
#[inline]
pub fn perm_portable(a: &mut [u64; 25]) {
    for &rc in &RC {
        // Theta
        let mut c = [0u64; 5];
        for x in 0..5 {
            c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
        }
        for x in 0..5 {
            let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                a[x + 5 * y] ^= d;
            }
        }
        // Rho + Pi
        let mut cur = a[1];
        for i in 0..24 {
            let j = PI[i];
            let tmp = a[j];
            a[j] = cur.rotate_left(RHO[i]);
            cur = tmp;
        }
        // Chi
        for y in (0..25).step_by(5) {
            let t = [a[y], a[y + 1], a[y + 2], a[y + 3], a[y + 4]];
            for x in 0..5 {
                a[y + x] = t[x] ^ ((!t[(x + 1) % 5]) & t[(x + 2) % 5]);
            }
        }
        // Iota
        a[0] ^= rc;
    }
}

/// ARMv8.2-SHA3 hardware-accelerated Keccak-f[1600] using `veor3q_u64`, `vrax1q_u64`,
/// and `vbcaxq_u64` (2-lane SIMD inside theta and chi, plus 1-lane ops on Apple Silicon).
#[cfg(target_arch = "aarch64")]
#[target_feature(enable = "sha3")]
pub unsafe fn perm_hw(a: &mut [u64; 25]) {
    use std::arch::aarch64::*;

    #[inline(always)]
    unsafe fn eor3_2(x: uint64x2_t, y: uint64x2_t, z: uint64x2_t) -> uint64x2_t {
        veor3q_u64(x, y, z)
    }

    for &rc in &RC {
        // Theta column parities using EOR3 (pairs (0,1), (2,3), and scalar 4)
        let r0a = vld1q_u64(a.as_ptr().add(0));
        let r1a = vld1q_u64(a.as_ptr().add(5));
        let r2a = vld1q_u64(a.as_ptr().add(10));
        let r3a = vld1q_u64(a.as_ptr().add(15));
        let r4a = vld1q_u64(a.as_ptr().add(20));
        let c01 = eor3_2(eor3_2(r0a, r1a, r2a), r3a, r4a);

        let r0b = vld1q_u64(a.as_ptr().add(2));
        let r1b = vld1q_u64(a.as_ptr().add(7));
        let r2b = vld1q_u64(a.as_ptr().add(12));
        let r3b = vld1q_u64(a.as_ptr().add(17));
        let r4b = vld1q_u64(a.as_ptr().add(22));
        let c23 = eor3_2(eor3_2(r0b, r1b, r2b), r3b, r4b);

        let c0 = vgetq_lane_u64(c01, 0);
        let c1 = vgetq_lane_u64(c01, 1);
        let c2 = vgetq_lane_u64(c23, 0);
        let c3 = vgetq_lane_u64(c23, 1);
        let c4 = a[4] ^ a[9] ^ a[14] ^ a[19] ^ a[24];

        // D[x] = C[x-1] ^ rotl(C[x+1], 1) using RAX1
        let c_m1_01 = vcombine_u64(vcreate_u64(c4), vcreate_u64(c0));
        let c_p1_01 = vcombine_u64(vcreate_u64(c1), vcreate_u64(c2));
        let d01 = vrax1q_u64(c_m1_01, c_p1_01);

        let c_m1_23 = vcombine_u64(vcreate_u64(c1), vcreate_u64(c2));
        let c_p1_23 = vcombine_u64(vcreate_u64(c3), vcreate_u64(c4));
        let d23 = vrax1q_u64(c_m1_23, c_p1_23);

        let d4 = c3 ^ c0.rotate_left(1);

        for y in 0..5 {
            let base = 5 * y;
            let v01 = veorq_u64(vld1q_u64(a.as_ptr().add(base)), d01);
            let v23 = veorq_u64(vld1q_u64(a.as_ptr().add(base + 2)), d23);
            vst1q_u64(a.as_mut_ptr().add(base), v01);
            vst1q_u64(a.as_mut_ptr().add(base + 2), v23);
            a[base + 4] ^= d4;
        }

        // Rho + Pi (scalar 64-bit ROR/ROL on M2 Pro is 1-cycle)
        let mut cur = a[1];
        for i in 0..24 {
            let j = PI[i];
            let tmp = a[j];
            a[j] = cur.rotate_left(RHO[i]);
            cur = tmp;
        }

        // Chi using BCAX (bcax(a, b, c) = a ^ (b & ~c) -> pass (t[x], t[x+2], t[x+1]))
        for y in (0..25).step_by(5) {
            let t01 = vld1q_u64(a.as_ptr().add(y));
            let t12 = vld1q_u64(a.as_ptr().add(y + 1));
            let t23 = vld1q_u64(a.as_ptr().add(y + 2));
            let t34 = vld1q_u64(a.as_ptr().add(y + 3));
            let t40 = vcombine_u64(vcreate_u64(a[y + 4]), vcreate_u64(a[y]));

            let o01 = vbcaxq_u64(t01, t23, t12);
            let o23 = vbcaxq_u64(t23, t40, t34);
            let o4 = a[y + 4] ^ ((!a[y]) & a[y + 1]);

            vst1q_u64(a.as_mut_ptr().add(y), o01);
            vst1q_u64(a.as_mut_ptr().add(y + 2), o23);
            a[y + 4] = o4;
        }

        // Iota
        a[0] ^= rc;
    }
}

/// Fast single-lane Keccak-f[1600] selector.
/// Note: ARMv8.2-SHA3 instructions (`EOR3`/`RAX1`/`XAR`/`BCAX`) operate on 128-bit
/// NEON registers (`uint64x2_t`), so for a *single* unbatched state crossing between
/// scalar and NEON lanes is slower on Apple M2 Pro than keeping all 25 lanes in
/// scalar 64-bit GPRs (`perm_portable`). `perm_hw` is retained for direct comparison
/// and KAT verification.
#[inline]
pub fn perm_best(a: &mut [u64; 25], _use_hw: bool) {
    perm_portable(a);
}

/// Standard FIPS 202 SHA3-256 (rate = 136 bytes, domain suffix 0x06, pad10*1).
pub fn sha3_256(data: &[u8], use_hw: bool) -> [u8; 32] {
    const RATE: usize = 136;
    let mut state = [0u64; 25];
    let mut offset = 0;
    while offset + RATE <= data.len() {
        for i in 0..(RATE / 8) {
            let w = u64::from_le_bytes(data[offset + 8 * i..offset + 8 * i + 8].try_into().unwrap());
            state[i] ^= w;
        }
        perm_best(&mut state, use_hw);
        offset += RATE;
    }
    let mut block = [0u8; RATE];
    let rem = data.len() - offset;
    block[..rem].copy_from_slice(&data[offset..]);
    block[rem] ^= 0x06;
    block[RATE - 1] ^= 0x80;
    for i in 0..(RATE / 8) {
        let w = u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
        state[i] ^= w;
    }
    perm_best(&mut state, use_hw);
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&state[i].to_le_bytes());
    }
    out
}
