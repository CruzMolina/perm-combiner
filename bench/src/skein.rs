//! Skein 1.3 (Threefish-512 72-round tweakable block cipher + UBI Skein-512-256).

const C240: u64 = 0x1BD1_1BDA_A9FC_1A22;

const ROT: [[u32; 4]; 8] = [
    [46, 36, 19, 37],
    [33, 27, 14, 42],
    [17, 49, 36, 39],
    [44, 9, 54, 56],
    [39, 30, 34, 24],
    [13, 50, 10, 17],
    [25, 29, 39, 43],
    [8, 35, 56, 22],
];

#[inline(always)]
fn mix(x: &mut [u64; 8], i: usize, j: usize, r: u32) {
    x[i] = x[i].wrapping_add(x[j]);
    x[j] = x[j].rotate_left(r) ^ x[i];
}

/// Unwrapped 72-round Threefish-512 inner permutation (512-bit state, NO UBI feed-forward).
#[inline]
pub fn threefish512_perm(state: &mut [u64; 8], key: &[u64; 8], tweak: &[u64; 2]) {
    let mut kw = [0u64; 9];
    let mut kp = C240;
    for i in 0..8 {
        kw[i] = key[i];
        kp ^= key[i];
    }
    kw[8] = kp;
    let tw = [tweak[0], tweak[1], tweak[0] ^ tweak[1]];

    let mut x = *state;
    for d in 0..18usize {
        // Subkey injection every 4 rounds
        let s = d;
        for i in 0..5 {
            x[i] = x[i].wrapping_add(kw[(s + i) % 9]);
        }
        x[5] = x[5].wrapping_add(kw[(s + 5) % 9]).wrapping_add(tw[s % 3]);
        x[6] = x[6].wrapping_add(kw[(s + 6) % 9]).wrapping_add(tw[(s + 1) % 3]);
        x[7] = x[7].wrapping_add(kw[(s + 7) % 9]).wrapping_add(s as u64);

        let rbase = (d & 1) * 4;
        for j in 0..4 {
            let r = &ROT[rbase + j];
            mix(&mut x, 0, 1, r[0]);
            mix(&mut x, 2, 3, r[1]);
            mix(&mut x, 4, 5, r[2]);
            mix(&mut x, 6, 7, r[3]);
            // Word permutation pi = [2, 1, 4, 7, 6, 5, 0, 3]
            let t0 = x[0];
            let t2 = x[2];
            let t4 = x[4];
            let t6 = x[6];
            let t3 = x[3];
            let t7 = x[7];
            x[0] = t2;
            x[2] = t4;
            x[4] = t6;
            x[6] = t0;
            x[3] = t7;
            x[7] = t3;
        }
    }
    // Final subkey injection (s = 18)
    let s = 18usize;
    for i in 0..5 {
        x[i] = x[i].wrapping_add(kw[(s + i) % 9]);
    }
    x[5] = x[5].wrapping_add(kw[(s + 5) % 9]).wrapping_add(tw[s % 3]);
    x[6] = x[6].wrapping_add(kw[(s + 6) % 9]).wrapping_add(tw[(s + 1) % 3]);
    x[7] = x[7].wrapping_add(kw[(s + 7) % 9]).wrapping_add(s as u64);
    *state = x;
}

fn ubi_block(chain: &mut [u64; 8], block: &[u8; 64], pos: u64, flags: u64) {
    let mut m = [0u64; 8];
    for i in 0..8 {
        m[i] = u64::from_le_bytes(block[8 * i..8 * i + 8].try_into().unwrap());
    }
    let mut s = m;
    threefish512_perm(&mut s, chain, &[pos, flags]);
    for i in 0..8 {
        chain[i] = s[i] ^ m[i];
    }
}

/// Precomputed Skein-512-256 initial chain value G_0 (from Skein 1.3 specification Table 12).
const SKEIN_512_256_IV: [u64; 8] = [
    0xCCD0_44A1_2FDB_3E13, 0xE835_9030_1A79_A9EB,
    0x55AE_A061_4F81_6E6F, 0x2A27_67A4_AE9B_94DB,
    0xEC06_025E_74DD_7683, 0xE7A4_36CD_C474_6251,
    0xC36F_BAF9_393A_D185, 0x3EED_BA18_33ED_FC13,
];

/// Standard Skein-512-256 (UBI message + UBI output stage).
pub fn skein_512_256(data: &[u8]) -> [u8; 32] {
    const T_MSG: u64 = 48 << 56;
    const T_OUT: u64 = 63 << 56;
    const T_FIRST: u64 = 1 << 62;
    const T_FINAL: u64 = 1 << 63;

    let mut chain = SKEIN_512_256_IV;
    if data.is_empty() {
        ubi_block(&mut chain, &[0u8; 64], 0, T_MSG | T_FIRST | T_FINAL);
    } else {
        let mut offset = 0usize;
        let mut first = true;
        while offset + 64 < data.len() {
            let blk: &[u8; 64] = data[offset..offset + 64].try_into().unwrap();
            let flags = T_MSG | if first { T_FIRST } else { 0 };
            ubi_block(&mut chain, blk, (offset + 64) as u64, flags);
            offset += 64;
            first = false;
        }
        let rem = data.len() - offset;
        let mut blk = [0u8; 64];
        blk[..rem].copy_from_slice(&data[offset..]);
        let flags = T_MSG | T_FINAL | if first { T_FIRST } else { 0 };
        ubi_block(&mut chain, &blk, data.len() as u64, flags);
    }

    // Output transformation: UBI(chain, 0u64_le, pos=8, T_OUT | T_FIRST | T_FINAL)
    let mut out_chain = chain;
    ubi_block(&mut out_chain, &[0u8; 64], 8, T_OUT | T_FIRST | T_FINAL);
    let mut out = [0u8; 32];
    for i in 0..4 {
        out[8 * i..8 * i + 8].copy_from_slice(&out_chain[i].to_le_bytes());
    }
    out
}
