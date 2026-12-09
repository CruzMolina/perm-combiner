import PermCombiner.Composition
import PermCombiner.FailureModes

/-!
# Machine-Checked Bijectivity of Unwrapped Inner Hash Permutations

Because `PermCombiner.FailureModes.non_bijective_collision_propagates` proves that
sequential permutation composition collapses if ANY unwrapped component is
non-bijective, every unwrapped inner primitive must be formally verified to be
a bijection.

This module constructs explicit inverses and proves exact bijectivity (with zero
`sorry`, zero external dependencies, and zero `bv_decide`/`native_decide`) for all
four hash families discussed by Vitalik Buterin and Arthur Breitman (Dec 8, 2026):

1. **SHA-256 & SHA-512** full 256-bit and 512-bit inner permutations (`sha256PermBij`, `sha512PermBij`),
   matching the invertible step exposed by ARMv8 `SHA256H`/`SHA512H` and x86 `SHA256RNDS2`.
2. **BLAKE2b** full 1,024-bit multi-round inner permutation (`blake2bRoundBij`, `blake2bPermBij`,
   built from exact quarter-round `blake2bGBij`).
3. **Skein / Threefish-512** full 512-bit multi-round inner permutation (`threefish512RoundBij`,
   `threefish512PermBij`, built from exact `threefishMixBij`, subkey injection, and word permutation `π`).
4. **Keccak-f[1600]** full 1,600-bit multi-round permutation (`keccakRoundBij` = `ι ∘ χ ∘ π ∘ ρ ∘ θ`,
   `keccakFPermBij`), via `χ⁴ = id` (order 4 on every lane width) and `M¹⁹² = id` for the 320-bit
   column-parity operator `θ` (using the algebraic Frobenius identity `M⁶⁴ = N`, `N³ = id`).
-/

namespace PermCombiner

/-! ### Elementary BitVec Bijections -/

private theorem rotateLeft_rotateRight_eq {w : Nat} (x : BitVec w) (r : Nat) :
    (x.rotateRight r).rotateLeft r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hrm : r % w < w := Nat.mod_lt r hw
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split
  · split
    · omega
    · simp only [show w - r % w + i < w by omega, decide_true, Bool.true_and]
      congr 1; omega
  · split
    · congr 1; omega
    · omega

private theorem rotateRight_rotateLeft_eq {w : Nat} (x : BitVec w) (r : Nat) :
    (x.rotateLeft r).rotateRight r = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have hrm : r % w < w := Nat.mod_lt r hw
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_rotateRight, hi, decide_true, Bool.true_and]
  split
  · split
    · omega
    · simp only [show r % w + i < w by omega, decide_true, Bool.true_and]
      congr 1; omega
  · split
    · congr 1; omega
    · omega

/-- Right-rotation is a bijection on `BitVec w` with inverse `rotateLeft`. -/
def rotateRightBij (w r : Nat) : Bijection (BitVec w) where
  toFun := fun x => x.rotateRight r
  invFun := fun x => x.rotateLeft r
  left_inv x := rotateLeft_rotateRight_eq x r
  right_inv x := rotateRight_rotateLeft_eq x r

/-- Modular addition by a constant `k` is a bijection on `BitVec w`. -/
def addConstBij {w : Nat} (k : BitVec w) : Bijection (BitVec w) where
  toFun := fun x => x + k
  invFun := fun y => y - k
  left_inv x := BitVec.add_sub_cancel x k
  right_inv y := BitVec.sub_add_cancel y k

/-- Bitwise XOR by a constant `k` is a bijection on `BitVec w`. -/
def xorConstBij {w : Nat} (k : BitVec w) : Bijection (BitVec w) where
  toFun := fun x => x ^^^ k
  invFun := fun y => y ^^^ k
  left_inv x := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  right_inv y := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ### 1. SHA-256 and SHA-512 Inner Compression Round Bijections -/

/-- 8-word internal compression state of SHA-2 (`w = 32` for SHA-256, `w = 64` for SHA-512). -/
structure Sha2State (w : Nat) where
  a : BitVec w
  b : BitVec w
  c : BitVec w
  d : BitVec w
  e : BitVec w
  f : BitVec w
  g : BitVec w
  h : BitVec w
  deriving DecidableEq

/-- FIPS 180-4 `Ch(x, y, z) = (x ∧ y) ⊕ (¬x ∧ z)`. -/
def sha2Ch {w : Nat} (x y z : BitVec w) : BitVec w :=
  (x &&& y) ^^^ ((~~~x) &&& z)

/-- FIPS 180-4 `Maj(x, y, z) = (x ∧ y) ⊕ (x ∧ z) ⊕ (y ∧ z)`. -/
def sha2Maj {w : Nat} (x y z : BitVec w) : BitVec w :=
  (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)

/--
One SHA-2 compression round on 8 words (`w = 32` or `w = 64`) with diffusion
functions `sig0, sig1` and round constant + message schedule word `kw = K[i] + W[i]`.
This is the exact invertible step exposed by hardware SHA-2 round instructions.
-/
def sha2RoundBij {w : Nat} (sig0 sig1 : BitVec w → BitVec w) (kw : BitVec w) :
    Bijection (Sha2State w) where
  toFun := fun s =>
    let t1 := s.h + (sig1 s.e + sha2Ch s.e s.f s.g + kw)
    let t2 := sig0 s.a + sha2Maj s.a s.b s.c
    { a := t1 + t2
      b := s.a
      c := s.b
      d := s.c
      e := s.d + t1
      f := s.e
      g := s.f
      h := s.g }
  invFun := fun s =>
    let t2 := sig0 s.b + sha2Maj s.b s.c s.d
    let t1 := s.a - t2
    { a := s.b
      b := s.c
      c := s.d
      d := s.e - t1
      e := s.f
      f := s.g
      g := s.h
      h := t1 - (sig1 s.f + sha2Ch s.f s.g s.h + kw) }
  left_inv s := by
    cases s with
    | mk a b c d e f g h =>
      simp only [Sha2State.mk.injEq, true_and]
      constructor
      · rw [BitVec.add_sub_cancel, BitVec.add_sub_cancel]
      · rw [BitVec.add_sub_cancel, BitVec.add_sub_cancel]
  right_inv s := by
    cases s with
    | mk a b c d e f g h =>
      simp only [Sha2State.mk.injEq, true_and, and_true]
      constructor
      · rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
      · rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]

/-- FIPS 180-4 SHA-256 `Σ₀(x)` and `Σ₁(x)`. -/
def sha256Sigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 2 ^^^ x.rotateRight 13 ^^^ x.rotateRight 22

def sha256Sigma1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 6 ^^^ x.rotateRight 11 ^^^ x.rotateRight 25

/-- FIPS 180-4 SHA-512 `Σ₀(x)` and `Σ₁(x)`. -/
def sha512Sigma0 (x : BitVec 64) : BitVec 64 :=
  x.rotateRight 28 ^^^ x.rotateRight 34 ^^^ x.rotateRight 39

def sha512Sigma1 (x : BitVec 64) : BitVec 64 :=
  x.rotateRight 14 ^^^ x.rotateRight 18 ^^^ x.rotateRight 41

/-- Full SHA-256 inner permutation for any 64-word schedule `kws` is a bijection on 256 bits. -/
def sha256PermBij (kws : List (BitVec 32)) : Bijection (Sha2State 32) :=
  Bijection.composeList (kws.map (sha2RoundBij sha256Sigma0 sha256Sigma1))

/-- Full SHA-512 inner permutation for any 80-word schedule `kws` is a bijection on 512 bits. -/
def sha512PermBij (kws : List (BitVec 64)) : Bijection (Sha2State 64) :=
  Bijection.composeList (kws.map (sha2RoundBij sha512Sigma0 sha512Sigma1))

/-! ### 2. BLAKE2b / BLAKE2s Quarter-Round `G` Bijection -/

/-- 4-word quarter-round tuple `(a, b, c, d)` for BLAKE2b (`w = 64`) or BLAKE2s (`w = 32`). -/
structure BlakeQuad (w : Nat) where
  a : BitVec w
  b : BitVec w
  c : BitVec w
  d : BitVec w
  deriving DecidableEq

private def blakeHalfAD {w : Nat} (r : Nat) (m : BitVec w) : Bijection (BlakeQuad w) where
  toFun := fun q =>
    let a' := q.a + q.b + m
    { a := a', b := q.b, c := q.c, d := (q.d ^^^ a').rotateRight r }
  invFun := fun q =>
    { a := q.a - m - q.b
      b := q.b
      c := q.c
      d := q.d.rotateLeft r ^^^ q.a }
  left_inv q := by
    cases q with
    | mk a b c d =>
      simp only [BlakeQuad.mk.injEq, true_and]
      constructor
      · rw [BitVec.add_sub_cancel, BitVec.add_sub_cancel]
      · rw [rotateLeft_rotateRight_eq, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  right_inv q := by
    cases q with
    | mk a b c d =>
      simp only [BlakeQuad.mk.injEq, true_and]
      have ha : a - m - b + b + m = a := by
        rw [BitVec.sub_add_cancel, BitVec.sub_add_cancel]
      refine ⟨ha, ?_⟩
      rw [ha, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, rotateRight_rotateLeft_eq]

private def blakeHalfCB {w : Nat} (r : Nat) : Bijection (BlakeQuad w) where
  toFun := fun q =>
    let c' := q.c + q.d
    { a := q.a, b := (q.b ^^^ c').rotateRight r, c := c', d := q.d }
  invFun := fun q =>
    { a := q.a
      b := q.b.rotateLeft r ^^^ q.c
      c := q.c - q.d
      d := q.d }
  left_inv q := by
    cases q with
    | mk a b c d =>
      simp only [BlakeQuad.mk.injEq, true_and, and_true]
      refine ⟨?_, BitVec.add_sub_cancel c d⟩
      rw [rotateLeft_rotateRight_eq, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  right_inv q := by
    cases q with
    | mk a b c d =>
      simp only [BlakeQuad.mk.injEq, true_and, and_true]
      refine ⟨?_, BitVec.sub_add_cancel c d⟩
      rw [BitVec.sub_add_cancel, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero,
        rotateRight_rotateLeft_eq]

/-- Exact RFC 7693 BLAKE2 quarter-round `G` is a bijection for all rotations and message words. -/
def blakeGBij {w : Nat} (r1 r2 r3 r4 : Nat) (mx my : BitVec w) : Bijection (BlakeQuad w) :=
  (blakeHalfCB r4).comp ((blakeHalfAD r3 my).comp ((blakeHalfCB r2).comp (blakeHalfAD r1 mx)))

/-- Exact BLAKE2b quarter-round `G` (rotations 32, 24, 16, 63 on 64-bit words). -/
def blake2bGBij (mx my : BitVec 64) : Bijection (BlakeQuad 64) :=
  blakeGBij 32 24 16 63 mx my

/-- Exact BLAKE2s quarter-round `G` (rotations 16, 12, 8, 7 on 32-bit words). -/
def blake2sGBij (mx my : BitVec 32) : Bijection (BlakeQuad 32) :=
  blakeGBij 16 12 8 7 mx my

/-- Full 16-word (1,024-bit) BLAKE2b internal state. -/
abbrev Blake2bState := Fin 16 → BitVec 64

/-- Lift a 4-word `BlakeQuad 64` bijection onto 4 pairwise-distinct indices of `Blake2bState`. -/
def blake2bSlotBij (i0 i1 i2 i3 : Fin 16)
    (h01 : i0 ≠ i1) (h02 : i0 ≠ i2) (h03 : i0 ≠ i3)
    (h12 : i1 ≠ i2) (h13 : i1 ≠ i3) (h23 : i2 ≠ i3)
    (q : Bijection (BlakeQuad 64)) : Bijection Blake2bState where
  toFun := fun v =>
    let r := q.toFun ⟨v i0, v i1, v i2, v i3⟩
    fun idx =>
      if idx = i0 then r.a
      else if idx = i1 then r.b
      else if idx = i2 then r.c
      else if idx = i3 then r.d
      else v idx
  invFun := fun v =>
    let r := q.invFun ⟨v i0, v i1, v i2, v i3⟩
    fun idx =>
      if idx = i0 then r.a
      else if idx = i1 then r.b
      else if idx = i2 then r.c
      else if idx = i3 then r.d
      else v idx
  left_inv v := by
    have hq : q.invFun (q.toFun ⟨v i0, v i1, v i2, v i3⟩) = ⟨v i0, v i1, v i2, v i3⟩ :=
      q.left_inv _
    funext idx
    simp only [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, ↓reduceIte, hq]
    split <;> rename_i c0
    · subst c0; rfl
    · split <;> rename_i c1
      · subst c1; rfl
      · split <;> rename_i c2
        · subst c2; rfl
        · split <;> rename_i c3
          · subst c3; rfl
          · rfl
  right_inv v := by
    have hq : q.toFun (q.invFun ⟨v i0, v i1, v i2, v i3⟩) = ⟨v i0, v i1, v i2, v i3⟩ :=
      q.right_inv _
    funext idx
    simp only [h01.symm, h02.symm, h03.symm, h12.symm, h13.symm, h23.symm, ↓reduceIte, hq]
    split <;> rename_i c0
    · subst c0; rfl
    · split <;> rename_i c1
      · subst c1; rfl
      · split <;> rename_i c2
        · subst c2; rfl
        · split <;> rename_i c3
          · subst c3; rfl
          · rfl

/-- Full RFC 7693 BLAKE2b round (4 column `G`s + 4 diagonal `G`s) is a 1,024-bit bijection. -/
def blake2bRoundBij (m : Fin 16 → BitVec 64) (σ : Fin 16 → Fin 16) : Bijection Blake2bState :=
  Bijection.composeList [
    blake2bSlotBij 3 4 9 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (blake2bGBij (m (σ 14)) (m (σ 15))),
    blake2bSlotBij 2 7 8 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (blake2bGBij (m (σ 12)) (m (σ 13))),
    blake2bSlotBij 1 6 11 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (blake2bGBij (m (σ 10)) (m (σ 11))),
    blake2bSlotBij 0 5 10 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (blake2bGBij (m (σ 8)) (m (σ 9))),
    blake2bSlotBij 3 7 11 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (blake2bGBij (m (σ 6)) (m (σ 7))),
    blake2bSlotBij 2 6 10 14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (blake2bGBij (m (σ 4)) (m (σ 5))),
    blake2bSlotBij 1 5 9 13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (blake2bGBij (m (σ 2)) (m (σ 3))),
    blake2bSlotBij 0 4 8 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (blake2bGBij (m (σ 0)) (m (σ 1)))
  ]

/-- Full 12-round (or arbitrary schedule) 1,024-bit BLAKE2b inner permutation is a bijection. -/
def blake2bPermBij (m : Fin 16 → BitVec 64) (sigmas : List (Fin 16 → Fin 16)) :
    Bijection Blake2bState :=
  Bijection.composeList (sigmas.map (blake2bRoundBij m))

/-! ### 3. Skein / Threefish `MIX` Bijection -/

/-- Exact Skein 1.3 / Threefish `MIX(x₀, x₁) = (x₀ + x₁, rotl_r(x₁) ⊕ (x₀ + x₁))`. -/
def threefishMixBij (r : Nat) : Bijection (BitVec 64 × BitVec 64) where
  toFun := fun p =>
    let y0 := p.1 + p.2
    let y1 := p.2.rotateLeft r ^^^ y0
    (y0, y1)
  invFun := fun p =>
    let x1 := (p.2 ^^^ p.1).rotateRight r
    let x0 := p.1 - x1
    (x0, x1)
  left_inv p := by
    cases p with
    | mk x0 x1 =>
      simp only [Prod.mk.injEq]
      have hx1 : (x1.rotateLeft r ^^^ (x0 + x1) ^^^ (x0 + x1)).rotateRight r = x1 := by
        rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, rotateRight_rotateLeft_eq]
      refine ⟨?_, hx1⟩
      rw [hx1, BitVec.add_sub_cancel]
  right_inv p := by
    cases p with
    | mk y0 y1 =>
      simp only [Prod.mk.injEq]
      have hy0 : y0 - (y1 ^^^ y0).rotateRight r + (y1 ^^^ y0).rotateRight r = y0 :=
        BitVec.sub_add_cancel _ _
      refine ⟨hy0, ?_⟩
      rw [hy0, rotateLeft_rotateRight_eq, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Full 8-word (512-bit) Threefish-512 state. -/
abbrev Threefish512State := Fin 8 → BitVec 64

/-- Word-wise subkey addition `x[i] ↦ x[i] + sk[i]` on `Threefish512State`. -/
def threefish512SubkeyBij (sk : Threefish512State) : Bijection Threefish512State where
  toFun := fun x i => x i + sk i
  invFun := fun y i => y i - sk i
  left_inv x := by funext i; exact BitVec.add_sub_cancel (x i) (sk i)
  right_inv y := by funext i; exact BitVec.sub_add_cancel (y i) (sk i)

/-- Parallel 4-pair `MIX` layer on `Threefish512State` for round rotations `(r0, r1, r2, r3)`. -/
def threefish512MixLayerBij (r0 r1 r2 r3 : Nat) : Bijection Threefish512State where
  toFun := fun x i =>
    match i with
    | ⟨0, _⟩ => ((threefishMixBij r0).toFun (x 0, x 1)).1
    | ⟨1, _⟩ => ((threefishMixBij r0).toFun (x 0, x 1)).2
    | ⟨2, _⟩ => ((threefishMixBij r1).toFun (x 2, x 3)).1
    | ⟨3, _⟩ => ((threefishMixBij r1).toFun (x 2, x 3)).2
    | ⟨4, _⟩ => ((threefishMixBij r2).toFun (x 4, x 5)).1
    | ⟨5, _⟩ => ((threefishMixBij r2).toFun (x 4, x 5)).2
    | ⟨6, _⟩ => ((threefishMixBij r3).toFun (x 6, x 7)).1
    | ⟨7, _⟩ => ((threefishMixBij r3).toFun (x 6, x 7)).2
  invFun := fun y i =>
    match i with
    | ⟨0, _⟩ => ((threefishMixBij r0).invFun (y 0, y 1)).1
    | ⟨1, _⟩ => ((threefishMixBij r0).invFun (y 0, y 1)).2
    | ⟨2, _⟩ => ((threefishMixBij r1).invFun (y 2, y 3)).1
    | ⟨3, _⟩ => ((threefishMixBij r1).invFun (y 2, y 3)).2
    | ⟨4, _⟩ => ((threefishMixBij r2).invFun (y 4, y 5)).1
    | ⟨5, _⟩ => ((threefishMixBij r2).invFun (y 4, y 5)).2
    | ⟨6, _⟩ => ((threefishMixBij r3).invFun (y 6, y 7)).1
    | ⟨7, _⟩ => ((threefishMixBij r3).invFun (y 6, y 7)).2
  left_inv x := by
    funext i
    match i with
    | ⟨0, _⟩ => exact congrArg Prod.fst ((threefishMixBij r0).left_inv (x 0, x 1))
    | ⟨1, _⟩ => exact congrArg Prod.snd ((threefishMixBij r0).left_inv (x 0, x 1))
    | ⟨2, _⟩ => exact congrArg Prod.fst ((threefishMixBij r1).left_inv (x 2, x 3))
    | ⟨3, _⟩ => exact congrArg Prod.snd ((threefishMixBij r1).left_inv (x 2, x 3))
    | ⟨4, _⟩ => exact congrArg Prod.fst ((threefishMixBij r2).left_inv (x 4, x 5))
    | ⟨5, _⟩ => exact congrArg Prod.snd ((threefishMixBij r2).left_inv (x 4, x 5))
    | ⟨6, _⟩ => exact congrArg Prod.fst ((threefishMixBij r3).left_inv (x 6, x 7))
    | ⟨7, _⟩ => exact congrArg Prod.snd ((threefishMixBij r3).left_inv (x 6, x 7))
  right_inv y := by
    funext i
    match i with
    | ⟨0, _⟩ => exact congrArg Prod.fst ((threefishMixBij r0).right_inv (y 0, y 1))
    | ⟨1, _⟩ => exact congrArg Prod.snd ((threefishMixBij r0).right_inv (y 0, y 1))
    | ⟨2, _⟩ => exact congrArg Prod.fst ((threefishMixBij r1).right_inv (y 2, y 3))
    | ⟨3, _⟩ => exact congrArg Prod.snd ((threefishMixBij r1).right_inv (y 2, y 3))
    | ⟨4, _⟩ => exact congrArg Prod.fst ((threefishMixBij r2).right_inv (y 4, y 5))
    | ⟨5, _⟩ => exact congrArg Prod.snd ((threefishMixBij r2).right_inv (y 4, y 5))
    | ⟨6, _⟩ => exact congrArg Prod.fst ((threefishMixBij r3).right_inv (y 6, y 7))
    | ⟨7, _⟩ => exact congrArg Prod.snd ((threefishMixBij r3).right_inv (y 6, y 7))

private def tfPiFwd : Fin 8 → Fin 8
  | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 6 | ⟨5, _⟩ => 5 | ⟨6, _⟩ => 0 | ⟨7, _⟩ => 3

private def tfPiInv : Fin 8 → Fin 8
  | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 7
  | ⟨4, _⟩ => 2 | ⟨5, _⟩ => 5 | ⟨6, _⟩ => 4 | ⟨7, _⟩ => 3

private theorem tfPi_left : ∀ i : Fin 8, tfPiFwd (tfPiInv i) = i := by decide
private theorem tfPi_right : ∀ i : Fin 8, tfPiInv (tfPiFwd i) = i := by decide

/-- Exact Skein 1.3 Threefish-512 word permutation `π = [2, 1, 4, 7, 6, 5, 0, 3]`. -/
def threefish512PiBij : Bijection Threefish512State where
  toFun := fun x i => x (tfPiFwd i)
  invFun := fun y i => y (tfPiInv i)
  left_inv x := by funext i; dsimp only; rw [tfPi_left i]
  right_inv y := by funext i; dsimp only; rw [tfPi_right i]

/-- Full Threefish-512 round (`π ∘ MIX_layer`) is a 512-bit bijection. -/
def threefish512RoundBij (r0 r1 r2 r3 : Nat) : Bijection Threefish512State :=
  threefish512PiBij.comp (threefish512MixLayerBij r0 r1 r2 r3)

/-- Full multi-round Threefish-512 permutation (subkey injections + rounds) is a 512-bit bijection. -/
def threefish512PermBij (steps : List (Bijection Threefish512State)) :
    Bijection Threefish512State :=
  Bijection.composeList steps

/-! ### 4. Full 1,600-Bit Keccak-f[1600] Round Bijection (`ι ∘ χ ∘ π ∘ ρ ∘ θ`) -/

/-- 5-lane Keccak row / column-parity vector (`5 × BitVec w`). -/
abbrev KeccakRow (w : Nat) := Fin 5 → BitVec w

/-- Full 25-lane Keccak state (`5 × 5` matrix of `BitVec 64` = 1,600 bits). -/
abbrev KeccakState := Fin 5 → Fin 5 → BitVec 64

/-- Keccak nonlinear step `χ` on a 5-lane row of arbitrary lane width `w`. -/
def keccakChiRow {w : Nat} (a : KeccakRow w) : KeccakRow w :=
  fun i => a i ^^^ ((~~~a (i + 1)) &&& a (i + 2))

private theorem keccakChiBit_pow4 (a0 a1 a2 a3 a4 : Bool) :
    let step := fun (b0 b1 b2 b3 b4 : Bool) =>
      (xor b0 (!b1 && b2), xor b1 (!b2 && b3), xor b2 (!b3 && b4),
       xor b3 (!b4 && b0), xor b4 (!b0 && b1))
    let s1 := step a0 a1 a2 a3 a4
    let s2 := step s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2
    let s3 := step s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 s2.2.2.2.2
    let s4 := step s3.1 s3.2.1 s3.2.2.1 s3.2.2.2.1 s3.2.2.2.2
    s4 = (a0, a1, a2, a3, a4) := by
  cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> rfl

private theorem keccakChiRow_pow4 {w : Nat} (a : KeccakRow w) :
    keccakChiRow (keccakChiRow (keccakChiRow (keccakChiRow a))) = a := by
  funext x
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hbit := keccakChiBit_pow4
    ((a 0).getLsbD j) ((a 1).getLsbD j) ((a 2).getLsbD j)
    ((a 3).getLsbD j) ((a 4).getLsbD j)
  match x with
  | ⟨0, _⟩ =>
    have h0 := congrArg Prod.fst hbit
    simpa [keccakChiRow, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hj] using h0
  | ⟨1, _⟩ =>
    have h1 := congrArg (fun p => p.2.1) hbit
    simpa [keccakChiRow, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hj] using h1
  | ⟨2, _⟩ =>
    have h2 := congrArg (fun p => p.2.2.1) hbit
    simpa [keccakChiRow, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hj] using h2
  | ⟨3, _⟩ =>
    have h3 := congrArg (fun p => p.2.2.2.1) hbit
    simpa [keccakChiRow, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hj] using h3
  | ⟨4, _⟩ =>
    have h4 := congrArg (fun p => p.2.2.2.2) hbit
    simpa [keccakChiRow, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hj] using h4

/-- Exact bijection proof for Keccak `χ` on a 5-lane row (using `χ⁻¹ = χ³`). -/
def keccakChiRowBij (w : Nat) : Bijection (KeccakRow w) where
  toFun := keccakChiRow
  invFun := fun b => keccakChiRow (keccakChiRow (keccakChiRow b))
  left_inv := keccakChiRow_pow4
  right_inv := keccakChiRow_pow4

/-- Full-state Keccak `χ` bijection on `KeccakState` (applied independently to each of 5 rows). -/
def keccakChiBij : Bijection KeccakState where
  toFun := fun A x y => (keccakChiRowBij 64).toFun (fun x' => A x' y) x
  invFun := fun B x y => (keccakChiRowBij 64).invFun (fun x' => B x' y) x
  left_inv A := by
    funext x y
    exact congrFun ((keccakChiRowBij 64).left_inv (fun x' => A x' y)) x
  right_inv B := by
    funext x y
    exact congrFun ((keccakChiRowBij 64).right_inv (fun x' => B x' y)) x

/-- Full-state Keccak `ρ` bijection (lane-wise bit rotation by arbitrary offsets `off x y`). -/
def keccakRhoBij (off : Fin 5 → Fin 5 → Nat) : Bijection KeccakState where
  toFun := fun A x y => (A x y).rotateLeft (off x y)
  invFun := fun B x y => (B x y).rotateRight (off x y)
  left_inv A := by
    funext x y
    exact rotateRight_rotateLeft_eq (A x y) (off x y)
  right_inv B := by
    funext x y
    exact rotateLeft_rotateRight_eq (B x y) (off x y)

private theorem fin5_pi_left : ∀ x y : Fin 5, y + 3 * (2 * x + 3 * y) = x := by decide
private theorem fin5_pi_right : ∀ u v : Fin 5, 2 * (u + 3 * v) + 3 * u = v := by decide

/--
Full-state Keccak `π` bijection: `(x, y) ↦ (y, 2x + 3y mod 5)`, whose exact inverse
is `(u, v) ↦ (u + 3v mod 5, u)` (since `2(u + 3v) + 3u = 5u + 6v ≡ v mod 5`).
-/
def keccakPiBij : Bijection KeccakState where
  toFun := fun A x y => A (x + 3 * y) x
  invFun := fun B u v => B v (2 * u + 3 * v)
  left_inv A := by
    funext x y
    dsimp only
    rw [fin5_pi_left x y]
  right_inv B := by
    funext u v
    dsimp only
    rw [fin5_pi_right u v]

/-- Full-state Keccak `ι` bijection (XOR round constant `rc` into lane `(0, 0)`). -/
def keccakIotaBij (rc : BitVec 64) : Bijection KeccakState where
  toFun := fun A x y => if x = 0 ∧ y = 0 then A x y ^^^ rc else A x y
  invFun := fun B x y => if x = 0 ∧ y = 0 then B x y ^^^ rc else B x y
  left_inv A := by
    funext x y
    by_cases h : x = 0 ∧ y = 0
    · simp [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · simp [h]
  right_inv B := by
    funext x y
    by_cases h : x = 0 ∧ y = 0
    · simp [h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    · simp [h]

/-! #### Exact Algebraic Bijectivity of 1,600-Bit Keccak `θ` (`M¹⁹² = id`) -/

/-- Column parity `C[x] = ⊕_{y=0}^4 A[x, y]`. -/
def keccakColParity (A : KeccakState) : KeccakRow 64 :=
  fun x => A x 0 ^^^ A x 1 ^^^ A x 2 ^^^ A x 3 ^^^ A x 4

/-- `θ` diffusion mask `D[x] = C[x - 1] ⊕ rotl₁(C[x + 1])`. -/
def keccakThetaD (C : KeccakRow 64) : KeccakRow 64 :=
  fun x => C (x - 1) ^^^ (C (x + 1)).rotateLeft 1

/-- Linear column-parity operator `M(C) = C ⊕ D(C)` induced on `C` by `θ`. -/
def keccakThetaM (C : KeccakRow 64) : KeccakRow 64 :=
  fun x => C x ^^^ keccakThetaD C x

/-- Iterate a function `n` times. -/
def iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

private theorem xor_five_const {w : Nat} (a0 a1 a2 a3 a4 d : BitVec w) :
    (a0 ^^^ d) ^^^ (a1 ^^^ d) ^^^ (a2 ^^^ d) ^^^ (a3 ^^^ d) ^^^ (a4 ^^^ d) =
      (a0 ^^^ a1 ^^^ a2 ^^^ a3 ^^^ a4) ^^^ d := by
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp only [BitVec.getLsbD_xor]
  cases a0.getLsbD j <;> cases a1.getLsbD j <;> cases a2.getLsbD j <;>
    cases a3.getLsbD j <;> cases a4.getLsbD j <;> cases d.getLsbD j <;> rfl

/--
Key linear-algebraic identity for Keccak `θ`: because each column has 5 (odd) lanes,
applying `A'[x, y] = A[x, y] ⊕ D[x]` updates the column parity by `C' = M(C)`.
-/
theorem keccakColParity_theta (A : KeccakState) :
    keccakColParity (fun x y => A x y ^^^ keccakThetaD (keccakColParity A) x) =
      keccakThetaM (keccakColParity A) := by
  funext x
  exact xor_five_const (A x 0) (A x 1) (A x 2) (A x 3) (A x 4)
    (keccakThetaD (keccakColParity A) x)

/-- Parameterized power `P_k(C)[x] = C[x] ⊕ C[x - s] ⊕ rotl_r(C[x + s])` for `M^(2^k)`. -/
private def thetaPowOp (s : Fin 5) (r : Nat) (C : KeccakRow 64) : KeccakRow 64 :=
  fun x => C x ^^^ C (x - s) ^^^ (C (x + s)).rotateLeft r

private theorem bitvec_rotateLeft_xor (a b : BitVec 64) (r : Nat) :
    (a ^^^ b).rotateLeft r = a.rotateLeft r ^^^ b.rotateLeft r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_rotateLeft, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and]
  split <;> simp

private theorem bitvec_rotateLeft_add (a : BitVec 64) (r₁ r₂ : Nat) :
    (a.rotateLeft r₁).rotateLeft r₂ = a.rotateLeft (r₁ + r₂) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hmod : (r₁ + r₂) % 64 = (r₁ % 64 + r₂ % 64) % 64 := Nat.add_mod r₁ r₂ 64
  simp only [BitVec.getLsbD_rotateLeft, hi, decide_true, Bool.true_and]
  split <;> split <;> split <;>
    (try simp only [show 64 - r₂ % 64 + i < 64 by omega, decide_true, Bool.true_and]) <;>
    (try simp only [show i - r₂ % 64 < 64 by omega, decide_true, Bool.true_and]) <;>
    first | omega | (congr 1; omega)

private theorem bitvec_rotateLeft_64 (a : BitVec 64) : a.rotateLeft 64 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem bool_frobenius_sq (a b c d e f : Bool) :
    xor (xor (xor (xor a b) c) (xor (xor b d) e)) (xor (xor c e) f) =
      xor (xor a d) f := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

private theorem fin5_sub_add : ∀ x s : Fin 5, x - s + s = x := by decide
private theorem fin5_add_sub : ∀ x s : Fin 5, x + s - s = x := by decide
private theorem fin5_sub_sub : ∀ x s : Fin 5, x - s - s = x - (s + s) := by decide
private theorem fin5_add_add : ∀ x s : Fin 5, x + s + s = x + (s + s) := by decide
private theorem fin5_sub_four : ∀ x : Fin 5, x - (4 : Fin 5) = x + 1 := by decide
private theorem fin5_add_four : ∀ x : Fin 5, x + (4 : Fin 5) = x - 1 := by decide

/-- Frobenius doubling over GF(2): squaring `thetaPowOp s r` yields `thetaPowOp (s + s) (r + r)`. -/
private theorem thetaPowOp_sq (s : Fin 5) (r : Nat) (C : KeccakRow 64) :
    thetaPowOp s r (thetaPowOp s r C) = thetaPowOp (s + s) (r + r) C := by
  funext x
  simp only [thetaPowOp, bitvec_rotateLeft_xor, bitvec_rotateLeft_add,
    fin5_sub_add, fin5_add_sub, fin5_sub_sub, fin5_add_add]
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  simp only [BitVec.getLsbD_xor]
  exact bool_frobenius_sq _ _ _ _ _ _

private theorem iter_add {α : Type u} (f : α → α) (m n : Nat) (x : α) :
    iter f (m + n) x = iter f m (iter f n x) := by
  induction m with
  | zero => simp [iter]
  | succ m ih => simp [Nat.succ_add, iter, ih]

/-- `M⁶⁴(C)[x] = C[x] ⊕ C[x + 1] ⊕ C[x - 1]` (since `64 ≡ 4 ≡ -1 mod 5` and `rotl₆₄ = id`). -/
private theorem keccakThetaM_64 (C : KeccakRow 64) :
    iter keccakThetaM 64 C = fun x => C x ^^^ C (x + 1) ^^^ C (x - 1) := by
  have h1 : keccakThetaM = thetaPowOp 1 1 := by
    funext v x
    simp [keccakThetaM, keccakThetaD, thetaPowOp, BitVec.xor_assoc]
  have h2 : ∀ v, iter keccakThetaM 2 v = thetaPowOp 2 2 v := fun v => by
    simp only [iter, h1]; exact thetaPowOp_sq 1 1 v
  have h4 : ∀ v, iter keccakThetaM 4 v = thetaPowOp 4 4 v := fun v => by
    calc iter keccakThetaM 4 v
        = iter keccakThetaM (2 + 2) v := rfl
      _ = iter keccakThetaM 2 (iter keccakThetaM 2 v) := iter_add _ 2 2 v
      _ = thetaPowOp 2 2 (thetaPowOp 2 2 v) := by rw [h2, h2]
      _ = thetaPowOp 4 4 v := thetaPowOp_sq 2 2 v
  have h8 : ∀ v, iter keccakThetaM 8 v = thetaPowOp 3 8 v := fun v => by
    calc iter keccakThetaM 8 v
        = iter keccakThetaM (4 + 4) v := rfl
      _ = iter keccakThetaM 4 (iter keccakThetaM 4 v) := iter_add _ 4 4 v
      _ = thetaPowOp 4 4 (thetaPowOp 4 4 v) := by rw [h4, h4]
      _ = thetaPowOp 3 8 v := thetaPowOp_sq 4 4 v
  have h16 : ∀ v, iter keccakThetaM 16 v = thetaPowOp 1 16 v := fun v => by
    calc iter keccakThetaM 16 v
        = iter keccakThetaM (8 + 8) v := rfl
      _ = iter keccakThetaM 8 (iter keccakThetaM 8 v) := iter_add _ 8 8 v
      _ = thetaPowOp 3 8 (thetaPowOp 3 8 v) := by rw [h8, h8]
      _ = thetaPowOp 1 16 v := thetaPowOp_sq 3 8 v
  have h32 : ∀ v, iter keccakThetaM 32 v = thetaPowOp 2 32 v := fun v => by
    calc iter keccakThetaM 32 v
        = iter keccakThetaM (16 + 16) v := rfl
      _ = iter keccakThetaM 16 (iter keccakThetaM 16 v) := iter_add _ 16 16 v
      _ = thetaPowOp 1 16 (thetaPowOp 1 16 v) := by rw [h16, h16]
      _ = thetaPowOp 2 32 v := thetaPowOp_sq 1 16 v
  have h64 : iter keccakThetaM 64 C = thetaPowOp 4 64 C := by
    calc iter keccakThetaM 64 C
        = iter keccakThetaM (32 + 32) C := rfl
      _ = iter keccakThetaM 32 (iter keccakThetaM 32 C) := iter_add _ 32 32 C
      _ = thetaPowOp 2 32 (thetaPowOp 2 32 C) := by rw [h32, h32]
      _ = thetaPowOp 4 64 C := thetaPowOp_sq 2 32 C
  rw [h64]
  funext x
  simp only [thetaPowOp, bitvec_rotateLeft_64, fin5_sub_four, fin5_add_four]

private theorem thetaN_bit_cube (c0 c1 c2 c3 c4 : Bool) :
    let step := fun (a0 a1 a2 a3 a4 : Bool) =>
      (xor (xor a0 a1) a4, xor (xor a1 a2) a0, xor (xor a2 a3) a1,
       xor (xor a3 a4) a2, xor (xor a4 a0) a3)
    let s1 := step c0 c1 c2 c3 c4
    let s2 := step s1.1 s1.2.1 s1.2.2.1 s1.2.2.2.1 s1.2.2.2.2
    let s3 := step s2.1 s2.2.1 s2.2.2.1 s2.2.2.2.1 s2.2.2.2.2
    s3 = (c0, c1, c2, c3, c4) := by
  cases c0 <;> cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> rfl

/-- The 5-lane map `N(C)[x] = C[x] ⊕ C[x + 1] ⊕ C[x - 1]` has exact order 3 (`N³ = id`). -/
private theorem keccakThetaN_cube (C : KeccakRow 64) :
    let N : KeccakRow 64 → KeccakRow 64 := fun v x => v x ^^^ v (x + 1) ^^^ v (x - 1)
    N (N (N C)) = C := by
  intro N
  funext x
  apply BitVec.eq_of_getLsbD_eq
  intro j _
  have hbit := thetaN_bit_cube
    ((C 0).getLsbD j) ((C 1).getLsbD j) ((C 2).getLsbD j)
    ((C 3).getLsbD j) ((C 4).getLsbD j)
  match x with
  | ⟨0, _⟩ =>
    have h0 := congrArg Prod.fst hbit
    simpa [N, BitVec.getLsbD_xor] using h0
  | ⟨1, _⟩ =>
    have h1 := congrArg (fun p => p.2.1) hbit
    simpa [N, BitVec.getLsbD_xor] using h1
  | ⟨2, _⟩ =>
    have h2 := congrArg (fun p => p.2.2.1) hbit
    simpa [N, BitVec.getLsbD_xor] using h2
  | ⟨3, _⟩ =>
    have h3 := congrArg (fun p => p.2.2.2.1) hbit
    simpa [N, BitVec.getLsbD_xor] using h3
  | ⟨4, _⟩ =>
    have h4 := congrArg (fun p => p.2.2.2.2) hbit
    simpa [N, BitVec.getLsbD_xor] using h4

/-- Exact order of the 320-bit Keccak-f[1600] `θ` column-parity operator: `M¹⁹² = id`. -/
theorem keccakThetaM_192 (C : KeccakRow 64) : iter keccakThetaM 192 C = C := by
  rw [show (192 : Nat) = 64 + (64 + 64) from rfl, iter_add, iter_add,
    keccakThetaM_64, keccakThetaM_64, keccakThetaM_64]
  exact keccakThetaN_cube C

/-- Explicit bijection for the 320-bit `θ` parity map (`M⁻¹ = M¹⁹¹`). -/
def keccakThetaMBij : Bijection (KeccakRow 64) where
  toFun := keccakThetaM
  invFun := iter keccakThetaM 191
  left_inv C := by
    have h := keccakThetaM_192 C
    rw [show (192 : Nat) = 191 + 1 from rfl, iter_add] at h
    exact h
  right_inv C := keccakThetaM_192 C

/-- Full 1,600-bit Keccak-f[1600] `θ` step is an exact bijection. -/
def keccakThetaBij : Bijection KeccakState where
  toFun := fun A x y => A x y ^^^ keccakThetaD (keccakColParity A) x
  invFun := fun B x y => B x y ^^^ keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) x
  left_inv A := by
    funext x y
    rw [keccakColParity_theta]
    have hinv : keccakThetaMBij.invFun (keccakThetaM (keccakColParity A)) = keccakColParity A :=
      keccakThetaMBij.left_inv (keccakColParity A)
    rw [hinv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  right_inv B := by
    funext x y
    have hC : keccakColParity (fun x y =>
        B x y ^^^ keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) x) =
        keccakThetaMBij.invFun (keccakColParity B) := by
      funext u
      have h5 := xor_five_const (B u 0) (B u 1) (B u 2) (B u 3) (B u 4)
        (keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) u)
      change (B u 0 ^^^ keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) u) ^^^
          (B u 1 ^^^ keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) u) ^^^
          (B u 2 ^^^ keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) u) ^^^
          (B u 3 ^^^ keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) u) ^^^
          (B u 4 ^^^ keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) u) = _
      rw [h5]
      have hM : keccakThetaM (keccakThetaMBij.invFun (keccakColParity B)) u =
          keccakColParity B u := congrFun (keccakThetaMBij.right_inv (keccakColParity B)) u
      change keccakColParity B u ^^^ keccakThetaD (keccakThetaMBij.invFun (keccakColParity B)) u = _
      rw [← hM]
      simp only [keccakThetaM, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [hC, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Full 1,600-bit Keccak-f[1600] round function `ι ∘ χ ∘ π ∘ ρ ∘ θ` is an exact bijection. -/
def keccakRoundBij (off : Fin 5 → Fin 5 → Nat) (rc : BitVec 64) : Bijection KeccakState :=
  (keccakIotaBij rc).comp
    (keccakChiBij.comp (keccakPiBij.comp ((keccakRhoBij off).comp keccakThetaBij)))

/-- Full 24-round (or arbitrary round-list) Keccak-f[1600] permutation is an exact bijection. -/
def keccakFPermBij (off : Fin 5 → Fin 5 → Nat) (rcs : List (BitVec 64)) : Bijection KeccakState :=
  Bijection.composeList (rcs.map (keccakRoundBij off))

end PermCombiner
