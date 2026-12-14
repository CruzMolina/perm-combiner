import PermCombiner.Composition
import PermCombiner.QuantumAndTweak

/-!
# Combinatorial, Quotient, and Reprogramming Lemmas for QICM XMSS-T Proofs

Machine-checks the exact non-quantum mathematical foundations underlying the
post-quantum QICM security proofs of `SM-DT-TCR` (hence `SM-DT-eSPR`) and
`SM-DT-UD` for the tweaked 512-bit sequential combiner
`Th(P, T, m) = Trunc_256(Q_{P, T}(IV ⊕ m) ⊕ m)`:

1. **IV-invariance (`truncMMO_eq_truncDM_xor_iv`):**
   `Trunc_d(Q(IV ⊕ m) ⊕ m)` is equivalent via the bijection `m ↦ IV ⊕ m` and
   a constant output XOR `Trunc_d(IV)` to `Trunc_d(Q(x) ⊕ x)`.
2. **Two-sided truncated feed-forward fiber bijections (`truncDM_fwd_fiber`,
   `truncDM_bwd_fiber`):**
   On a `(d + c)`-bit state `(BitVec d × BitVec c)`, for every fixed `x` (resp. `z`)
   and every target digest `y : BitVec d`, both the forward and inverse fibers
   `{z | (z ⊕ x).1 = y}` and `{x | (z ⊕ x).1 = y}` are in explicit bijection
   with `BitVec c` (size exactly `2^c`, i.e., `2^256` for `512 → 256`).
   This establishes the exact two-sided sparsity `s_t ≤ 2^256` plugged into
   Carolan-Majenz (arXiv:2609.28469, Theorem 5.3).
3. **Distinct-tweak isolation (`distinct_tweaks_unique_target`):**
   When target tweaks `T₁, ..., T_p` are pairwise distinct (`Nodup`), any queried
   tweak matches at most one target index, eliminating any multiplicative factor
   in `p` from both `s_t` and the swap hit probability.
4. **Exact `S_N → S_{N-1}` fixed-point quotient (`fixedPointQuotientEquiv`):**
   Conditioning a uniform permutation `φ ∈ S_N` on one known pair `φ(x₀) = z₀`
   yields an exact bijection with unconditional permutations on `N - 1` elements
   (`SM-DT-TCR` Game 1 Phase 2).
5. **Exact 2-point swap reprogramming & `N`-to-1 uniformity (`reprogramBij`,
   `reprogramBij_fwd_agree`, `reprogramBij_bwd_agree`,
   `reprogramBij_preimage_equiv`):**
   Reprogramming `π` at `(x₀, z₀)` via `(swapBij (π x₀) z₀) ∘ π` agrees with `π`
   outside at most 2 forward inputs `{x₀, π⁻¹(z₀)}` and 2 inverse inputs
   `{z₀, π(x₀)}`, and every `φ` satisfying `φ(x₀) = z₀` has exact preimage in
   bijection with `α` (size `N`), proving exact uniformity of 2-point swap
   reprogramming (`SM-DT-UD` Hybrid `H₁ → H₂`).
-/

namespace PermCombiner

/-! ### 1. IV-Invariance and Two-Sided Truncated Feed-Forward Fibers -/

section TruncatedFeedForward

/-- Componentwise XOR on split `(d + c)`-bit state `BitVec d × BitVec c`. -/
def splitXor {d c : Nat} (a b : BitVec d × BitVec c) : BitVec d × BitVec c :=
  (a.1 ^^^ b.1, a.2 ^^^ b.2)

/-- Truncation of a split `(d + c)`-bit state to its `d`-bit digest. -/
def splitTrunc {d c : Nat} (a : BitVec d × BitVec c) : BitVec d := a.1

/-- Truncated MMO-style compression `Trunc_d(Q(IV ⊕ m) ⊕ m)` on a split state. -/
def truncMMO {d c : Nat} (Q : Bijection (BitVec d × BitVec c))
    (iv m : BitVec d × BitVec c) : BitVec d :=
  splitTrunc (splitXor (Q.toFun (splitXor iv m)) m)

/-- Truncated Davies-Meyer-style compression `Trunc_d(Q(x) ⊕ x)` on a split state. -/
def truncDM {d c : Nat} (Q : Bijection (BitVec d × BitVec c))
    (x : BitVec d × BitVec c) : BitVec d :=
  splitTrunc (splitXor (Q.toFun x) x)

/-- Constant XOR `m ↦ iv ⊕ m` is an involutive bijection on split states. -/
def splitXorConstBij {d c : Nat} (iv : BitVec d × BitVec c) :
    Bijection (BitVec d × BitVec c) where
  toFun := fun m => splitXor iv m
  invFun := fun x => splitXor iv x
  left_inv m := by
    cases iv; cases m
    simp only [splitXor, Prod.mk.injEq]
    constructor <;> rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv x := by
    cases iv; cases x
    simp only [splitXor, Prod.mk.injEq]
    constructor <;> rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/--
**IV-Invariance Theorem:**
Under the bijection `x = iv ⊕ m`, `truncMMO Q iv m` equals `truncDM Q x ⊕ iv.1`.
Hence collisions, second-preimages, and uniformity of digests are invariant to `iv`.
-/
theorem truncMMO_eq_truncDM_xor_iv {d c : Nat}
    (Q : Bijection (BitVec d × BitVec c)) (iv m : BitVec d × BitVec c) :
    truncMMO Q iv m = truncDM Q (splitXor iv m) ^^^ iv.1 := by
  unfold truncMMO truncDM splitTrunc splitXor
  simp only [BitVec.xor_assoc]
  have h : iv.1 ^^^ (m.1 ^^^ iv.1) = m.1 := by
    rw [BitVec.xor_comm m.1 iv.1, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  rw [h]

/--
**Exact Forward Fiber Bijection (`|{z | (z ⊕ x).1 = y}| = 2^c`):**
For any fixed input `x` and target digest `y : BitVec d`, the forward fiber
`{z : BitVec d × BitVec c // (z ⊕ x).1 = y}` is in explicit bijection with `BitVec c`.
-/
def truncDM_fwd_fiber_to {d c : Nat} (x : BitVec d × BitVec c) (y : BitVec d)
    (lo : BitVec c) : { z : BitVec d × BitVec c // splitTrunc (splitXor z x) = y } :=
  ⟨(y ^^^ x.1, lo), by
    simp [splitTrunc, splitXor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]⟩

def truncDM_fwd_fiber_from {d c : Nat} {x : BitVec d × BitVec c} {y : BitVec d}
    (z : { z : BitVec d × BitVec c // splitTrunc (splitXor z x) = y }) : BitVec c :=
  z.1.2

theorem truncDM_fwd_fiber_left {d c : Nat} (x : BitVec d × BitVec c) (y : BitVec d)
    (lo : BitVec c) :
    truncDM_fwd_fiber_from (truncDM_fwd_fiber_to x y lo) = lo :=
  rfl

theorem truncDM_fwd_fiber_right {d c : Nat} (x : BitVec d × BitVec c) (y : BitVec d)
    (z : { z : BitVec d × BitVec c // splitTrunc (splitXor z x) = y }) :
    truncDM_fwd_fiber_to x y (truncDM_fwd_fiber_from z) = z := by
  cases z with
  | mk zp h =>
    cases zp with
    | mk zhi zlo =>
      apply Subtype.ext
      simp only [truncDM_fwd_fiber_to, truncDM_fwd_fiber_from, Prod.mk.injEq, and_true]
      simp only [splitTrunc, splitXor] at h
      rw [← h, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/--
**Exact Inverse Fiber Bijection (`|{x | (z ⊕ x).1 = y}| = 2^c`):**
For any fixed output `z` and target digest `y : BitVec d`, the inverse fiber
`{x : BitVec d × BitVec c // (z ⊕ x).1 = y}` is in explicit bijection with `BitVec c`.
-/
def truncDM_bwd_fiber_to {d c : Nat} (z : BitVec d × BitVec c) (y : BitVec d)
    (lo : BitVec c) : { x : BitVec d × BitVec c // splitTrunc (splitXor z x) = y } :=
  ⟨(z.1 ^^^ y, lo), by
    simp only [splitTrunc, splitXor]
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]⟩

def truncDM_bwd_fiber_from {d c : Nat} {z : BitVec d × BitVec c} {y : BitVec d}
    (x : { x : BitVec d × BitVec c // splitTrunc (splitXor z x) = y }) : BitVec c :=
  x.1.2

theorem truncDM_bwd_fiber_left {d c : Nat} (z : BitVec d × BitVec c) (y : BitVec d)
    (lo : BitVec c) :
    truncDM_bwd_fiber_from (truncDM_bwd_fiber_to z y lo) = lo :=
  rfl

theorem truncDM_bwd_fiber_right {d c : Nat} (z : BitVec d × BitVec c) (y : BitVec d)
    (x : { x : BitVec d × BitVec c // splitTrunc (splitXor z x) = y }) :
    truncDM_bwd_fiber_to z y (truncDM_bwd_fiber_from x) = x := by
  cases x with
  | mk xp h =>
    cases xp with
    | mk xhi xlo =>
      apply Subtype.ext
      simp only [truncDM_bwd_fiber_to, truncDM_bwd_fiber_from, Prod.mk.injEq, and_true]
      simp only [splitTrunc, splitXor] at h
      rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

end TruncatedFeedForward

/-! ### 2. Distinct-Tweak Isolation (Zero Multi-Target Factor in `p`) -/

section DistinctTweaks

/--
If a list of target tweaks `ts : List τ` has no duplicates (`ts.Nodup`), then any
queried tweak `t : τ` matches at most one target index `i < ts.length`.
-/
theorem distinct_tweaks_unique_target {τ : Type u} (ts : List τ) (hnodup : ts.Nodup)
    (t : τ) (i j : Fin ts.length) (hi : ts[i] = t) (hj : ts[j] = t) : i = j := by
  induction ts with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnodup
    cases i with
    | mk iv hlt_i =>
      cases j with
      | mk jv hlt_j =>
        cases iv with
        | zero =>
          cases jv with
          | zero => rfl
          | succ jv' =>
            exfalso
            have hj' : jv' < xs.length := Nat.lt_of_succ_lt_succ hlt_j
            have hxj : x = xs[jv']'hj' := hi.trans hj.symm
            exact hxnot (hxj ▸ List.getElem_mem hj')
        | succ iv' =>
          cases jv with
          | zero =>
            exfalso
            have hi' : iv' < xs.length := Nat.lt_of_succ_lt_succ hlt_i
            have hxi : x = xs[iv']'hi' := hj.trans hi.symm
            exact hxnot (hxi ▸ List.getElem_mem hi')
          | succ jv' =>
            have hsub := ih hxs ⟨iv', Nat.lt_of_succ_lt_succ hlt_i⟩
              ⟨jv', Nat.lt_of_succ_lt_succ hlt_j⟩ hi hj
            exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hsub))

private theorem filter_eq_nil_of_not_mem {τ : Type u} [DecidableEq τ]
    (xs : List τ) (t : τ) (hnot : t ∉ xs) :
    xs.filter (fun t' => decide (t' = t)) = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hyt : y ≠ t := fun h => hnot (h ▸ List.Mem.head ys)
    have hnot' : t ∉ ys := fun h => hnot (List.Mem.tail y h)
    simp [List.filter, decide_eq_false hyt, ih hnot']

/--
Equivalently, filtering a distinct-tweak target list by equality to any queried tweak `t`
produces a list of length at most 1.
-/
theorem distinct_tweaks_filter_length_le_one {τ : Type u} [DecidableEq τ]
    (ts : List τ) (hnodup : ts.Nodup) (t : τ) :
    (ts.filter (fun t' => decide (t' = t))).length ≤ 1 := by
  induction ts with
  | nil => simp
  | cons x xs ih =>
    have ⟨hxnot, hxs⟩ := List.nodup_cons.mp hnodup
    by_cases hxt : x = t
    · subst hxt
      simp [List.filter, filter_eq_nil_of_not_mem xs x hxnot]
    · simp [List.filter, decide_eq_false hxt, ih hxs]

end DistinctTweaks

/-! ### 3. Exact `S_N → S_{N-1}` Fixed-Point Quotient (`SM-DT-TCR` Game 1 Phase 2) -/

section FixedPointQuotient

/-- Cross-type bijection (equivalence) between `α` and `β`. -/
structure Equiv (α : Type u) (β : Type v) where
  toFun : α → β
  invFun : β → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/--
Lift an unconditional permutation `ψ : Bijection β` (on `N - 1` elements) to a
permutation on `α` fixing `x₀ ↦ z₀`, using fixed public encodings
`eIn : Equiv β {x : α // x ≠ x₀}` and `eOut : Equiv β {z : α // z ≠ z₀}`.
-/
def extendFixedPointBij {α : Type u} {β : Type v} [DecidableEq α]
    (x₀ z₀ : α)
    (eIn : Equiv β { x : α // x ≠ x₀ })
    (eOut : Equiv β { z : α // z ≠ z₀ })
    (ψ : Bijection β) : Bijection α where
  toFun := fun x =>
    if hx : x = x₀ then z₀
    else (eOut.toFun (ψ.toFun (eIn.invFun ⟨x, hx⟩))).val
  invFun := fun z =>
    if hz : z = z₀ then x₀
    else (eIn.toFun (ψ.invFun (eOut.invFun ⟨z, hz⟩))).val
  left_inv x := by
    by_cases hx : x = x₀
    · subst hx; simp
    · simp only [hx, ↓reduceDIte]
      have hne : (eOut.toFun (ψ.toFun (eIn.invFun ⟨x, hx⟩))).val ≠ z₀ :=
        (eOut.toFun (ψ.toFun (eIn.invFun ⟨x, hx⟩))).property
      simp only [hne, ↓reduceDIte]
      have hsub : (⟨(eOut.toFun (ψ.toFun (eIn.invFun ⟨x, hx⟩))).val, hne⟩ : { z : α // z ≠ z₀ }) =
          eOut.toFun (ψ.toFun (eIn.invFun ⟨x, hx⟩)) := rfl
      rw [hsub, eOut.left_inv, ψ.left_inv, eIn.right_inv]
  right_inv z := by
    by_cases hz : z = z₀
    · subst hz; simp
    · simp only [hz, ↓reduceDIte]
      have hne : (eIn.toFun (ψ.invFun (eOut.invFun ⟨z, hz⟩))).val ≠ x₀ :=
        (eIn.toFun (ψ.invFun (eOut.invFun ⟨z, hz⟩))).property
      simp only [hne, ↓reduceDIte]
      have hsub : (⟨(eIn.toFun (ψ.invFun (eOut.invFun ⟨z, hz⟩))).val, hne⟩ : { x : α // x ≠ x₀ }) =
          eIn.toFun (ψ.invFun (eOut.invFun ⟨z, hz⟩)) := rfl
      rw [hsub, eIn.left_inv, ψ.right_inv, eOut.right_inv]

theorem extendFixedPointBij_at_x₀ {α : Type u} {β : Type v} [DecidableEq α]
    (x₀ z₀ : α)
    (eIn : Equiv β { x : α // x ≠ x₀ })
    (eOut : Equiv β { z : α // z ≠ z₀ })
    (ψ : Bijection β) :
    (extendFixedPointBij x₀ z₀ eIn eOut ψ).toFun x₀ = z₀ := by
  simp [extendFixedPointBij]

/--
Restrict any permutation `φ : Bijection α` satisfying `φ(x₀) = z₀` to an unconditional
permutation on `β` (`N - 1` elements).
-/
def restrictFixedPointBij {α : Type u} {β : Type v}
    (x₀ z₀ : α)
    (eIn : Equiv β { x : α // x ≠ x₀ })
    (eOut : Equiv β { z : α // z ≠ z₀ })
    (φ : { φ : Bijection α // φ.toFun x₀ = z₀ }) : Bijection β where
  toFun := fun u =>
    let x := eIn.toFun u
    have hne : φ.1.toFun x.val ≠ z₀ := by
      intro heq
      apply x.property
      exact φ.1.injective (heq.trans φ.2.symm)
    eOut.invFun ⟨φ.1.toFun x.val, hne⟩
  invFun := fun v =>
    let z := eOut.toFun v
    have hne : φ.1.invFun z.val ≠ x₀ := by
      intro heq
      apply z.property
      calc z.val = φ.1.toFun (φ.1.invFun z.val) := (φ.1.right_inv z.val).symm
        _ = φ.1.toFun x₀ := by rw [heq]
        _ = z₀ := φ.2
    eIn.invFun ⟨φ.1.invFun z.val, hne⟩
  left_inv u := by
    dsimp only
    calc eIn.invFun ⟨φ.1.invFun (eOut.toFun (eOut.invFun ⟨φ.1.toFun (eIn.toFun u).val, _⟩)).val, _⟩
        = eIn.invFun (eIn.toFun u) := by
          apply congrArg eIn.invFun
          apply Subtype.ext
          dsimp only
          rw [eOut.right_inv]
          exact φ.1.left_inv (eIn.toFun u).val
      _ = u := eIn.left_inv u
  right_inv v := by
    dsimp only
    calc eOut.invFun ⟨φ.1.toFun (eIn.toFun (eIn.invFun ⟨φ.1.invFun (eOut.toFun v).val, _⟩)).val, _⟩
        = eOut.invFun (eOut.toFun v) := by
          apply congrArg eOut.invFun
          apply Subtype.ext
          dsimp only
          rw [eIn.right_inv]
          exact φ.1.right_inv (eOut.toFun v).val
      _ = v := eOut.left_inv v

/--
**Exact `S_N → S_{N-1}` Quotient Equivalence:**
The set `{φ : Bijection α // φ(x₀) = z₀}` is in exact bijection with `Bijection β`.
Therefore, conditioning a uniform random permutation on `φ(x₀) = z₀` produces the
exact uniform distribution over `Bijection β`, and any non-trivial preimage `x* ≠ x₀`
of `φ` corresponds 1-to-1 to a pair `(u, ψ(u))` of the unconditional permutation `ψ`.
-/
def fixedPointQuotientEquiv {α : Type u} {β : Type v} [DecidableEq α]
    (x₀ z₀ : α)
    (eIn : Equiv β { x : α // x ≠ x₀ })
    (eOut : Equiv β { z : α // z ≠ z₀ }) :
    Equiv (Bijection β) { φ : Bijection α // φ.toFun x₀ = z₀ } where
  toFun := fun ψ => ⟨extendFixedPointBij x₀ z₀ eIn eOut ψ, extendFixedPointBij_at_x₀ x₀ z₀ eIn eOut ψ⟩
  invFun := restrictFixedPointBij x₀ z₀ eIn eOut
  left_inv ψ := by
    apply Bijection.ext
    intro u
    dsimp only [restrictFixedPointBij]
    calc eOut.invFun ⟨(extendFixedPointBij x₀ z₀ eIn eOut ψ).toFun (eIn.toFun u).val, _⟩
        = eOut.invFun (eOut.toFun (ψ.toFun u)) := by
          apply congrArg eOut.invFun
          apply Subtype.ext
          dsimp only [extendFixedPointBij]
          have hx : (eIn.toFun u).val ≠ x₀ := (eIn.toFun u).property
          simp only [hx, ↓reduceDIte]
          have hsub : (⟨(eIn.toFun u).val, hx⟩ : { x : α // x ≠ x₀ }) = eIn.toFun u := rfl
          rw [hsub, eIn.left_inv]
      _ = ψ.toFun u := eOut.left_inv (ψ.toFun u)
  right_inv φ := by
    apply Subtype.ext
    apply Bijection.ext
    intro x
    dsimp only [extendFixedPointBij, restrictFixedPointBij]
    by_cases hx : x = x₀
    · subst hx
      simp [φ.2]
    · simp only [hx, ↓reduceDIte, eIn.right_inv, eOut.right_inv]

end FixedPointQuotient

/-! ### 4. Exact 2-Point Swap Reprogramming & `N`-to-1 Uniformity (`SM-DT-UD`) -/

section SwapReprogramming

/-- Elementary transposition swapping `a ↔ b` and fixing every other element of `α`. -/
def swapBij {α : Type u} [DecidableEq α] (a b : α) : Bijection α where
  toFun := fun x => if x = a then b else if x = b then a else x
  invFun := fun x => if x = a then b else if x = b then a else x
  left_inv x := by
    by_cases hxa : x = a
    · subst hxa
      by_cases hxb : x = b
      · subst hxb; simp
      · have hbx : b ≠ x := Ne.symm hxb
        simp [hbx]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]
  right_inv x := by
    by_cases hxa : x = a
    · subst hxa
      by_cases hxb : x = b
      · subst hxb; simp
      · have hbx : b ≠ x := Ne.symm hxb
        simp [hbx]
    · by_cases hxb : x = b
      · subst hxb; simp [hxa]
      · simp [hxa, hxb]

theorem swapBij_self_comp {α : Type u} [DecidableEq α] (a b : α) :
    (swapBij a b).comp (swapBij a b) = Bijection.id α := by
  apply Bijection.ext
  intro x
  exact (swapBij a b).left_inv x

theorem swapBij_apply_left {α : Type u} [DecidableEq α] (a b : α) :
    (swapBij a b).toFun a = b := by
  simp [swapBij]

theorem swapBij_apply_right {α : Type u} [DecidableEq α] (a b : α) :
    (swapBij a b).toFun b = a := by
  by_cases hab : b = a
  · subst hab; simp [swapBij]
  · simp [swapBij, hab]

theorem swapBij_apply_other {α : Type u} [DecidableEq α] (a b x : α)
    (ha : x ≠ a) (hb : x ≠ b) :
    (swapBij a b).toFun x = x := by
  simp [swapBij, ha, hb]

/--
2-point swap reprogramming of permutation `π` to force `x₀ ↦ z₀`:
`reprogramBij π x₀ z₀ := swap(π(x₀), z₀) ∘ π`.
-/
def reprogramBij {α : Type u} [DecidableEq α]
    (π : Bijection α) (x₀ z₀ : α) : Bijection α :=
  (swapBij (π.toFun x₀) z₀).comp π

/-- Reprogramming forces `x₀ ↦ z₀`. -/
theorem reprogramBij_at_x₀ {α : Type u} [DecidableEq α]
    (π : Bijection α) (x₀ z₀ : α) :
    (reprogramBij π x₀ z₀).toFun x₀ = z₀ := by
  simp [reprogramBij, swapBij_apply_left]

/--
**Forward Agreement Outside `{x₀, π⁻¹(z₀)}`:**
Reprogramming changes `π` on at most 2 forward inputs (`x₀` and `u = π⁻¹(z₀)`).
-/
theorem reprogramBij_fwd_agree {α : Type u} [DecidableEq α]
    (π : Bijection α) (x₀ z₀ x : α)
    (hx₀ : x ≠ x₀) (hu : x ≠ π.invFun z₀) :
    (reprogramBij π x₀ z₀).toFun x = π.toFun x := by
  have h1 : π.toFun x ≠ π.toFun x₀ := fun h => hx₀ (π.injective h)
  have h2 : π.toFun x ≠ z₀ := by
    intro h
    apply hu
    calc x = π.invFun (π.toFun x) := (π.left_inv x).symm
      _ = π.invFun z₀ := by rw [h]
  exact swapBij_apply_other (π.toFun x₀) z₀ (π.toFun x) h1 h2

/--
**Inverse Agreement Outside `{z₀, π(x₀)}`:**
Reprogramming changes `π⁻¹` on at most 2 inverse inputs (`z₀` and `v = π(x₀)`).
-/
theorem reprogramBij_bwd_agree {α : Type u} [DecidableEq α]
    (π : Bijection α) (x₀ z₀ z : α)
    (hz₀ : z ≠ z₀) (hv : z ≠ π.toFun x₀) :
    (reprogramBij π x₀ z₀).invFun z = π.invFun z := by
  change π.invFun ((swapBij (π.toFun x₀) z₀).invFun z) = π.invFun z
  have hswap : (swapBij (π.toFun x₀) z₀).invFun z = z :=
    swapBij_apply_other (π.toFun x₀) z₀ z hv hz₀
  rw [hswap]

/--
**Exact `N`-to-1 Uniformity of 2-Point Swap Reprogramming:**
For EVERY fixed `x₀ z₀ : α` and EVERY target permutation `φ : Bijection α` satisfying
`φ(x₀) = z₀`, the preimage `{π : Bijection α // reprogramBij π x₀ z₀ = φ}` is in
EXACT bijection with `α` (mapping `v ↦ swap(v, z₀) ∘ φ`).
Hence every `φ` with `φ(x₀) = z₀` has the exact same number `|α| = N` of preimages
in `S_N`, proving that `reprogramBij π x₀ z₀` for uniform `π ←$ S_N` is EXACTLY
uniform over `{φ ∈ S_N : φ(x₀) = z₀}`!
-/
def reprogramBij_preimage_equiv {α : Type u} [DecidableEq α]
    (x₀ z₀ : α) (φ : Bijection α) (hφ : φ.toFun x₀ = z₀) :
    Equiv α { π : Bijection α // reprogramBij π x₀ z₀ = φ } where
  toFun := fun v =>
    let π := (swapBij v z₀).comp φ
    ⟨π, by
      have hv : π.toFun x₀ = v := by
        change (swapBij v z₀).toFun (φ.toFun x₀) = v
        rw [hφ, swapBij_apply_right]
      unfold reprogramBij
      rw [hv, ← Bijection.comp_assoc, swapBij_self_comp, Bijection.id_comp]⟩
  invFun := fun p => p.1.toFun x₀
  left_inv v := by
    change (swapBij v z₀).toFun (φ.toFun x₀) = v
    rw [hφ, swapBij_apply_right]
  right_inv p := by
    cases p with
    | mk π hπ =>
      apply Subtype.ext
      dsimp only
      rw [← hπ]
      unfold reprogramBij
      rw [← Bijection.comp_assoc, swapBij_self_comp, Bijection.id_comp]

end SwapReprogramming

end PermCombiner
