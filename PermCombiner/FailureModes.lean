import PermCombiner.Composition

/-!
# Boundary Conditions and Failure Modes for Sequential Permutation Combiners

Formally verifies the three sharp preconditions under which sequential permutation
composition `P_k ∘ ... ∘ P_1` holds or breaks (and where it differs from salted XOR):

1. **Trap A (Non-bijective collapse vs. XOR):** If any component in a sequential
   chain has a collision or collapses entropy, the entire chain inherits that
   collision/collapse regardless of how strong the honest permutations are. By
   contrast, the XOR combiner `h₁ ⊕ h₂` remains a bijection on function space even
   when `h₁` is identically constant.
2. **Trap B (Width mismatch / lane-parallel trap):** Composing a smaller honest
   permutation in parallel lanes (`p₁ × p₂`) inside a wider state fails full-width
   ideal-permutation indifferentiability once wider trapdoored layers are peeled off:
   lane 1 is completely invariant to lane 2 (a deterministic 2-query distinguisher
   and total rate/capacity separation in a lane-aligned sponge). Even 1-round Feistel
   leaves one output half independent of one input half.
3. **Trap C (Adaptive trapdoor symmetry):** Against an adaptive trapdoor allowed to
   depend on the honest primitive, both sequential composition (`P⁻¹ ∘ P = id`) and
   XOR (`(h ⊕ c) ⊕ h = c`) break completely.
-/

namespace PermCombiner

/-! ### Trap A: Non-Bijective Collapse vs. XOR Resilience -/

section NonBijectiveTrap

/--
If a single component `f : α → α` has a collision `f x = f y` with `x ≠ y`, then
sandwiching `f` between ANY bijections `L` and `R` (even ideal random permutations)
deterministically yields a collision `L (f (R x')) = L (f (R y'))` with `x' ≠ y'`.
-/
theorem non_bijective_collision_propagates {α : Type u}
    (L R : Bijection α) (f : α → α) {x y : α} (hne : x ≠ y) (hcol : f x = f y) :
    ∃ x' y' : α, x' ≠ y' ∧ L.toFun (f (R.toFun x')) = L.toFun (f (R.toFun y')) := by
  refine ⟨R.invFun x, R.invFun y, ?_, ?_⟩
  · intro heq
    apply hne
    calc x = R.toFun (R.invFun x) := (R.right_inv x).symm
      _ = R.toFun (R.invFun y) := by rw [heq]
      _ = y := R.right_inv y
  · rw [R.right_inv, R.right_inv, hcol]

/--
If a trapdoored component `f` collapses all inputs to a constant `c₀`, then for ANY
honest bijections `L` and `R`, the entire sequential composition `L ∘ f ∘ R` is
identically constant (`L c₀`).
-/
theorem constant_component_collapses_chain {α : Type u}
    (L R : Bijection α) (f : α → α) (c₀ : α) (hconst : ∀ x, f x = c₀) :
    ∀ x : α, L.toFun (f (R.toFun x)) = L.toFun c₀ := by
  intro x
  rw [hconst]

/--
By contrast, for any fixed (even constant or colliding) function `h₁ : α → BitVec w`,
the XOR combiner `h₂ ↦ (fun x => h₁ x ^^^ h₂ x)` is an involution (hence a bijection)
on the entire function space `α → BitVec w`.
-/
def xorCombinerBij {α : Type u} {w : Nat} (h₁ : α → BitVec w) :
    Bijection (α → BitVec w) where
  toFun := fun h₂ x => h₁ x ^^^ h₂ x
  invFun := fun h₂ x => h₁ x ^^^ h₂ x
  left_inv h₂ := by
    funext x
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
  right_inv h₂ := by
    funext x
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/--
Corollary: over any finite complete enumeration of hash functions `α → BitVec w`,
even if `h₁` is completely broken (constant `c₀`), the XOR combiner preserves the
exact uniform random-oracle distribution of `h₂`.
-/
theorem xor_combiner_survives_constant_trapdoor {α : Type u} {w : Nat}
    (allHashes : List (α → BitVec w))
    (hnodup : allHashes.Nodup)
    (hcomplete : ∀ h : α → BitVec w, h ∈ allHashes)
    (c₀ : BitVec w) (E : (α → BitVec w) → Bool) :
    (allHashes.filter (fun h₂ => E (fun x => c₀ ^^^ h₂ x))).length =
      (allHashes.filter E).length :=
  count_filter_comp_bijection allHashes hnodup hcomplete (xorCombinerBij (fun _ => c₀)) E

end NonBijectiveTrap

/-! ### Trap B: Width Mismatch and the Lane-Parallel Obstruction -/

section LaneParallelTrap

/-- Parallel composition of two narrower bijections on a product state `α × β`. -/
def laneParallel {α : Type u} {β : Type v}
    (p₁ : Bijection α) (p₂ : Bijection β) : Bijection (α × β) where
  toFun := fun s => (p₁.toFun s.1, p₂.toFun s.2)
  invFun := fun s => (p₁.invFun s.1, p₂.invFun s.2)
  left_inv s := by
    cases s
    simp [p₁.left_inv, p₂.left_inv]
  right_inv s := by
    cases s
    simp [p₁.right_inv, p₂.right_inv]

/--
Deterministic 2-query distinguisher against a peeled lane-parallel permutation:
changing lane 2 (`b₁` vs `b₂`) leaves lane 1 identically unchanged, regardless of
how strong `p₁` and `p₂` are individually.
-/
theorem lane_parallel_fst_independent {α : Type u} {β : Type v}
    (p₁ : Bijection α) (p₂ : Bijection β) (a : α) (b₁ b₂ : β) :
    ((laneParallel p₁ p₂).toFun (a, b₁)).1 = ((laneParallel p₁ p₂).toFun (a, b₂)).1 :=
  rfl

/--
When trapdoored wider layers `L` and `R` sandwich a narrower lane-parallel honest
permutation `p₁ × p₂`, an adversary who knows `L⁻¹` and `R⁻¹` recovers the exact
2-query distinguisher on the combined permutation `Q = L ∘ (p₁ × p₂) ∘ R`.
-/
theorem peeled_lane_parallel_distinguisher {α : Type u} {β : Type v}
    (L R : Bijection (α × β)) (p₁ : Bijection α) (p₂ : Bijection β)
    (a : α) (b₁ b₂ : β) :
    let Q := (Bijection.sandwich L R).toFun (laneParallel p₁ p₂)
    (L.invFun (Q.toFun (R.invFun (a, b₁)))).1 =
      (L.invFun (Q.toFun (R.invFun (a, b₂)))).1 := by
  simp [Bijection.sandwich, laneParallel, L.left_inv, R.right_inv]

/-- Multi-block sponge absorption on a `(Rate × Cap)` state with XOR absorption into rate. -/
def spongeAbsorb {r c : Nat} (P : Bijection (BitVec r × BitVec c))
    (state : BitVec r × BitVec c) : List (BitVec r) → BitVec r × BitVec c
  | [] => state
  | m :: ms =>
    let next := P.toFun (state.1 ^^^ m, state.2)
    spongeAbsorb P next ms

/--
**Sponge Capacity Separation under Lane-Parallel Permutation:**
In a lane-aligned sponge using `laneParallel p₁ p₂`, the rate output after absorbing
any message list `ms` is completely independent of the initial capacity `c₁` vs `c₂`.
Capacity provides zero security against a peeled lane-parallel permutation.
-/
theorem lane_parallel_sponge_rate_independent {r c : Nat}
    (p₁ : Bijection (BitVec r)) (p₂ : Bijection (BitVec c))
    (rate₀ : BitVec r) (cap₁ cap₂ : BitVec c) (ms : List (BitVec r)) :
    (spongeAbsorb (laneParallel p₁ p₂) (rate₀, cap₁) ms).1 =
      (spongeAbsorb (laneParallel p₁ p₂) (rate₀, cap₂) ms).1 := by
  induction ms generalizing rate₀ cap₁ cap₂ with
  | nil => rfl
  | cons m ms ih =>
    simp only [spongeAbsorb, laneParallel]
    exact ih (p₁.toFun (rate₀ ^^^ m)) (p₂.toFun cap₁) (p₂.toFun cap₂)

/-- Single balanced Feistel round `(L, R) ↦ (R, L ^^^ F R)` on `BitVec w × BitVec w`. -/
def feistelRound {w : Nat} (F : BitVec w → BitVec w) :
    Bijection (BitVec w × BitVec w) where
  toFun := fun s => (s.2, s.1 ^^^ F s.2)
  invFun := fun s => (s.2 ^^^ F s.1, s.1)
  left_inv s := by
    cases s with
    | mk l r =>
      simp only [Prod.mk.injEq, and_true]
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  right_inv s := by
    cases s with
    | mk l r =>
      simp only [Prod.mk.injEq, true_and]
      rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Even a 1-round Feistel leaves its left output half independent of its left input half. -/
theorem feistel1_fst_independent {w : Nat} (F : BitVec w → BitVec w)
    (l₁ l₂ r : BitVec w) :
    ((feistelRound F).toFun (l₁, r)).1 = ((feistelRound F).toFun (l₂, r)).1 :=
  rfl

/-- Multi-round Feistel network composed from an arbitrary list of round functions. -/
def feistelChain {w : Nat} (rounds : List (BitVec w → BitVec w)) :
    Bijection (BitVec w × BitVec w) :=
  Bijection.composeList (rounds.map feistelRound)

end LaneParallelTrap

/-! ### Trap C: Adaptive Trapdoor Symmetry -/

section AdaptiveTrapdoor

/--
Against an adaptive trapdoor that can inspect `P_honest` and set `P_bad = P_honest⁻¹`,
sequential composition collapses to the identity permutation.
-/
theorem adaptive_trapdoor_breaks_sequential {α : Type u} (P_honest : Bijection α) :
    P_honest.symm.comp P_honest = Bijection.id α :=
  P_honest.symm_comp_self

/--
Symmetrically, against an adaptive trapdoor `h_bad(x) = h_honest(x) ^^^ c`,
the XOR combiner collapses to the constant `c`.
-/
theorem adaptive_trapdoor_breaks_xor {α : Type u} {w : Nat}
    (h_honest : α → BitVec w) (c : BitVec w) :
    ∀ x : α, (h_honest x ^^^ c) ^^^ h_honest x = c := by
  intro x
  rw [BitVec.xor_comm (h_honest x) c, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

end AdaptiveTrapdoor

end PermCombiner
