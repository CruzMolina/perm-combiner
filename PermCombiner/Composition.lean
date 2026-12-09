/-!
# 1-of-k Ideal Permutation Preservation for Sequential Permutation Combiners

Formally verifies the positive half of Vitalik Buterin's Dec 8, 2026 observation:
composing `k` bijections `P_k ∘ ... ∘ P_1` sequentially preserves ideal-permutation
security as long as at least one `P_i` is a uniformly random permutation chosen
independently of the other `k - 1` bijections (even if those `k - 1` are
adversarially trapdoored), and every adaptive two-sided oracle adversary transfers
with zero query overhead and zero advantage loss.
-/

namespace PermCombiner

/-- An explicit bijection (invertible permutation) on a type `α`. -/
structure Bijection (α : Type u) where
  toFun : α → α
  invFun : α → α
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

namespace Bijection

@[ext]
theorem ext {α : Type u} {f g : Bijection α} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f with
  | mk ft fi fl fr =>
    cases g with
    | mk gt gi gl gr =>
      have hfun : ft = gt := funext h
      subst hfun
      have hinv : fi = gi := funext fun y => by
        calc fi y = fi (ft (gi y)) := by rw [gr y]
          _ = gi y := fl (gi y)
      subst hinv
      rfl

/-- Identity bijection. -/
def id (α : Type u) : Bijection α where
  toFun := fun x => x
  invFun := fun x => x
  left_inv _ := rfl
  right_inv _ := rfl

/-- Inverse bijection. -/
def symm {α : Type u} (f : Bijection α) : Bijection α where
  toFun := f.invFun
  invFun := f.toFun
  left_inv := f.right_inv
  right_inv := f.left_inv

/-- Composition `(f.comp g).toFun x = f.toFun (g.toFun x)`. -/
def comp {α : Type u} (f g : Bijection α) : Bijection α where
  toFun := fun x => f.toFun (g.toFun x)
  invFun := fun y => g.invFun (f.invFun y)
  left_inv x := by simp [f.left_inv, g.left_inv]
  right_inv y := by simp [f.right_inv, g.right_inv]

@[simp] theorem id_apply {α : Type u} (x : α) : (Bijection.id α).toFun x = x := rfl
@[simp] theorem symm_apply {α : Type u} (f : Bijection α) (x : α) : f.symm.toFun x = f.invFun x := rfl
@[simp] theorem symm_inv {α : Type u} (f : Bijection α) (x : α) : f.symm.invFun x = f.toFun x := rfl
@[simp] theorem comp_apply {α : Type u} (f g : Bijection α) (x : α) :
    (f.comp g).toFun x = f.toFun (g.toFun x) := rfl
@[simp] theorem comp_inv {α : Type u} (f g : Bijection α) (y : α) :
    (f.comp g).invFun y = g.invFun (f.invFun y) := rfl

theorem comp_assoc {α : Type u} (f g h : Bijection α) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext x; rfl

theorem id_comp {α : Type u} (f : Bijection α) : (Bijection.id α).comp f = f := by
  ext x; rfl

theorem comp_id {α : Type u} (f : Bijection α) : f.comp (Bijection.id α) = f := by
  ext x; rfl

theorem symm_comp_self {α : Type u} (f : Bijection α) : f.symm.comp f = Bijection.id α := by
  ext x; exact f.left_inv x

theorem self_comp_symm {α : Type u} (f : Bijection α) : f.comp f.symm = Bijection.id α := by
  ext x; exact f.right_inv x

theorem injective {α : Type u} (f : Bijection α) {x y : α} (h : f.toFun x = f.toFun y) : x = y := by
  calc x = f.invFun (f.toFun x) := (f.left_inv x).symm
    _ = f.invFun (f.toFun y) := by rw [h]
    _ = y := f.left_inv y

/-- Sequential composition of an arbitrary list of bijections (left-to-right outer-to-inner). -/
def composeList {α : Type u} : List (Bijection α) → Bijection α
  | [] => Bijection.id α
  | p :: ps => p.comp (composeList ps)

theorem composeList_append {α : Type u} (xs ys : List (Bijection α)) :
    composeList (xs ++ ys) = (composeList xs).comp (composeList ys) := by
  induction xs with
  | nil => exact (id_comp _).symm
  | cons p ps ih =>
    simp [composeList, ih, comp_assoc]

/-- Left-and-right sandwiching `P ↦ L ∘ P ∘ R` is a bijection on the group `Bijection α`. -/
def sandwich {α : Type u} (L R : Bijection α) : Bijection (Bijection α) where
  toFun := fun P => (L.comp P).comp R
  invFun := fun Q => (L.symm.comp Q).comp R.symm
  left_inv P := by
    ext x
    simp [L.left_inv, R.right_inv]
  right_inv Q := by
    ext y
    simp [L.right_inv, R.left_inv]

/--
If `P` appears anywhere in a sequential chain `before ++ [P] ++ after` of bijections,
the whole chain equals `sandwich (composeList before) (composeList after) P`.
-/
theorem composeList_isolate {α : Type u}
    (before : List (Bijection α)) (P : Bijection α) (after : List (Bijection α)) :
    composeList (before ++ [P] ++ after) =
      (sandwich (composeList before) (composeList after)).toFun P := by
  rw [List.append_assoc, composeList_append]
  simp [composeList, sandwich, comp_assoc]

end Bijection

/-! ### Exact Finite Uniform-Distribution Invariance -/

section FiniteCounting

/--
Every bijection on a type `α` permutes any complete, duplicate-free enumeration `all` of `α`.
-/
theorem perm_map_of_bijection {α : Type u} (all : List α)
    (hnodup : all.Nodup) (hcomplete : ∀ x : α, x ∈ all) (Φ : Bijection α) :
    (all.map Φ.toFun).Perm all := by
  have hmap_nodup : (all.map Φ.toFun).Nodup :=
    hnodup.map Φ.toFun (fun _ _ hne h => hne (Φ.injective h))
  refine (List.perm_ext_iff_of_nodup hmap_nodup hnodup).2 ?_
  intro y
  constructor
  · intro _; exact hcomplete y
  · intro _
    exact List.mem_map.2 ⟨Φ.invFun y, hcomplete (Φ.invFun y), Φ.right_inv y⟩

/--
For any complete nodup enumeration `all` of `α`, any bijection `Φ : Bijection α`, and any
Boolean event `E : α → Bool`, the number of inputs triggering `E (Φ x)` equals the number
triggering `E x`. Thus applying `Φ` preserves the uniform distribution exactly.
-/
theorem count_filter_comp_bijection {α : Type u} (all : List α)
    (hnodup : all.Nodup) (hcomplete : ∀ x : α, x ∈ all)
    (Φ : Bijection α) (E : α → Bool) :
    (all.filter (fun x => E (Φ.toFun x))).length = (all.filter E).length := by
  have hperm := perm_map_of_bijection all hnodup hcomplete Φ
  have hfilt : ((all.map Φ.toFun).filter E).length = (all.filter E).length :=
    (hperm.filter E).length_eq
  rw [← hfilt, List.filter_map]
  simp only [List.length_map]
  rfl

/--
**1-of-k Uniform Permutation Preservation Theorem:**
Over any finite universe of permutations `allPerms` (complete and duplicate-free),
for any `k - 1` fixed bijections `before` and `after` chosen independently of `P`,
and any distinguishing event `E`, the exact count of honest permutations `P` for which
`composeList (before ++ [P] ++ after)` satisfies `E` equals the exact count of single
ideal permutations `Q` satisfying `E`.
-/
theorem uniform_chain_preserves_event_count {α : Type u}
    (allPerms : List (Bijection α))
    (hnodup : allPerms.Nodup)
    (hcomplete : ∀ P : Bijection α, P ∈ allPerms)
    (before after : List (Bijection α))
    (E : Bijection α → Bool) :
    (allPerms.filter (fun P => E (Bijection.composeList (before ++ [P] ++ after)))).length =
      (allPerms.filter E).length := by
  have hfn : (fun P => E (Bijection.composeList (before ++ [P] ++ after))) =
      (fun P => E ((Bijection.sandwich (Bijection.composeList before)
        (Bijection.composeList after)).toFun P)) := by
    funext P
    rw [Bijection.composeList_isolate]
  rw [hfn]
  exact count_filter_comp_bijection allPerms hnodup hcomplete
    (Bijection.sandwich (Bijection.composeList before) (Bijection.composeList after)) E

end FiniteCounting

/-! ### Exact 1-to-1 Adaptive Two-Sided Oracle Reduction -/

section OracleReduction

/-- A two-sided permutation oracle supporting forward (`fwd`) and inverse (`bwd`) queries. -/
structure OraclePair (α : Type u) where
  fwd : α → α
  bwd : α → α

/-- Convert a bijection into its two-sided oracle. -/
def Bijection.toOracle {α : Type u} (P : Bijection α) : OraclePair α where
  fwd := P.toFun
  bwd := P.invFun

/-- Adaptive decision-tree adversary making arbitrary forward and inverse oracle queries. -/
inductive OracleTree (α : Type u) (β : Type v) where
  | output (val : β) : OracleTree α β
  | queryFwd (x : α) (cont : α → OracleTree α β) : OracleTree α β
  | queryBwd (y : α) (cont : α → OracleTree α β) : OracleTree α β

/-- Evaluate an adaptive adversary against a two-sided oracle `O`. -/
def evalTree {α : Type u} {β : Type v} (O : OraclePair α) : OracleTree α β → β
  | .output v => v
  | .queryFwd x k => evalTree O (k (O.fwd x))
  | .queryBwd y k => evalTree O (k (O.bwd y))

/-- Exact number of oracle queries made along the execution path on oracle `O`. -/
def queryCount {α : Type u} {β : Type v} (O : OraclePair α) : OracleTree α β → Nat
  | .output _ => 0
  | .queryFwd x k => 1 + queryCount O (k (O.fwd x))
  | .queryBwd y k => 1 + queryCount O (k (O.bwd y))

/--
Translate an adversary targeting the combined permutation `L ∘ P ∘ R` into an adversary
targeting the single honest permutation `P` alone, using the public/trapdoored `L` and `R`.
-/
def reduceTree {α : Type u} {β : Type v} (L R : Bijection α) :
    OracleTree α β → OracleTree α β
  | .output v => .output v
  | .queryFwd x k => .queryFwd (R.toFun x) (fun z => reduceTree L R (k (L.toFun z)))
  | .queryBwd y k => .queryBwd (L.invFun y) (fun z => reduceTree L R (k (R.invFun z)))

/--
**Exact Zero-Loss Adaptive Indifferentiability Transfer:**
For EVERY adaptive two-sided adversary `T`, evaluating `T` against the combined chain
`before ++ [P] ++ after` produces the exact same output as evaluating the reduced
adversary `reduceTree L R T` against the single honest permutation `P`.
-/
theorem evalTree_reduce_exact {α : Type u} {β : Type v}
    (L R P : Bijection α) (T : OracleTree α β) :
    evalTree ((Bijection.sandwich L R).toFun P).toOracle T =
      evalTree P.toOracle (reduceTree L R T) := by
  induction T with
  | output v => rfl
  | queryFwd x k ih =>
    simpa [evalTree, reduceTree, Bijection.toOracle, Bijection.sandwich] using
      ih (L.toFun (P.toFun (R.toFun x)))
  | queryBwd y k ih =>
    simpa [evalTree, reduceTree, Bijection.toOracle, Bijection.sandwich] using
      ih (R.invFun (P.invFun (L.invFun y)))

/-- The reduced adversary makes the exact same number of queries (1-to-1, zero overhead). -/
theorem queryCount_reduce_exact {α : Type u} {β : Type v}
    (L R P : Bijection α) (T : OracleTree α β) :
    queryCount ((Bijection.sandwich L R).toFun P).toOracle T =
      queryCount P.toOracle (reduceTree L R T) := by
  induction T with
  | output _ => rfl
  | queryFwd x k ih =>
    simpa [queryCount, reduceTree, Bijection.toOracle, Bijection.sandwich] using
      ih (L.toFun (P.toFun (R.toFun x)))
  | queryBwd y k ih =>
    simpa [queryCount, reduceTree, Bijection.toOracle, Bijection.sandwich] using
      ih (R.invFun (P.invFun (L.invFun y)))

end OracleReduction

end PermCombiner
