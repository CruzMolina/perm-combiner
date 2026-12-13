import PermCombiner.Composition
import PermCombiner.UnwrappedBijections

/-!
# Coherent Quantum Oracle Reductions and Tweakable 1-of-k Families (XMSS-T)

Extends `PermCombiner.Composition` to the post-quantum setting:

1. **Minimal (in-place) quantum permutation oracles (`q → q`, zero loss):**
   Over an arbitrary quantum state vector `ψ : α × γ → M` (query register `α`,
   arbitrary workspace `γ`, arbitrary amplitude type `M` such as `ℂ`), any
   bijection `P : Bijection α` acts as an exact unitary `U_P : |x, w⟩ ↦ |P(x), w⟩`.
   For any `q`-query adaptive quantum circuit interleaving arbitrary workspace
   unitaries with coherent forward (`U_Q`) and inverse (`U_{Q⁻¹}`) superposition
   queries to `Q = before ++ [P] ++ after`, absorbing the fixed non-adaptive
   bijections `L = composeList before` and `R = composeList after` into adjacent
   local unitaries yields an exact state-vector-identical `q`-query circuit
   against `(U_P, U_{P⁻¹})` with zero query overhead and zero advantage loss.
2. **Standard XOR quantum oracles (`q → 2q`, garbage-free uncomputation):**
   For standard XOR oracles `O_P : |x, y⟩ ↦ |x, y ⊕ P(x)⟩` over `BitVec w`,
   when `L` is nonlinear over `GF(2)`, a clean-ancilla compute-uncompute circuit
   simulates `O_{L ∘ P ∘ R}` (and `O_{(L ∘ P ∘ R)⁻¹}`) coherently with zero
   ancilla entanglement using exactly 2 queries to `O_P` (respectively `O_{P⁻¹}`).
3. **Tweakable 1-of-k families (`Q_T` for XMSS-T / leanXMSS):**
   For any tweak space `τ` (such as `(PK.seed, ADRS)`), pointwise sequential
   composition `Q_t = T_k(t) ∘ ... ∘ T_1(t)` preserves exact per-tweak uniform
   ideal-permutation distribution and admits an exact 1-to-1 coherent quantum
   tweak-oracle reduction (`U_{Q_T} : |t, x, w⟩ ↦ |t, Q_t(x), w⟩`). Instantiated
   concretely for `Threefish-512_T ∘ SHA-512-perm_T` on 512-bit states.
-/

namespace PermCombiner

/-! ### 1. Coherent Minimal (In-Place) Quantum Permutation Oracle Reduction (`q → q`) -/

section QuantumInPlaceOracle

/-- Quantum state vector over query register `α`, workspace `γ`, and amplitude type `M`. -/
abbrev QState (α : Type u) (γ : Type v) (M : Type w) := α × γ → M

/--
Exact basis-permutation unitary `U_P : |x, w⟩ ↦ |P(x), w⟩` on `QState α γ M`.
Because `U_P (∑ ψ(x, w) |x, w⟩) = ∑ ψ(x, w) |P(x), w⟩ = ∑ ψ(P⁻¹(y), w) |y, w⟩`,
its action on amplitude functions is precomposition by `P.invFun`.
-/
def permUnitary {α : Type u} {γ : Type v} {M : Type w} (P : Bijection α) :
    QState α γ M → QState α γ M :=
  fun ψ p => ψ (P.invFun p.1, p.2)

@[simp] theorem permUnitary_id {α : Type u} {γ : Type v} {M : Type w}
    (ψ : QState α γ M) : permUnitary (Bijection.id α) ψ = ψ :=
  rfl

theorem permUnitary_comp {α : Type u} {γ : Type v} {M : Type w}
    (f g : Bijection α) (ψ : QState α γ M) :
    permUnitary (f.comp g) ψ = permUnitary f (permUnitary g ψ) :=
  rfl

theorem permUnitary_symm_left {α : Type u} {γ : Type v} {M : Type w}
    (f : Bijection α) (ψ : QState α γ M) :
    permUnitary f.symm (permUnitary f ψ) = ψ := by
  funext ⟨x, w⟩
  simp [permUnitary, f.left_inv]

theorem permUnitary_symm_right {α : Type u} {γ : Type v} {M : Type w}
    (f : Bijection α) (ψ : QState α γ M) :
    permUnitary f (permUnitary f.symm ψ) = ψ := by
  funext ⟨x, w⟩
  simp [permUnitary, f.right_inv]

theorem permUnitary_sandwich_fwd {α : Type u} {γ : Type v} {M : Type w}
    (L R P : Bijection α) (ψ : QState α γ M) :
    permUnitary ((Bijection.sandwich L R).toFun P) ψ =
      permUnitary L (permUnitary P (permUnitary R ψ)) :=
  rfl

theorem permUnitary_sandwich_bwd {α : Type u} {γ : Type v} {M : Type w}
    (L R P : Bijection α) (ψ : QState α γ M) :
    permUnitary ((Bijection.sandwich L R).toFun P).symm ψ =
      permUnitary R.symm (permUnitary P.symm (permUnitary L.symm ψ)) :=
  rfl

/-- Direction of a coherent two-sided quantum permutation oracle query. -/
inductive OracleDir where
  | fwd
  | bwd
  deriving DecidableEq

/-- Apply either `U_P` (`fwd`) or `U_{P⁻¹}` (`bwd`) to a quantum state. -/
def applyOracleDir {α : Type u} {γ : Type v} {M : Type w}
    (P : Bijection α) (dir : OracleDir) (ψ : QState α γ M) : QState α γ M :=
  match dir with
  | .fwd => permUnitary P ψ
  | .bwd => permUnitary P.symm ψ

/-- One oracle step of a quantum query algorithm: arbitrary local operator followed by an oracle call. -/
structure QuantumStep (α : Type u) (γ : Type v) (M : Type w) where
  preOp : QState α γ M → QState α γ M
  dir : OracleDir

/-- A `q`-query adaptive quantum algorithm with two-sided coherent permutation oracle access. -/
structure QuantumCircuit (α : Type u) (γ : Type v) (M : Type w) where
  steps : List (QuantumStep α γ M)
  finalOp : QState α γ M → QState α γ M

/-- Evaluate a list of quantum oracle steps against `(U_P, U_{P⁻¹})`. -/
def evalQuantumSteps {α : Type u} {γ : Type v} {M : Type w}
    (P : Bijection α) : List (QuantumStep α γ M) → QState α γ M → QState α γ M
  | [], ψ => ψ
  | step :: rest, ψ =>
    evalQuantumSteps P rest (applyOracleDir P step.dir (step.preOp ψ))

/-- Evaluate a full quantum circuit on initial state `ψ₀`. -/
def evalQuantum {α : Type u} {γ : Type v} {M : Type w}
    (P : Bijection α) (C : QuantumCircuit α γ M) (ψ₀ : QState α γ M) : QState α γ M :=
  C.finalOp (evalQuantumSteps P C.steps ψ₀)

private def reduceQuantumStepsAux {α : Type u} {γ : Type v} {M : Type w}
    (L R : Bijection α) (post : QState α γ M → QState α γ M) :
    List (QuantumStep α γ M) →
      List (QuantumStep α γ M) × (QState α γ M → QState α γ M)
  | [] => ([], post)
  | step :: rest =>
    match step.dir with
    | .fwd =>
      let step' : QuantumStep α γ M :=
        { preOp := fun ψ => permUnitary R (step.preOp (post ψ)), dir := .fwd }
      let (rest', finalPost) := reduceQuantumStepsAux L R (permUnitary L) rest
      (step' :: rest', finalPost)
    | .bwd =>
      let step' : QuantumStep α γ M :=
        { preOp := fun ψ => permUnitary L.symm (step.preOp (post ψ)), dir := .bwd }
      let (rest', finalPost) := reduceQuantumStepsAux L R (permUnitary R.symm) rest
      (step' :: rest', finalPost)

/--
Translate any `q`-query quantum circuit targeting `(U_{L ∘ P ∘ R}, U_{(L ∘ P ∘ R)⁻¹})`
into a `q`-query quantum circuit targeting `(U_P, U_{P⁻¹})` by absorbing `U_L`, `U_R`,
and their adjoints into the circuit's local (zero-query) operators.
-/
def reduceQuantum {α : Type u} {γ : Type v} {M : Type w}
    (L R : Bijection α) (C : QuantumCircuit α γ M) : QuantumCircuit α γ M :=
  let (steps', finalPost) := reduceQuantumStepsAux L R id C.steps
  { steps := steps', finalOp := fun ψ => C.finalOp (finalPost ψ) }

private theorem evalQuantumSteps_reduceAux {α : Type u} {γ : Type v} {M : Type w}
    (L R P : Bijection α)
    (steps : List (QuantumStep α γ M))
    (post : QState α γ M → QState α γ M)
    (ψ : QState α γ M) :
    let res := reduceQuantumStepsAux L R post steps
    res.2 (evalQuantumSteps P res.1 ψ) =
      evalQuantumSteps ((Bijection.sandwich L R).toFun P) steps (post ψ) := by
  induction steps generalizing post ψ with
  | nil => rfl
  | cons step rest ih =>
    cases hdir : step.dir with
    | fwd =>
      simpa [reduceQuantumStepsAux, evalQuantumSteps, applyOracleDir, hdir,
        permUnitary_sandwich_fwd] using
        ih (permUnitary L) (permUnitary P (permUnitary R (step.preOp (post ψ))))
    | bwd =>
      simpa [reduceQuantumStepsAux, evalQuantumSteps, applyOracleDir, hdir,
        permUnitary_sandwich_bwd] using
        ih (permUnitary R.symm) (permUnitary P.symm (permUnitary L.symm (step.preOp (post ψ))))

private theorem reduceQuantumStepsAux_length {α : Type u} {γ : Type v} {M : Type w}
    (L R : Bijection α)
    (steps : List (QuantumStep α γ M))
    (post : QState α γ M → QState α γ M) :
    (reduceQuantumStepsAux L R post steps).1.length = steps.length := by
  induction steps generalizing post with
  | nil => rfl
  | cons step rest ih =>
    cases hdir : step.dir with
    | fwd =>
      simp [reduceQuantumStepsAux, hdir, ih]
    | bwd =>
      simp [reduceQuantumStepsAux, hdir, ih]

/--
**Exact Zero-Loss Coherent Quantum Reduction (Minimal Permutation Oracle):**
For EVERY `q`-query quantum algorithm `C` and initial state `ψ₀`, evaluating `C` against
the sandwiched permutation `(L ∘ P ∘ R, (L ∘ P ∘ R)⁻¹)` produces the EXACT same final
quantum state vector as evaluating `reduceQuantum L R C` against `(P, P⁻¹)`.
-/
theorem evalQuantum_reduce_exact {α : Type u} {γ : Type v} {M : Type w}
    (L R P : Bijection α) (C : QuantumCircuit α γ M) (ψ₀ : QState α γ M) :
    evalQuantum ((Bijection.sandwich L R).toFun P) C ψ₀ =
      evalQuantum P (reduceQuantum L R C) ψ₀ := by
  unfold evalQuantum reduceQuantum
  have h := evalQuantumSteps_reduceAux L R P C.steps id ψ₀
  exact congrArg C.finalOp h.symm

/-- The reduced quantum circuit makes the exact same number of coherent oracle queries (`q → q`). -/
theorem quantumQueryCount_reduce_exact {α : Type u} {γ : Type v} {M : Type w}
    (L R : Bijection α) (C : QuantumCircuit α γ M) :
    (reduceQuantum L R C).steps.length = C.steps.length := by
  unfold reduceQuantum
  exact reduceQuantumStepsAux_length L R C.steps id

/-- Full 1-of-`k` sequential chain isolation in the coherent quantum permutation oracle model. -/
theorem evalQuantum_chain_isolate {α : Type u} {γ : Type v} {M : Type w}
    (before : List (Bijection α)) (P : Bijection α) (after : List (Bijection α))
    (C : QuantumCircuit α γ M) (ψ₀ : QState α γ M) :
    evalQuantum (Bijection.composeList (before ++ [P] ++ after)) C ψ₀ =
      evalQuantum P
        (reduceQuantum (Bijection.composeList before) (Bijection.composeList after) C) ψ₀ := by
  rw [Bijection.composeList_isolate]
  exact evalQuantum_reduce_exact _ _ P C ψ₀

end QuantumInPlaceOracle

/-! ### 2. Standard XOR Quantum Oracle Garbage-Free Uncomputation (`q → 2q`) -/

section QuantumXorOracle

/-- Quantum state over `(query, target, ancilla, work)` registers on `w`-bit strings. -/
abbrev XorQState (w : Nat) (γ : Type v) (M : Type u) :=
  BitVec w → BitVec w → BitVec w → γ → M

/-- Standard forward XOR oracle `O_P : |x, y, z, w⟩ ↦ |x, y ⊕ P(x), z, w⟩`. -/
def xorOracleFwd {w : Nat} {γ : Type v} {M : Type u} (P : Bijection (BitVec w)) :
    XorQState w γ M → XorQState w γ M :=
  fun ψ x y z g => ψ x (y ^^^ P.toFun x) z g

/-- Standard inverse XOR oracle `O_{P⁻¹} : |x, y, z, w⟩ ↦ |x, y ⊕ P⁻¹(x), z, w⟩`. -/
def xorOracleBwd {w : Nat} {γ : Type v} {M : Type u} (P : Bijection (BitVec w)) :
    XorQState w γ M → XorQState w γ M :=
  fun ψ x y z g => ψ x (y ^^^ P.invFun x) z g

/-- Forward XOR oracle targeting the ancilla register `|x, y, z, w⟩ ↦ |x, y, z ⊕ P(x), w⟩`. -/
def xorOracleFwdAnc {w : Nat} {γ : Type v} {M : Type u} (P : Bijection (BitVec w)) :
    XorQState w γ M → XorQState w γ M :=
  fun ψ x y z g => ψ x y (z ^^^ P.toFun x) g

/-- Inverse XOR oracle targeting the ancilla register `|x, y, z, w⟩ ↦ |x, y, z ⊕ P⁻¹(x), w⟩`. -/
def xorOracleBwdAnc {w : Nat} {γ : Type v} {M : Type u} (P : Bijection (BitVec w)) :
    XorQState w γ M → XorQState w γ M :=
  fun ψ x y z g => ψ x y (z ^^^ P.invFun x) g

/-- Local reversible unitary `|x, y, z, w⟩ ↦ |F(x), y, z, w⟩` on the query register. -/
def applyReg1 {w : Nat} {γ : Type v} {M : Type u} (F : Bijection (BitVec w)) :
    XorQState w γ M → XorQState w γ M :=
  fun ψ x y z g => ψ (F.invFun x) y z g

/-- Local reversible unitary `|x, y, z, w⟩ ↦ |x, y, F(z), w⟩` on the ancilla register. -/
def applyReg3 {w : Nat} {γ : Type v} {M : Type u} (F : Bijection (BitVec w)) :
    XorQState w γ M → XorQState w γ M :=
  fun ψ x y z g => ψ x y (F.invFun z) g

/-- Local CNOT from ancilla register 3 into target register 2: `|x, y, z, w⟩ ↦ |x, y ⊕ z, z, w⟩`. -/
def cnot32 {w : Nat} {γ : Type v} {M : Type u} :
    XorQState w γ M → XorQState w γ M :=
  fun ψ x y z g => ψ x (y ^^^ z) z g

/--
Garbage-free 2-query compute-uncompute simulation of `O_{L ∘ P ∘ R}` from `O_P`
using local unitaries `U_R`, `U_L`, `CNOT`, `U_{L⁻¹}`, `U_{R⁻¹}` and two calls to `O_P`.
-/
def simXorOracleFwd {w : Nat} {γ : Type v} {M : Type u}
    (L R P : Bijection (BitVec w)) (ψ : XorQState w γ M) : XorQState w γ M :=
  applyReg1 R.symm
    (xorOracleFwdAnc P
      (applyReg3 L.symm
        (cnot32
          (applyReg3 L
            (xorOracleFwdAnc P
              (applyReg1 R ψ))))))

/--
Garbage-free 2-query compute-uncompute simulation of `O_{(L ∘ P ∘ R)⁻¹}` from `O_{P⁻¹}`
using local unitaries `U_{L⁻¹}`, `U_{R⁻¹}`, `CNOT`, `U_R`, `U_L` and two calls to `O_{P⁻¹}`.
-/
def simXorOracleBwd {w : Nat} {γ : Type v} {M : Type u}
    (L R P : Bijection (BitVec w)) (ψ : XorQState w γ M) : XorQState w γ M :=
  applyReg1 L
    (xorOracleBwdAnc P
      (applyReg3 R
        (cnot32
          (applyReg3 R.symm
            (xorOracleBwdAnc P
              (applyReg1 L.symm ψ))))))

/--
**Exact Clean-Ancilla Forward XOR Oracle Simulation (`1 → 2` queries):**
On the clean-ancilla subspace (`z = 0`), `simXorOracleFwd L R P` matches
`xorOracleFwd (L ∘ P ∘ R)` identically with zero leftover ancilla entanglement.
-/
theorem simXorOracleFwd_exact_clean_ancilla {w : Nat} {γ : Type v} {M : Type u}
    (L R P : Bijection (BitVec w)) (ψ : XorQState w γ M)
    (x y : BitVec w) (g : γ) :
    simXorOracleFwd L R P ψ x y (0 : BitVec w) g =
      xorOracleFwd ((Bijection.sandwich L R).toFun P) ψ x y (0 : BitVec w) g := by
  simp [simXorOracleFwd, xorOracleFwd, xorOracleFwdAnc, applyReg1, applyReg3, cnot32,
    Bijection.sandwich, Bijection.symm, R.left_inv, L.left_inv, BitVec.zero_xor, BitVec.xor_self]

/--
**Full State-Vector Clean-Ancilla Forward XOR Oracle Equality:**
The 7-gate compute-uncompute circuit preserves the ancilla register `z` identically on
all basis states, so for ANY quantum state `ψ` supported on the clean-ancilla subspace
(`∀ x y z g, z ≠ 0 → ψ x y z g = 0`), `simXorOracleFwd L R P ψ` equals
`xorOracleFwd (L ∘ P ∘ R) ψ` on the entire state space (including all `z ≠ 0` amplitudes).
-/
theorem simXorOracleFwd_eq_on_clean_ancilla {w : Nat} {γ : Type v} {M : Type u} [OfNat M 0]
    (L R P : Bijection (BitVec w)) (ψ : XorQState w γ M)
    (hclean : ∀ x y z g, z ≠ (0 : BitVec w) → ψ x y z g = 0) :
    simXorOracleFwd L R P ψ = xorOracleFwd ((Bijection.sandwich L R).toFun P) ψ := by
  funext x y z g
  by_cases hz : z = 0
  · subst hz
    exact simXorOracleFwd_exact_clean_ancilla L R P ψ x y g
  · have h1 : simXorOracleFwd L R P ψ x y z g =
        ψ x (y ^^^ L.toFun (z ^^^ P.toFun (R.toFun x))) z g := by
      simp [simXorOracleFwd, xorOracleFwdAnc, applyReg1, applyReg3, cnot32,
        Bijection.symm, R.left_inv, L.left_inv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [h1, hclean _ _ z g hz]
    exact (hclean _ _ z g hz).symm

/--
**Exact Clean-Ancilla Inverse XOR Oracle Simulation (`1 → 2` queries):**
On the clean-ancilla subspace (`z = 0`), `simXorOracleBwd L R P` matches
`xorOracleBwd (L ∘ P ∘ R)` identically with zero leftover ancilla entanglement.
-/
theorem simXorOracleBwd_exact_clean_ancilla {w : Nat} {γ : Type v} {M : Type u}
    (L R P : Bijection (BitVec w)) (ψ : XorQState w γ M)
    (x y : BitVec w) (g : γ) :
    simXorOracleBwd L R P ψ x y (0 : BitVec w) g =
      xorOracleBwd ((Bijection.sandwich L R).toFun P) ψ x y (0 : BitVec w) g := by
  simp [simXorOracleBwd, xorOracleBwd, xorOracleBwdAnc, applyReg1, applyReg3, cnot32,
    Bijection.sandwich, Bijection.symm, L.right_inv, R.right_inv, BitVec.zero_xor, BitVec.xor_self]

/--
**Full State-Vector Clean-Ancilla Inverse XOR Oracle Equality:**
For ANY quantum state `ψ` supported on the clean-ancilla subspace (`z = 0`),
`simXorOracleBwd L R P ψ` equals `xorOracleBwd (L ∘ P ∘ R) ψ` on the entire state space.
-/
theorem simXorOracleBwd_eq_on_clean_ancilla {w : Nat} {γ : Type v} {M : Type u} [OfNat M 0]
    (L R P : Bijection (BitVec w)) (ψ : XorQState w γ M)
    (hclean : ∀ x y z g, z ≠ (0 : BitVec w) → ψ x y z g = 0) :
    simXorOracleBwd L R P ψ = xorOracleBwd ((Bijection.sandwich L R).toFun P) ψ := by
  funext x y z g
  by_cases hz : z = 0
  · subst hz
    exact simXorOracleBwd_exact_clean_ancilla L R P ψ x y g
  · have h1 : simXorOracleBwd L R P ψ x y z g =
        ψ x (y ^^^ R.invFun (z ^^^ P.invFun (L.invFun x))) z g := by
      simp [simXorOracleBwd, xorOracleBwdAnc, applyReg1, applyReg3, cnot32,
        Bijection.symm, L.right_inv, R.right_inv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [h1, hclean _ _ z g hz]
    exact (hclean _ _ z g hz).symm

end QuantumXorOracle

/-! ### 3. Tweakable 1-of-k Families and Coherent Tweak-Oracle Reduction (XMSS-T) -/

section TweakableCombiner

/-- A tweakable permutation family indexed by tweak space `τ` (e.g., `(PK.seed, ADRS)`). -/
abbrev TweakableBijection (τ : Type u) (α : Type v) := τ → Bijection α

/-- Pointwise sequential composition of a list of tweakable bijections. -/
def composeTweakList {τ : Type u} {α : Type v} (fs : List (TweakableBijection τ α)) :
    TweakableBijection τ α :=
  fun t => Bijection.composeList (fs.map (fun f => f t))

/--
For EVERY tweak `t : τ`, composing `before ++ [P] ++ after` isolates the honest
tweakable component `P t` via `Bijection.sandwich`.
-/
theorem composeTweakList_isolate {τ : Type u} {α : Type v}
    (before : List (TweakableBijection τ α))
    (P : TweakableBijection τ α)
    (after : List (TweakableBijection τ α))
    (t : τ) :
    composeTweakList (before ++ [P] ++ after) t =
      (Bijection.sandwich (composeTweakList before t) (composeTweakList after t)).toFun (P t) := by
  simp only [composeTweakList, List.map_append, List.map_cons, List.map_nil]
  exact Bijection.composeList_isolate (before.map (fun f => f t)) (P t) (after.map (fun f => f t))

/--
Per-tweak uniform distribution preservation: for every fixed tweak `t : τ`,
if `P t` is uniformly random over `Bijection α` independent of `before` and `after`,
then `composeTweakList (before ++ [P] ++ after) t` has the exact uniform distribution.
-/
theorem tweakable_uniform_per_tweak {τ : Type u} {α : Type v}
    (allPerms : List (Bijection α))
    (hnodup : allPerms.Nodup)
    (hcomplete : ∀ Q : Bijection α, Q ∈ allPerms)
    (before after : List (TweakableBijection τ α))
    (t : τ)
    (E : Bijection α → Bool) :
    (allPerms.filter (fun Q =>
      E (Bijection.composeList (before.map (fun f => f t) ++ [Q] ++ after.map (fun f => f t))))).length =
      (allPerms.filter E).length :=
  uniform_chain_preserves_event_count allPerms hnodup hcomplete
    (before.map (fun f => f t)) (after.map (fun f => f t)) E

/--
Lift any tweakable bijection `Q : τ → Bijection α` to a single bijection on `τ × α`
mapping `(t, x) ↦ (t, Q t x)` (matching coherent quantum tweak-oracle queries `|t, x, w⟩ ↦ |t, Q_t(x), w⟩`).
-/
def TweakableBijection.liftProd {τ : Type u} {α : Type v} (Q : TweakableBijection τ α) :
    Bijection (τ × α) where
  toFun := fun p => (p.1, (Q p.1).toFun p.2)
  invFun := fun p => (p.1, (Q p.1).invFun p.2)
  left_inv p := by
    cases p with
    | mk t x => simp [(Q t).left_inv]
  right_inv p := by
    cases p with
    | mk t y => simp [(Q t).right_inv]

theorem TweakableBijection.liftProd_composeList {τ : Type u} {α : Type v}
    (fs : List (TweakableBijection τ α)) :
    (composeTweakList fs).liftProd = Bijection.composeList (fs.map TweakableBijection.liftProd) := by
  induction fs with
  | nil =>
    apply Bijection.ext
    intro ⟨t, x⟩
    rfl
  | cons f fs ih =>
    apply Bijection.ext
    intro ⟨t, x⟩
    change (t, (f t).toFun ((composeTweakList fs t).toFun x)) =
      f.liftProd.toFun ((Bijection.composeList (fs.map TweakableBijection.liftProd)).toFun (t, x))
    rw [← ih]
    rfl

/--
**Exact Zero-Loss Coherent Quantum Tweak-Oracle Reduction (`q → q`, QICM):**
Any `q`-query quantum algorithm making coherent superposition queries `|t, x, w⟩ ↦ |t, Q_t(x), w⟩`
and inverse queries `|t, y, w⟩ ↦ |t, Q_t⁻¹(y), w⟩` against a sequential tweakable chain
`Q_T = composeTweakList (before ++ [P] ++ after)` reduces 1-to-1 (`q → q`, exact state-vector
equality, zero advantage loss) to coherent tweak-oracle access to the single honest
tweakable permutation `P_T`.
-/
theorem tweakable_evalQuantum_chain_isolate {τ : Type u} {α : Type v} {γ : Type w} {M : Type z}
    (before : List (TweakableBijection τ α))
    (P : TweakableBijection τ α)
    (after : List (TweakableBijection τ α))
    (C : QuantumCircuit (τ × α) γ M)
    (ψ₀ : QState (τ × α) γ M) :
    evalQuantum (composeTweakList (before ++ [P] ++ after)).liftProd C ψ₀ =
      evalQuantum P.liftProd
        (reduceQuantum (composeTweakList before).liftProd (composeTweakList after).liftProd C) ψ₀ := by
  rw [TweakableBijection.liftProd_composeList, List.map_append, List.map_append,
    List.map_cons, List.map_nil]
  rw [evalQuantum_chain_isolate]
  rw [← TweakableBijection.liftProd_composeList, ← TweakableBijection.liftProd_composeList]

/-! ### 4. Concrete XMSS-T 512-Bit Tweakable Pair (`Threefish-512_T ∘ SHA-512-perm_T`) -/

/-- Exact equivalence between `Sha2State 64` (8-field record) and `Threefish512State` (`Fin 8 → BitVec 64`). -/
def sha512ToThreefish (s : Sha2State 64) : Threefish512State
  | ⟨0, _⟩ => s.a | ⟨1, _⟩ => s.b | ⟨2, _⟩ => s.c | ⟨3, _⟩ => s.d
  | ⟨4, _⟩ => s.e | ⟨5, _⟩ => s.f | ⟨6, _⟩ => s.g | ⟨7, _⟩ => s.h

def threefishToSha512 (x : Threefish512State) : Sha2State 64 :=
  { a := x 0, b := x 1, c := x 2, d := x 3, e := x 4, f := x 5, g := x 6, h := x 7 }

private theorem sha512ToThreefish_left (s : Sha2State 64) :
    threefishToSha512 (sha512ToThreefish s) = s := by
  cases s; rfl

private theorem sha512ToThreefish_right (x : Threefish512State) :
    sha512ToThreefish (threefishToSha512 x) = x := by
  funext i
  match i with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl

/-- Transport any `Sha2State 64` bijection onto `Threefish512State` (`Fin 8 → BitVec 64`). -/
def sha512OnThreefishState (b : Bijection (Sha2State 64)) : Bijection Threefish512State where
  toFun := fun x => sha512ToThreefish (b.toFun (threefishToSha512 x))
  invFun := fun y => sha512ToThreefish (b.invFun (threefishToSha512 y))
  left_inv x := by
    simp [sha512ToThreefish_left, b.left_inv, sha512ToThreefish_right]
  right_inv y := by
    simp [sha512ToThreefish_left, b.right_inv, sha512ToThreefish_right]

/--
Concrete kernel-checked XMSS-T tweakable 512-bit sequential pair:
given any tweak schedule `(shaSchedule t, tfSteps t)` derived from `(PK.seed, ADRS)`,
`Q_t = Threefish-512_{tfSteps t} ∘ SHA-512-perm_{shaSchedule t}` is a provable
`TweakableBijection τ Threefish512State` directly plugging into `tweakable_evalQuantum_chain_isolate`.
-/
def xmssSeq512TweakBij {τ : Type u}
    (shaSchedule : τ → List (BitVec 64))
    (tfSteps : τ → List (Bijection Threefish512State)) :
    TweakableBijection τ Threefish512State :=
  composeTweakList
    [ fun t => threefish512PermBij (tfSteps t)
    , fun t => sha512OnThreefishState (sha512PermBij (shaSchedule t)) ]

/--
1-query inverse-query structural relation on untweaked full-state feed-forward
`F(m) = trunc (Q(iv ^^^ m) ^^^ m)`: for ANY output `y : BitVec w`, querying
`x = Q⁻¹(y)` and setting `m = x ^^^ iv` deterministically satisfies
`trunc (Q(iv ^^^ m) ^^^ m) = trunc (y ^^^ m)`. Thus any black-box RO simulator
answering `Q⁻¹(y)` must find `m` with `RO(m) = trunc (y ^^^ m)` (preventing full
RO indifferentiability without capacity bits, even classically).
-/
theorem truncFeedForward_inverse_relation {w k : Nat}
    (Q : Bijection (BitVec w)) (iv y : BitVec w) (trunc : BitVec w → BitVec k) :
    let m := Q.invFun y ^^^ iv
    trunc (Q.toFun (iv ^^^ m) ^^^ m) = trunc (y ^^^ m) := by
  dsimp only
  have h : iv ^^^ (Q.invFun y ^^^ iv) = Q.invFun y := by
    rw [BitVec.xor_comm iv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rw [h, Q.right_inv]

end TweakableCombiner

end PermCombiner
