module
public import PresentCircuit
public import NetworkTail
@[expose] public section

/-!
# The present unit line and passive conditioning of the D033 state

Regroup only the indices of the original joint state. Transport the
prefix by the existing chart, leaving the suffix and the window untouched.
The unit-line block retains all their off-diagonal entries. No division
is used until the prefix has positive mass.
-/
namespace PalomarChallenge.PassiveCut
open Part8Draft Part9Draft Part9Draft.FutureMarginal PresentCircuit
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

variable (V : ParentDirections) (hV : UnitaryDirections V)

theorem chart_block (h : UnitaryDirections V) (k : ℕ) (j : Word k)
    (M : Operator (Word k)) :
    let T := chart V k j
    let P := normalizedCorner (1 : Operator (FrameIndex k))
    P * (T * M * Tᴴ) * P = M j j • P := by
  dsimp only
  obtain ⟨hT,_,hP⟩ := chart_laws V h k j
  let T := chart V k j
  let E := Matrix.single j j (1 : ℂ)
  let P := normalizedCorner (1 : Operator (FrameIndex k))
  have l : P * T = T * E := by
    change T * E * Tᴴ = P at hP
    rw [← hP, Matrix.mul_assoc, hT, Matrix.mul_one]
  have r : Tᴴ * P = E * Tᴴ := by
    change T * E * Tᴴ = P at hP
    rw [← hP, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hT, Matrix.one_mul]
  have proj : E * M * E = M j j • E := by
    simp only [E, Matrix.single_mul_mul_single, Matrix.smul_single, smul_eq_mul,
      one_mul, mul_one]
  change P * (T * M * Tᴴ) * P = M j j • P
  calc
    _ = P * T * M * (Tᴴ * P) := by simp only [Matrix.mul_assoc]
    _ = T * (E * M * E) * Tᴴ := by rw [l,r]; simp only [Matrix.mul_assoc]
    _ = M j j • P := by
      rw [proj, Matrix.mul_smul, Matrix.smul_mul]
      exact congrArg (fun B => M j j • B) hP

abbrev Slot (L : ℕ) := Word L × WindowIndex

def block (k L : ℕ) (x y : Slot L) : Operator (Word k) :=
  fun u v => Omega V 0 () (k+L) (appendWord u L x.1,x.2) (appendWord v L y.1,y.2)

theorem block_entry (k : ℕ) (j : Word k) (L : ℕ) (x y : Slot L) :
    block V k L x y j j = (historyWeight V 0 () k j : ℂ) * Omega V k j L x y := by
  obtain ⟨η,a⟩ := x
  obtain ⟨ξ,b⟩ := y
  simp only [block,Omega,NetworkTail.prefix_factor,Matrix.smul_apply,smul_eq_mul]

include hV in
theorem passive_block (k : ℕ) (j : Word k) (L : ℕ) (x y : Slot L) :
    let T := chart V k j
    let P := normalizedCorner (1 : Operator (FrameIndex k))
    P * (T * block V k L x y * Tᴴ) * P =
      ((historyWeight V 0 () k j : ℂ) * Omega V k j L x y) • P := by
  dsimp only
  rw [chart_block V hV, block_entry]

include hV in
theorem conditioned_block (k : ℕ) (j : Word k) (L : ℕ) (x y : Slot L)
    (hw : 0 < historyWeight V 0 () k j) :
    let T := chart V k j
    let P := normalizedCorner (1 : Operator (FrameIndex k))
    (historyWeight V 0 () k j : ℂ)⁻¹ • (P * (T * block V k L x y * Tᴴ) * P) =
      Omega V k j L x y • P := by
  dsimp only
  have hn : (historyWeight V 0 () k j : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [passive_block V hV, smul_smul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

private theorem slice_entry {A B S : Type} [Fintype A] [Fintype B] [Fintype S]
    [DecidableEq S] (U : Matrix B A ℂ) (R : Operator (A × S)) (x y : S) (a b : B) :
    ((U ⊗ₖ (1 : Operator S)) * R * (U ⊗ₖ (1 : Operator S))ᴴ) (a,x) (b,y) =
      (U * R.submatrix (fun u => (u,x)) (fun v => (v,y)) * Uᴴ) a b := by
  simp [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply,Matrix.one_apply,apply_ite (starRingEnd ℂ)]

/-- The root state, with its history index cut after k symbols. -/
def regroup (k L : ℕ) : Operator (Word k × Slot L) :=
  fun p q => block V k L p.2 q.2 p.1 q.1

/-- The same state in the passive chart on the prefix alone. -/
def in_chart (k : ℕ) (j : Word k) (L : ℕ) : Operator (Coord k × Slot L) :=
  let U := chart V k j ⊗ₖ (1 : Operator (Slot L))
  U * regroup V k L * Uᴴ

theorem chart_entry (k : ℕ) (j : Word k) (L : ℕ) (x y : Slot L) :
    (in_chart V k j L).submatrix (fun u => (u,x)) (fun v => (v,y)) =
      chart V k j * block V k L x y * (chart V k j)ᴴ := by
  ext a b
  exact slice_entry (chart V k j) (regroup V k L) x y a b

include hV in
theorem passive_joint (k : ℕ) (j : Word k) (L : ℕ) :
    let P := normalizedCorner (1 : Operator (FrameIndex k))
    let C := P ⊗ₖ (1 : Operator (Slot L))
    C * in_chart V k j L * C =
      (historyWeight V 0 () k j : ℂ) • (P ⊗ₖ Omega V k j L) := by
  let P := normalizedCorner (1 : Operator (FrameIndex k))
  have hp : Pᴴ = P := (normalizedCorner_projection _).1
  dsimp only
  ext ⟨a,x⟩ ⟨b,y⟩
  have e := slice_entry P (in_chart V k j L) x y a b
  rw [Matrix.conjTranspose_kronecker, hp, Matrix.conjTranspose_one,
    chart_entry, passive_block V hV] at e
  refine e.trans ?_
  simp only [Matrix.smul_apply,Matrix.kroneckerMap_apply,smul_eq_mul]
  ring

include hV in
theorem conditioned_joint (k : ℕ) (j : Word k) (L : ℕ)
    (hw : 0 < historyWeight V 0 () k j) :
    let P := normalizedCorner (1 : Operator (FrameIndex k))
    let C := P ⊗ₖ (1 : Operator (Slot L))
    (historyWeight V 0 () k j : ℂ)⁻¹ • (C * in_chart V k j L * C) =
      P ⊗ₖ Omega V k j L := by
  dsimp only
  have hn : (historyWeight V 0 () k j : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  rw [passive_joint V hV, inv_smul_smul₀ hn]

include hV in
theorem cut_trace (k : ℕ) (j : Word k) (L : ℕ) :
    let P := normalizedCorner (1 : Operator (FrameIndex k))
    let C := P ⊗ₖ (1 : Operator (Slot L))
    Matrix.trace (C * in_chart V k j L * C) = (historyWeight V 0 () k j : ℂ) := by
  dsimp only
  obtain ⟨hT,_,hP⟩ := chart_laws V hV k j
  have tr : Matrix.trace (normalizedCorner (1 : Operator (FrameIndex k))) = 1 := by
    rw [← hP, Matrix.trace_mul_cycle, hT, Matrix.one_mul, Matrix.trace_single_eq_same]
  rw [passive_joint V hV, Matrix.trace_smul, Matrix.trace_kronecker, tr,
    Omega_trace V hV, one_mul, smul_eq_mul, mul_one]

include hV in
/-- The original state supplies its own normalizer through the compressed trace. -/
theorem joint_by_trace (k : ℕ) (j : Word k) (L : ℕ)
    (hw : 0 < historyWeight V 0 () k j) :
    let P := normalizedCorner (1 : Operator (FrameIndex k))
    let C := P ⊗ₖ (1 : Operator (Slot L))
    let D := C * in_chart V k j L * C
    (Matrix.trace D)⁻¹ • D = P ⊗ₖ Omega V k j L := by
  dsimp only
  rw [cut_trace V hV, conditioned_joint V hV k j L hw]

#print axioms cut_trace
#print axioms joint_by_trace
#print axioms passive_block
#print axioms conditioned_block
#print axioms passive_joint
#print axioms conditioned_joint
end
end PalomarChallenge.PassiveCut
