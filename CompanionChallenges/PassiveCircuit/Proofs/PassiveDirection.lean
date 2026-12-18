module
public import PassiveBorn
@[expose] public section

/-!
# Directional response of the existing four-way operator

A direction X in U(2) is an argument of the response, in the original
ordered window. Only X = I is used by the D033 preparation. Evaluating
the operator at another direction does not assert that the frame has a
control policy or that the root state realizes every such direction.
-/
namespace PalomarChallenge.PassiveDirection
open Part8Draft Part9Draft Part9Draft.FutureMarginal
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Two := Operator (Fin 2)
def weight (A : WindowOperator) (X : Two) (μ : Fin 4) : ℝ :=
  (Matrix.trace (measurementEffect A μ * normalizedCorner X)).re
def incoming (k : ℕ) (j : Word k) (A : WindowOperator) (X : Two) :=
  Q k j ⊗ₖ act A X
def component (k : ℕ) (j : Word k) (A : WindowOperator) (X : Two) (μ : Fin 4) :=
  Q k j ⊗ₖ act (pauliLine μ) (act A X)
def arrow (k : ℕ) (j : Word k) (A : WindowOperator) (X : Two) (μ : Fin 4) :=
  Pol (positiveSqrt (normalizedCorner (component k j A X μ)) *
    positiveSqrt (normalizedCorner (incoming k j A X)))

theorem reference : normalizedCorner (1 : Two) = pauliLine 0 := by
  rw [normalizedCorner_eq_line]
  norm_num [pairing,pauliLine,pauli,Matrix.trace,Matrix.diag,Fin.sum_univ_two]

private theorem left_unitary (X : Two) (hx : IsMatrixUnitary X) :
    IsMatrixUnitary (leftAction X) := by
  constructor <;>
    simp only [leftAction,twoSided,Matrix.transpose_one,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hx.1,hx.2,
      Matrix.one_mul,Matrix.one_kronecker_one]

private theorem to_ray (X : Two) (hx : IsMatrixUnitary X) :
    leftAction X * pauliLine 0 * (leftAction X)ᴴ = normalizedCorner X := by
  rw [← reference,← adjointAction,← normalizedCorner_act_unitary _ (left_unitary X hx),
    leftAction,act_twoSided,Matrix.mul_one,Matrix.mul_one]

/-- X is the original incoming matrix of the one-step response.
The auxiliary left action in the proof writes X as X times I. -/
theorem evaluate (A : WindowOperator) (X : Two) (hx : IsMatrixUnitary X) (μ : Fin 4) :
    weight A X μ = (Matrix.trace (measurementEffect (A * leftAction X) μ * pauliLine 0)).re := by
  have he : measurementEffect (A * leftAction X) μ =
      (leftAction X)ᴴ * measurementEffect A μ * leftAction X := by
    simp only [measurementEffect,recordedBlock,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [weight,← to_ray X hx,he]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (leftAction X)ᴴ]
  simp only [Matrix.mul_assoc]

/-- All four responses belong to one POVM. -/
theorem normalized (A : WindowOperator) (ha : IsMatrixUnitary A) (X : Two)
    (hx : IsMatrixUnitary X) : (∑ μ : Fin 4, weight A X μ) = 1 := by
  let V : ParentDirections := fun _ _ => A * leftAction X
  have hv : UnitaryDirections V := fun _ _ => matrixUnitary_mul ha (left_unitary X hx)
  have h := RadialShell.born_sum V hv 0 ()
  simp_rw [RadialShell.born_trace] at h
  simp_rw [evaluate A X hx]
  exact h

/-- Use the same input and selected component in the child comparison
grade. This extends the temporal calculation to any unitary direction.
A vanishing component has zero polar and zero response. -/
theorem response (k : ℕ) (j : Word k) (A : WindowOperator) (ha : IsMatrixUnitary A)
    (X : Two) (hx : IsMatrixUnitary X) (μ : Fin 4) :
    let p := weight A X μ
    let Y := component k j A X μ
    let T := arrow k j A X μ
    p = ‖T.trace‖^2 ∧ (Y = 0 → T = 0 ∧ p = 0) ∧
      (Y ≠ 0 → 0 < p ∧ p = Real.cos (RadialShell.buresAngle (incoming k j A X) Y)^2 ∧
        Tᴴ * T = normalizedCorner (incoming k j A X) ∧ T * Tᴴ = frameCorner (k+1) (j,μ)) := by
  -- Only the entry at (k,j) is used in these one-step identities.
  let V : ParentDirections := fun _ _ => A * leftAction X
  have hv : UnitaryDirections V := fun _ _ => matrixUnitary_mul ha (left_unitary X hx)
  have hi : predecessorQ V k j = incoming k j A X := by
    rw [predecessorQ,incoming,show V k j = A * leftAction X from rfl,act_mul,
      leftAction,act_twoSided,Matrix.mul_one,Matrix.mul_one]
  have hy : selectedQ V k j μ = component k j A X μ := by
    rw [selectedQ,component,show V k j = A * leftAction X from rfl,act_mul,
      leftAction,act_twoSided,Matrix.mul_one,Matrix.mul_one]
  have ht : polarStep V k j μ = arrow k j A X μ := by rw [polarStep,arrow,hi,hy]
  have hw : historyWeight V k j 1 ((),μ) = weight A X μ := by
    rw [RadialShell.born_trace,evaluate A X hx]
  dsimp only
  rw [← hw,← ht,← hy,← hi]
  refine ⟨(RadialShell.born_from_polar V hv k j μ).2,?_,fun hn => ?_⟩
  · intro hz
    have he : normalizedCorner (selectedQ V k j μ) = 0 := by
      rw [hz,normalizedCorner_eq_line]
      simp [pairing]
    constructor
    · rw [polarStep,positiveSqrt_projection _ (normalizedCorner_projection _),he,Matrix.zero_mul]
      simp [Pol]
    · rw [RadialShell.history_ratio V hv,hz]
      simp [hsLength,pairing]
  obtain ⟨hp,_,_,_,_,_,hb⟩ := RadialShell.born_angle V hv k j μ hn
  obtain ⟨_,_,_,hs,hf,_⟩ := bures_temporal_ray V hv k j μ hn
  exact ⟨hp,hb,hs,hf.trans (selectedQ_normalizedCorner V k j μ hn)⟩

/-- A passive change of the coordinates of both arguments leaves the
pairing invariant. It cannot turn a uniform law into a nonuniform one. -/
theorem simultaneous (W E R : WindowOperator) (hw : IsMatrixUnitary W) :
    Matrix.trace (adjointAction W E * adjointAction W R) = Matrix.trace (E * R) := by
  simp only [adjointAction,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W,hw.1,Matrix.one_mul,Matrix.trace_mul_comm W]
  simp only [Matrix.mul_assoc,hw.1,Matrix.mul_one]

end
end PalomarChallenge.PassiveDirection
