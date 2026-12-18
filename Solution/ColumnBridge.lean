module
public import Solution.ParentRecovery
@[expose] public section

/-!
# Outcome-register tests on the actual blank column

We keep the input as an operator variable. The prescribed temporal input
corner is treated separately at the end. All basis changes on the input
are the existing normalized Pauli change of coordinates.
-/
namespace PalomarChallenge.Part9Draft.ColumnBridge
open Part8Draft ArcFamily
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The spatial swap in the ordered Pauli basis t,x,y,z. -/
def swap (p : Arc) : Operator (Fin 4) :=
  !![1,0,0,0; 0,0,1,0; 0,((phase p) : ℂ),0,0; 0,0,0,1]

/-- C† (F ⊗ I) C uses the blank outcome column of the submitted dilation. -/
def pullback (p : Arc) (F : Operator (Fin 4)) : WindowOperator :=
  (ParentRecovery.column p)ᴴ * (F ⊗ₖ (1 : WindowOperator)) * ParentRecovery.column p

theorem column_entry (p : Arc) (μ : Fin 4) (a b : WindowIndex) :
    ParentRecovery.column p (μ,a) b = recordedBlock (parent p 0 ()) μ a b :=
  congrArg (fun M : WindowOperator => M a b)
    ((closed_dilation _ (parent_unitary p 0 ())).2 μ)

private theorem weighted_entry (p : Arc) (F : Operator (Fin 4)) (μ : Fin 4)
    (a b : WindowIndex) :
    ((F ⊗ₖ (1 : WindowOperator)) * ParentRecovery.column p) (μ,a) b =
      ∑ ν, F μ ν * recordedBlock (parent p 0 ()) ν a b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro ν _
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, column_entry, mul_ite, ite_mul]

/-- Off-diagonal tests retain the cross terms between recording blocks. -/
theorem pullback_blocks (p : Arc) (F : Operator (Fin 4)) :
    pullback p F = ∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν •
      ((recordedBlock (parent p 0 ()) μ)ᴴ * recordedBlock (parent p 0 ()) ν) := by
  rw [pullback, Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro μ _
  simp only [Matrix.conjTranspose_apply, weighted_entry, column_entry, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ν _
  conv_rhs => rw [Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.conjTranspose_apply]
  ring

/-- The four coordinate projectors give exactly the C028 effects. -/
theorem pullback_effect (p : Arc) (μ : Fin 4) :
    pullback p (Matrix.single μ μ 1) = measurementEffect (parent p 0 ()) μ := by
  rw [pullback_blocks, Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single μ]
    · simp [measurementEffect]
    · intro ν _ hν
      simp [hν.symm]
    · simp
  · intro ν _ hν
    simp [hν.symm]
  · simp

theorem parent_pauli (p : Arc) : markedPauliCoordinates (parent p 0 ()) = swap p := by
  change BoundaryV2.adjointAction BoundaryV2.windowPauliFrameᴴ
    (windowBoundaryCoordinates (parent p 0 ())) = _
  unfold parent
  rw [StarAlgEquiv.apply_symm_apply, BoundaryV2.spatialSwapParent,
    BoundaryV2.adjointAction_comp, BoundaryV2.windowPauliFrame_unitary.1]
  simp only [BoundaryV2.adjointAction, Matrix.one_mul, Matrix.conjTranspose_one,
    Matrix.mul_one]
  rfl

theorem line_pauli (μ : Fin 4) :
    markedPauliCoordinates (pauliLine μ) = Matrix.single μ μ (1 : ℂ) :=
  BoundaryV2.boundaryInPauliCoordinates_pauliLine μ

theorem orientation (μ : Fin 4) :
    markedPauliCoordinates ((windowLeft μ)ᴴ * pauliLine μ) = Matrix.single 0 μ 1 := by
  have hl : markedPauliCoordinates (windowLeft μ) = BoundaryV2.leftPauliInPauliBasis μ :=
    BoundaryV2.boundaryWindowBranch_inPauliBasis μ
  rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
    hl, line_pauli]
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    norm_num [BoundaryV2.leftPauliInPauliBasis, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.single_apply, Fin.sum_univ_four, Matrix.one_apply]

theorem block_pauli (p : Arc) (μ : Fin 4) :
    markedPauliCoordinates (recordedBlock (parent p 0 ()) μ) =
      Matrix.single 0 μ 1 * swap p := by
  rw [recordedBlock, map_mul, orientation, parent_pauli]

private theorem cross_pauli (p : Arc) (μ ν : Fin 4) :
    markedPauliCoordinates ((recordedBlock (parent p 0 ()) μ)ᴴ *
      recordedBlock (parent p 0 ()) ν) = (swap p)ᴴ * Matrix.single μ ν 1 * swap p := by
  rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
    block_pauli, block_pauli, Matrix.conjTranspose_mul]
  simp only [Matrix.conjTranspose_single, star_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Matrix.single μ (0 : Fin 4) (1 : ℂ))
    (Matrix.single 0 ν (1 : ℂ)) (swap p), Matrix.single_mul_single_same, one_mul]

/-- Exact pullback formula for a full register observable, before any state is fixed. -/
theorem pullback_pauli (p : Arc) (F : Operator (Fin 4)) :
    markedPauliCoordinates (pullback p F) = (swap p)ᴴ * F * swap p := by
  rw [pullback_blocks]
  simp only [map_sum, map_smul, cross_pauli]
  have e : (∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν •
      (Matrix.single μ ν 1 : Operator (Fin 4))) = F := by
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact (Matrix.matrix_eq_sum_single F).symm
  calc
    _ = (swap p)ᴴ * (∑ μ : Fin 4, ∑ ν : Fin 4, F μ ν •
        (Matrix.single μ ν 1 : Operator (Fin 4))) * swap p := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [e]

/-- The temporal input has one nonvanishing recording block. -/
theorem root_block (p : Arc) (μ : Fin 4) :
    recordedBlock (parent p 0 ()) μ * pauliLine 0 = if μ = 0 then pauliLine 0 else 0 := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (recordedBlock (parent p 0 ()) μ * pauliLine 0) =
    markedPauliCoordinates (if μ = 0 then pauliLine 0 else 0)
  rw [map_mul, block_pauli, line_pauli, Matrix.single_mul_mul_single]
  fin_cases μ <;> norm_num [swap, line_pauli]

theorem root_column_independent (p q : Arc) :
    ParentRecovery.column p * pauliLine 0 = ParentRecovery.column q * pauliLine 0 := by
  ext ⟨μ,a⟩ b
  calc
    _ = (recordedBlock (parent p 0 ()) μ * pauliLine 0) a b := by
      simp only [Matrix.mul_apply, column_entry]
    _ = (recordedBlock (parent q 0 ()) μ * pauliLine 0) a b := by rw [root_block, root_block]
    _ = _ := by simp only [Matrix.mul_apply, column_entry]

/-- Even a coherent register test sees no phase on the prescribed temporal input. -/
theorem temporal_entry (p : Arc) (F : Operator (Fin 4)) :
    markedPauliCoordinates (pullback p F) 0 0 = F 0 0 := by
  rw [pullback_pauli]
  norm_num [swap, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]

end
end PalomarChallenge.Part9Draft.ColumnBridge
