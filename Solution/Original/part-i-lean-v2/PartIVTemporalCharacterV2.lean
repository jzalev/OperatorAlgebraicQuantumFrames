module
public import PartIVRank32Z6V2
public import PartIVStationaryImageV2
@[expose] public section

/-!
# Part IV: whether stationarity forces the temporal character

The stationary parent direction ranges over arbitrary `U(4)`.  This file
tests the proposed dependence of the temporal line on the derived spatial
`U(3)` block by using the admissible family `diag(z,1,1,1)`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder Pointwise

/-- An arbitrary temporal phase with the spatial block fixed to the identity. -/
def temporalPhaseParent (z : unitary ℂ) : BoundaryMatrix :=
  Matrix.diagonal fun a : Fin 4 => if a = 0 then (z : ℂ) else 1

theorem temporalPhaseParent_unitary (z : unitary ℂ) :
    IsMatrixUnitary (temporalPhaseParent z) := by
  constructor
  · rw [temporalPhaseParent, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0
      · subst i
        simpa using Unitary.coe_star_mul_self z
      · simp [hi]
    · simp [hij]
  · rw [temporalPhaseParent, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : i = 0
      · subst i
        simpa using Unitary.coe_mul_star_self z
      · simp [hi]
    · simp [hij]

/-- Restriction of a boundary matrix to the three non-temporal indices. -/
def rootedSpatialBlock (V : BoundaryMatrix) :
    Matrix RootedSpatialIndex RootedSpatialIndex ℂ :=
  fun i j => V i.1 j.1

theorem rootedSpatialBlock_temporalPhaseParent (z : unitary ℂ) :
    rootedSpatialBlock (temporalPhaseParent z) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [rootedSpatialBlock, temporalPhaseParent,
      i.property]
  · have hcoe : (i.1 : Fin 4) ≠ j.1 := by
      intro h
      exact hij (Subtype.ext h)
    simp [rootedSpatialBlock, temporalPhaseParent,
      hij, hcoe]

/-- The actual spatial unitary extracted from the temporal-phase family. -/
def temporalPhaseParentSpatialUnitary (z : unitary ℂ) :
    Matrix.unitaryGroup RootedSpatialIndex ℂ :=
  ⟨rootedSpatialBlock (temporalPhaseParent z), by
    rw [rootedSpatialBlock_temporalPhaseParent]
    exact (1 : Matrix.unitaryGroup RootedSpatialIndex ℂ).property⟩

@[simp]
theorem temporalPhaseParentSpatialUnitary_eq_one (z : unitary ℂ) :
    temporalPhaseParentSpatialUnitary z = 1 := by
  apply Subtype.ext
  exact rootedSpatialBlock_temporalPhaseParent z

theorem temporalPhaseParent_temporal_entry (z : unitary ℂ) :
    temporalPhaseParent z 0 0 = (z : ℂ) := by
  simp [temporalPhaseParent]

/-- The window lift of each temporal-phase parent is admitted by stationarity.
Its temporal branch recovers the proposed phase in the Pauli coordinates. -/
theorem temporalPhaseParent_stationary_admissible (z : unitary ℂ) :
    IsMatrixUnitary (adjointAction windowPauliFrame (temporalPhaseParent z)) ∧
      stationaryPauliFourWindow
        (adjointAction windowPauliFrame (temporalPhaseParent z)) 0 =
          temporalPhaseParent z := by
  constructor
  · exact isMatrixUnitary_mul
      (isMatrixUnitary_mul windowPauliFrame_unitary (temporalPhaseParent_unitary z))
      (isMatrixUnitary_adjoint windowPauliFrame_unitary)
  · rw [stationaryPauliFourWindow_temporal, boundaryInPauliCoordinates]
    exact congrFun (adjointAction_adjoint_inverse windowPauliFrame_unitary).1 _

/-- A nonzero test element of the temporal--right marked corner. -/
def rootedTemporalTest : BoundaryMatrix :=
  boundaryMatrixUnit 0 0

theorem rootedTemporalTest_in_marked_corner (s : Fin 4) :
    rootedTemporalProjector * rootedTemporalTest *
        pauliCharacterPlusProjector s = rootedTemporalTest := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rootedTemporalProjector, rootedTemporalTest,
      boundaryMatrixUnit, pauliCharacterPlusProjector,
      pauliFourierCharacter, Matrix.mul_apply,
      Matrix.diagonal, Matrix.single_apply, Fin.sum_univ_four]

theorem rootedTemporalTest_ne_zero : rootedTemporalTest ≠ 0 := by
  intro h
  have h00 := congrArg (fun X : BoundaryMatrix => X 0 0) h
  norm_num [rootedTemporalTest, boundaryMatrixUnit,
    Matrix.single_apply] at h00

theorem temporalPhaseParent_leftAction (z : unitary ℂ) :
    temporalPhaseParent z * rootedTemporalTest =
      (z : ℂ) • rootedTemporalTest := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [temporalPhaseParent, rootedTemporalTest,
      boundaryMatrixUnit, Matrix.mul_apply, Matrix.diagonal,
      Matrix.single_apply, Fin.sum_univ_four]

/-- No character of the spatial `U(3)` action reproduces the temporal action
for every stationary parent direction: all these parents have spatial block
`I₃`, while their temporal phase is arbitrary. -/
theorem no_stationary_forced_temporal_character :
    ¬ ∃ χ : Matrix.unitaryGroup RootedSpatialIndex ℂ →* unitary ℂ,
      ∀ z : unitary ℂ,
        temporalPhaseParent z * rootedTemporalTest =
          ((χ (temporalPhaseParentSpatialUnitary z) : unitary ℂ) : ℂ) •
            rootedTemporalTest := by
  rintro ⟨χ, hχ⟩
  let z : unitary ℂ := -(1 : unitary ℂ)
  have h := hχ z
  rw [temporalPhaseParent_leftAction,
    temporalPhaseParentSpatialUnitary_eq_one, map_one] at h
  have h00 := congrArg (fun X : BoundaryMatrix => X 0 0) h
  norm_num [z, rootedTemporalTest, boundaryMatrixUnit,
    Matrix.single_apply] at h00
  have hne : -(1 : unitary ℂ) ≠ 1 := by
    intro hz
    have hz' := congrArg (fun w : unitary ℂ => (w : ℂ)) hz
    have hzre := congrArg Complex.re hz'
    norm_num [Unitary.coe_neg] at hzre
  exact hne h00

/-- The inverse determinant is a valid character of the spatial `U(3)`. -/
def inverseDeterminantCharacter :
    Matrix.unitaryGroup RootedSpatialIndex ℂ →* unitary ℂ :=
  (unitaryDeterminant RootedSpatialIndex)⁻¹

@[simp]
theorem inverseDeterminantCharacter_apply
    (G : Matrix.unitaryGroup RootedSpatialIndex ℂ) :
    inverseDeterminantCharacter G =
      (unitaryDeterminant RootedSpatialIndex G)⁻¹ :=
  rfl

/-- An additional determinant-one block coupling would force the temporal
phase to be the inverse-determinant character.  Stationarity itself does not
supply the displayed hypothesis. -/
theorem temporalPhase_eq_inverseDeterminant_of_blockDet_one
    (z : unitary ℂ)
    (G : Matrix.unitaryGroup RootedSpatialIndex ℂ)
    (hdet : z * unitaryDeterminant RootedSpatialIndex G = 1) :
    z = inverseDeterminantCharacter G := by
  change z = (unitaryDeterminant RootedSpatialIndex G)⁻¹
  rw [mul_comm] at hdet
  exact eq_inv_of_mul_eq_one_right hdet






end
end BoundaryV2
