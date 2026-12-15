module
public import ChallengeIV.Core
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
abbrev M4 := Operator (Fin 4)
abbrev End4 := Superoperator (Fin 4)
def boundaryMatrixUnit (a b : Fin 4) : M4 := Matrix.single a b 1
def windowIndexEquiv : WindowIndex ≃ Fin 4 where
  toFun p := ![![0, 1], ![2, 3]] p.1 p.2
  invFun i := ![(0, 0), (0, 1), (1, 0), (1, 1)] i
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- Reindexing of the operator-window coordinates by the stated row-major
equivalence. -/
def windowToBoundary : WindowOperator ≃ₐ[ℂ] M4 :=
  Matrix.reindexAlgEquiv ℂ ℂ windowIndexEquiv

def boundaryWindowBranch (μ : Fin 4) : M4 :=
  windowToBoundary (windowBranch μ)

theorem boundaryWindowBranch_unitary (μ : Fin 4) :
    IsMatrixUnitary (boundaryWindowBranch μ) := by
  constructor
  · simpa [boundaryWindowBranch, windowToBoundary,
      Matrix.conjTranspose_reindex] using
      congrArg windowToBoundary (windowBranch_unitary μ).1
  · simpa [boundaryWindowBranch, windowToBoundary,
      Matrix.conjTranspose_reindex] using
      congrArg windowToBoundary (windowBranch_unitary μ).2

theorem boundaryWindowBranch_temporal :
    boundaryWindowBranch 0 = 1 := by
  simp [boundaryWindowBranch, windowToBoundary, windowBranch,
    leftAction, twoSided, pauli]

def windowPauliColumns : M4 :=
  fun a μ => vec (pauli μ) (windowIndexEquiv.symm a)

theorem windowPauliColumns_eq_explicit :
    windowPauliColumns =
      !![1, 0, 0, 1;
         0, 1, -Complex.I, 0;
         0, 1, Complex.I, 0;
         1, 0, 0, -1] := by
  ext a μ
  fin_cases a <;> fin_cases μ <;>
    norm_num [windowPauliColumns, windowIndexEquiv, vec, pauli, Matrix.one_apply]

private theorem windowPauliColumns_gram :
    windowPauliColumnsᴴ * windowPauliColumns = (2 : ℂ) • (1 : M4) := by
  rw [windowPauliColumns_eq_explicit]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_four, Complex.I_sq]

private theorem windowPauliColumns_gram_reverse :
    windowPauliColumns * windowPauliColumnsᴴ = (2 : ℂ) • (1 : M4) := by
  rw [windowPauliColumns_eq_explicit]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_four, Complex.I_sq]

def windowPauliScale : ℂ := (↑(Real.sqrt (2 : ℝ)) : ℂ)⁻¹

private theorem windowPauliScale_star_mul :
    star windowPauliScale * windowPauliScale = (2 : ℂ)⁻¹ := by
  have h : (↑(Real.sqrt (2 : ℝ)) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hstar : star (↑(Real.sqrt (2 : ℝ)) : ℂ) = ↑(Real.sqrt (2 : ℝ)) := by simp
  rw [windowPauliScale, star_inv₀, hstar, ← mul_inv_rev, ← pow_two, h]

private theorem windowPauliScale_mul_star :
    windowPauliScale * star windowPauliScale = (2 : ℂ)⁻¹ :=
  (mul_comm _ _).trans windowPauliScale_star_mul

/-- The unitary taking the ordered Pauli coordinates to the window
matrix-unit coordinates. The scale belongs to the change of basis. -/
def windowPauliFrame : M4 := windowPauliScale • windowPauliColumns

theorem windowPauliFrame_unitary : IsMatrixUnitary windowPauliFrame := by
  constructor
  · simp only [windowPauliFrame, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, windowPauliColumns_gram,
      ← mul_assoc, windowPauliScale_mul_star]
    norm_num
  · simp only [windowPauliFrame, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, windowPauliColumns_gram_reverse,
      ← mul_assoc, windowPauliScale_star_mul]
    norm_num

private theorem windowPauliFrame_conjugation (X : M4) :
    adjointAction windowPauliFrame X =
      (2 : ℂ)⁻¹ • (windowPauliColumns * X * windowPauliColumnsᴴ) := by
  simp only [adjointAction, windowPauliFrame, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, windowPauliScale_star_mul]

/-- Express a window operator in the ordered Pauli frame. -/
def boundaryInPauliCoordinates (X : M4) : M4 :=
  adjointAction windowPauliFrameᴴ X

theorem boundaryInPauliCoordinates_eq_half (X : M4) :
    boundaryInPauliCoordinates X =
      (2 : ℂ)⁻¹ • (windowPauliColumnsᴴ * X * windowPauliColumns) := by
  simp only [boundaryInPauliCoordinates, adjointAction, Matrix.conjTranspose_conjTranspose,
    windowPauliFrame, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, star_star, windowPauliScale_mul_star]

/-- The Part I line projector in window coordinates is the conjugate of
the corresponding diagonal coordinate projector in the Pauli frame. -/
theorem windowToBoundary_pauliLine (μ : Fin 4) :
    windowToBoundary (pauliLine μ) =
      adjointAction windowPauliFrame (boundaryMatrixUnit μ μ) := by
  rw [pauliLine, map_smul, windowPauliFrame_conjugation]
  congr 1
  ext a b
  have hcol (c : Fin 4) :
      (windowPauliColumns * boundaryMatrixUnit μ μ) a c =
        if c = μ then windowPauliColumns a μ else 0 := by
    by_cases hc : c = μ
    · subst c
      simp [boundaryMatrixUnit]
    · rw [ite_eq_right hc, boundaryMatrixUnit, Matrix.mul_single_apply_of_ne _ _ _ _ _ hc]
  change
    rawOuter (pauli μ) (pauli μ) (windowIndexEquiv.symm a) (windowIndexEquiv.symm b) =
      (windowPauliColumns * boundaryMatrixUnit μ μ * windowPauliColumnsᴴ) a b
  simp [Matrix.mul_apply, hcol, rawOuter, Matrix.vecMulVec_apply, windowPauliColumns,
    Matrix.conjTranspose_apply]

theorem boundaryInPauliCoordinates_pauliLine (μ : Fin 4) :
    boundaryInPauliCoordinates (windowToBoundary (pauliLine μ)) =
      boundaryMatrixUnit μ μ := by
  rw [windowToBoundary_pauliLine, boundaryInPauliCoordinates]
  exact congrFun (adjointAction_adjoint_inverse windowPauliFrame_unitary).1 _

/-- The coordinate projector onto the temporal Pauli label. -/
def rootedTemporalProjector : M4 :=
  Matrix.diagonal fun a : Fin 4 => if a = 0 then 1 else 0

/-- The coordinate projector onto the three non-temporal Pauli labels. -/
def rootedSpatialProjector : M4 :=
  Matrix.diagonal fun a : Fin 4 => if a = 0 then 0 else 1

/-- The `+1` eigenspace projector of a Pauli-Fourier character. -/
def pauliCharacterPlusProjector (s : Fin 4) : M4 :=
  Matrix.diagonal fun eta : Fin 4 =>
    if pauliFourierCharacter s eta = 1 then 1 else 0

theorem boundaryInPauliCoordinates_temporal :
    boundaryInPauliCoordinates (windowToBoundary (pauliLine 0)) =
      rootedTemporalProjector := by
  rw [boundaryInPauliCoordinates_pauliLine]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [boundaryMatrixUnit, rootedTemporalProjector, Matrix.single_apply,
      Matrix.diagonal_apply]

theorem rootedTemporalProjector_add_rootedSpatialProjector :
    rootedTemporalProjector + rootedSpatialProjector = 1 := by
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases ha : a = 0 <;> simp [rootedTemporalProjector, rootedSpatialProjector, ha]
  · simp [rootedTemporalProjector, rootedSpatialProjector, hab]

theorem boundaryInPauliCoordinates_spatial :
    boundaryInPauliCoordinates (1 - windowToBoundary (pauliLine 0)) =
      rootedSpatialProjector := by
  have h_one : boundaryInPauliCoordinates 1 = 1 := by
    simp [boundaryInPauliCoordinates, adjointAction, windowPauliFrame_unitary.1]
  have h_sub (X Y : M4) :
      boundaryInPauliCoordinates (X - Y) =
        boundaryInPauliCoordinates X - boundaryInPauliCoordinates Y := by
    simp only [boundaryInPauliCoordinates, adjointAction, Matrix.mul_sub, Matrix.sub_mul]
  rw [h_sub, h_one, boundaryInPauliCoordinates_temporal,
    ← rootedTemporalProjector_add_rootedSpatialProjector, add_sub_cancel_left]

theorem boundaryInPauliCoordinates_characterPlus (s : Fin 4) (hs : s ≠ 0) :
    boundaryInPauliCoordinates
      (windowToBoundary (pauliLine 0) + windowToBoundary (pauliLine s)) =
      pauliCharacterPlusProjector s := by
  have h_add (X Y : M4) :
      boundaryInPauliCoordinates (X + Y) =
        boundaryInPauliCoordinates X + boundaryInPauliCoordinates Y := by
    simp only [boundaryInPauliCoordinates, adjointAction, Matrix.mul_add, Matrix.add_mul]
  rw [h_add, boundaryInPauliCoordinates_pauliLine, boundaryInPauliCoordinates_pauliLine]
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [boundaryMatrixUnit, pauliCharacterPlusProjector, pauliFourierCharacter,
        Matrix.single_apply, Matrix.diagonal_apply]


end
end ChallengeIV
