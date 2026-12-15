module
public import PartIVReceivingBimoduleV2
public import PartIVSectorResponseV2
@[expose] public section

/-!
# IV.5(iv) · Ordered and defect quadratics for a general sector action

The Hilbert–Schmidt matrix-unit sum is invariant under a unitary change of
input to the entire sector action. The supplied sector action can be any
superoperator on the window.
-/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2000
open scoped BigOperators Matrix ComplexOrder

section MatrixUnitGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
private theorem vec_matrixUnit (a : ι × ι) :
    vec (E a.1 a.2) = Pi.single a (1 : ℂ) := by
  funext b
  rcases a with ⟨i, j⟩
  rcases b with ⟨k, l⟩
  simp only [vec, E, Matrix.single_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hik : i = k
  · subst k
    by_cases hjl : j = l
    · subst l
      rfl
    · simp [hjl, Ne.symm hjl]
  · simp [hik, Ne.symm hik]

private theorem matrixUnit_action_entry (S : Superoperator ι) (a : ι × ι) (i j : ι) :
    act S (E a.1 a.2) i j = S (i, j) a := by
  simp [act, vec_matrixUnit, Matrix.mulVec_single]

/-- The left Gram contracts the column coordinates of the output. -/
theorem matrixUnit_leftGram_eq (S : Superoperator ι) (i j : ι) :
    (∑ a : ι × ι, act S (E a.1 a.2) * (act S (E a.1 a.2))ᴴ) i j =
      ∑ b : ι, (S * Sᴴ) (i, b) (j, b) := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matrixUnit_action_entry]
  exact Finset.sum_comm

/-- The right Gram contracts the row coordinates of the output. -/
theorem matrixUnit_rightGram_eq (S : Superoperator ι) (i j : ι) :
    (∑ a : ι × ι, (act S (E a.1 a.2))ᴴ * act S (E a.1 a.2)) i j =
      ∑ b : ι, (S * Sᴴ) (b, j) (b, i) := by
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    matrixUnit_action_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

/-- Both Gram operators are unchanged by a unitary change of the input
matrix-unit basis, even when the output sector map is arbitrary. -/
theorem matrixUnit_quadratic_comp_unitary
    (S U : Superoperator ι) (hU : IsMatrixUnitary U) :
    quadraticDefectMatrix (fun a : ι × ι => act (S * U) (E a.1 a.2)) =
      quadraticDefectMatrix (fun a : ι × ι => act S (E a.1 a.2)) := by
  have hcov : (S * U) * (S * U)ᴴ = S * Sᴴ := by
    calc
      _ = S * (U * Uᴴ) * Sᴴ := by simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = _ := by rw [hU.2, mul_one]
  simp only [quadraticDefectMatrix, Finset.sum_add_distrib]
  ext i j
  simp only [Matrix.add_apply, matrixUnit_leftGram_eq, matrixUnit_rightGram_eq, hcov]

end MatrixUnitGram

private theorem generalSector_act_mul (S T : BoundaryDefect) (X : BoundaryMatrix) :
    act (S * T) X = act S (act T X) := by
  ext a b
  change ((S * T) *ᵥ vec X) (a, b) = (S *ᵥ vec (act T X)) (a, b)
  rw [vec_act, Matrix.mulVec_mulVec]

private theorem generalSector_act_sub (S T : BoundaryDefect) (X : BoundaryMatrix) :
    act (S - T) X = act S X - act T X := by
  ext a b
  simp [act, Matrix.sub_mulVec]

private theorem generalSector_act_one (X : BoundaryMatrix) : act 1 X = X := by
  ext a b
  simp [act, vec]

/-- IV.3(iii)'s plaquette-defect sample in a supplied sector. -/
def stationaryGeneralSectorDefectSample (V : BoundaryMatrix) (P : BoundaryDefect)
    (a : StationaryProjectedSampleIndex) : BoundaryMatrix :=
  act (P * stationaryOrientedDefect V a.1) (standardBoundaryMatrixUnit a.2)

/-- IV.3(vii)'s two orders applied to the same matrix unit and then projected
by the supplied sector action. The two child windows use one stationary parent. -/
def stationaryGeneralSectorOrderedSample (V : BoundaryMatrix) (P : BoundaryDefect)
    (a : StationaryProjectedSampleIndex) : BoundaryMatrix :=
  let U := stationaryPauliFourWindow V (orientedPlaquetteEquiv a.1).1.1
  let W := stationaryPauliFourWindow V (orientedPlaquetteEquiv a.1).1.2
  act (P * (barredUnitary (U * W) - barredUnitary (W * U))) (standardBoundaryMatrixUnit a.2)

theorem stationaryGeneralSectorDefectSample_apply (V : BoundaryMatrix) (P : BoundaryDefect)
    (a : StationaryProjectedSampleIndex) :
    stationaryGeneralSectorDefectSample V P a =
      act P (onePlaquetteDifference (stationaryPauliParentPlaquette V a.1)
        (standardBoundaryMatrixUnit a.2)) := by
  simp only [stationaryGeneralSectorDefectSample, stationaryOrientedDefect, generalSector_act_mul,
    generalSector_act_sub, barredUnitary_apply, generalSector_act_one, onePlaquetteDifference]

theorem stationaryGeneralSectorOrderedSample_apply (V : BoundaryMatrix) (P : BoundaryDefect)
    (a : StationaryProjectedSampleIndex) :
    let U := stationaryPauliFourWindow V (orientedPlaquetteEquiv a.1).1.1
    let W := stationaryPauliFourWindow V (orientedPlaquetteEquiv a.1).1.2
    stationaryGeneralSectorOrderedSample V P a =
      act P (adjointAction (U * W) (standardBoundaryMatrixUnit a.2) -
        adjointAction (W * U) (standardBoundaryMatrixUnit a.2)) := by
  simp only [stationaryGeneralSectorOrderedSample, generalSector_act_mul,
    generalSector_act_sub, barredUnitary_apply]

theorem stationaryGeneralSectorOrderedSample_from_refinement (F : WindowUnitaryFamily)
    (k : ℕ) (j : Word k) (P : BoundaryDefect) (a : StationaryProjectedSampleIndex) :
    let U := boundaryInPauliCoordinates (windowToBoundary
      (frameWindowAlignment (stationaryRefinementFrames F) (k+1)
        (j, (orientedPlaquetteEquiv a.1).1.1)))
    let W := boundaryInPauliCoordinates (windowToBoundary
      (frameWindowAlignment (stationaryRefinementFrames F) (k+1)
        (j, (orientedPlaquetteEquiv a.1).1.2)))
    stationaryGeneralSectorOrderedSample (windowToBoundary (F.value k j)) P a =
      act P (adjointAction (U * W) (standardBoundaryMatrixUnit a.2) -
        adjointAction (W * U) (standardBoundaryMatrixUnit a.2)) := by
  simp only [stationaryGeneralSectorOrderedSample_apply, recoveredPauliWindow_next]

private theorem generalSector_stationaryChild_unitary
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (mu : Fin 4) :
    IsMatrixUnitary (stationaryPauliFourWindow V mu) := by
  simp only [stationaryPauliFourWindow, simultaneousFrameGauge, adjointAction,
    Matrix.conjTranspose_conjTranspose]
  exact isMatrixUnitary_mul
    (isMatrixUnitary_mul (isMatrixUnitary_adjoint windowPauliFrame_unitary)
      (stationaryBoundaryFourWindow_unitary V hV mu)) windowPauliFrame_unitary

/-- At each actual plaquette the ordered difference is the defect composed
on the right with the reversed barred order. -/
theorem stationaryGeneralSectorOrdered_eq_defect_comp
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (P : BoundaryDefect) (n : Fin 6) :
    let U := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.1
    let W := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.2
    P * (barredUnitary (U * W) - barredUnitary (W * U)) =
      (P * stationaryOrientedDefect V n) * barredUnitary (W * U) := by
  intro U W
  have hWU := isMatrixUnitary_mul
    (generalSector_stationaryChild_unitary V hV (orientedPlaquetteEquiv n).1.2)
    (generalSector_stationaryChild_unitary V hV (orientedPlaquetteEquiv n).1.1)
  have hproduct : matrixPlaquette U W * (W * U) = U * W := by
    rw [plaquette_eq_orderedFrameRelative, mul_assoc, hWU.1, mul_one]
  change P * (barredUnitary (U * W) - barredUnitary (W * U)) =
    (P * (barredUnitary (matrixPlaquette U W) - 1)) * barredUnitary (W * U)
  rw [mul_assoc P, sub_mul, one_mul, barredUnitary_mul (matrixPlaquette U W) (W * U), hproduct]

set_option maxHeartbeats 1100000 in
/-- Equality before spatial compression, summing over all six oriented
plaquettes and all sixteen matrix units. -/
theorem stationaryGeneralSectorOrderedQuadratic_eq_defect
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (P : BoundaryDefect) :
    quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P) =
      quadraticDefectMatrix (stationaryGeneralSectorDefectSample V P) := by
  simp only [quadraticDefectMatrix, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro n _
  let U := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.1
  let W := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.2
  have hWU := isMatrixUnitary_mul
    (generalSector_stationaryChild_unitary V hV (orientedPlaquetteEquiv n).1.2)
    (generalSector_stationaryChild_unitary V hV (orientedPlaquetteEquiv n).1.1)
  have hproof := matrixUnit_quadratic_comp_unitary
    (P * stationaryOrientedDefect V n) (barredUnitary (W * U)) (barredUnitary_unitary hWU)
  rw [← stationaryGeneralSectorOrdered_eq_defect_comp V hV P n] at hproof
  simpa only [quadraticDefectMatrix, Fintype.sum_prod_type, stationaryGeneralSectorOrderedSample,
    stationaryGeneralSectorDefectSample, standardBoundaryMatrixUnit, E] using hproof

def stationaryGeneralSectorSpatialQuadratic (V : BoundaryMatrix) (P : BoundaryDefect) :
    Operator (Fin 3) :=
  stationarySpatialRestriction (quadraticDefectMatrix (stationaryGeneralSectorDefectSample V P))

theorem stationaryGeneralSectorSpatialQuadratic_posSemidef
    (V : BoundaryMatrix) (P : BoundaryDefect) :
    (stationaryGeneralSectorSpatialQuadratic V P).PosSemidef :=
  (quadraticDefectMatrix_posSemidef (stationaryGeneralSectorDefectSample V P)).submatrix Fin.succ

theorem stationaryGeneralSectorOrderedSpatialQuadratic_eq_defect
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (P : BoundaryDefect) :
    stationarySpatialRestriction (quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P)) =
      stationaryGeneralSectorSpatialQuadratic V P :=
  congrArg stationarySpatialRestriction (stationaryGeneralSectorOrderedQuadratic_eq_defect V hV P)

/-- For the actual recurrence, the parent unitarity used in the quadratic
identity comes from the supplied direction in the stationary family. -/
theorem stationaryGeneralSectorOrderedSpatialQuadratic_from_refinement
    (F : WindowUnitaryFamily) (k : ℕ) (j : Word k) (P : BoundaryDefect) :
    let V := windowToBoundary (F.value k j)
    stationarySpatialRestriction (quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P)) =
      stationaryGeneralSectorSpatialQuadratic V P := by
  intro V
  have units := F.unitary k j
  have hV : IsMatrixUnitary V := by
    constructor
    · simpa [V, windowToBoundary, Matrix.conjTranspose_reindex] using
        congrArg windowToBoundary units.1
    · simpa [V, windowToBoundary, Matrix.conjTranspose_reindex] using
        congrArg windowToBoundary units.2
  exact stationaryGeneralSectorOrderedSpatialQuadratic_eq_defect V hV P

def stationaryGeneralSectorRestMomentum (V : BoundaryMatrix) (P : BoundaryDefect) :
    Operator (Fin 3) :=
  spectralRestMomentum _ (stationaryGeneralSectorSpatialQuadratic_posSemidef V P)

/-- The spectral definition is the positive-semidefinite square root of the
spatial quadratic, without a mass scale or a choice of signs. -/
theorem stationaryGeneralSectorRestMomentum_posSemidef (V : BoundaryMatrix) (P : BoundaryDefect) :
    (stationaryGeneralSectorRestMomentum V P).PosSemidef := by
  let hA := stationaryGeneralSectorSpatialQuadratic_posSemidef V P
  let U : Operator (Fin 3) := hA.isHermitian.eigenvectorUnitary
  let D : Operator (Fin 3) :=
    Matrix.diagonal (fun a => (Real.sqrt (hA.isHermitian.eigenvalues a) : ℂ))
  have hD : D.PosSemidef := Matrix.posSemidef_diagonal_iff.mpr fun a =>
    Complex.zero_le_real.mpr (Real.sqrt_nonneg (hA.isHermitian.eigenvalues a))
  unfold stationaryGeneralSectorRestMomentum spectralRestMomentum adjointAction
  exact hD.mul_mul_conjTranspose_same U

theorem stationaryGeneralSectorRestMomentum_eq_sum (V : BoundaryMatrix) (P : BoundaryDefect) :
    let hA := (stationaryGeneralSectorSpatialQuadratic_posSemidef V P).isHermitian
    stationaryGeneralSectorRestMomentum V P =
      ∑ lambda ∈ Finset.univ.image hA.eigenvalues,
        (Real.sqrt lambda : ℂ) • hermitianSpectralProjector hA lambda :=
  spectralRestMomentum_eq_sum _ _

theorem stationaryGeneralSectorRestMomentum_sq_ordered
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (P : BoundaryDefect) :
    stationaryGeneralSectorRestMomentum V P * stationaryGeneralSectorRestMomentum V P =
      stationarySpatialRestriction (quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P)) := by
  rw [stationaryGeneralSectorOrderedSpatialQuadratic_eq_defect V hV P]
  exact spectralRestMomentum_sq _ _

private theorem spectralRestMomentum_congr_of_eq {A B : Operator (Fin 3)}
    (h : A = B) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    spectralRestMomentum A hA = spectralRestMomentum B hB := by
  subst B
  rfl

/-- Taking the positive spectral square root of the ordered spatial sum
gives exactly the rest-momentum operator of the defect spatial sum. -/
theorem stationaryGeneralSectorOrderedRestMomentum_eq_defect
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (P : BoundaryDefect) :
    let A := stationarySpatialRestriction
      (quadraticDefectMatrix (stationaryGeneralSectorOrderedSample V P))
    let hA : A.PosSemidef :=
      (quadraticDefectMatrix_posSemidef (stationaryGeneralSectorOrderedSample V P)).submatrix Fin.succ
    spectralRestMomentum A hA = stationaryGeneralSectorRestMomentum V P := by
  intro A hA
  exact spectralRestMomentum_congr_of_eq
    (stationaryGeneralSectorOrderedSpatialQuadratic_eq_defect V hV P) hA
    (stationaryGeneralSectorSpatialQuadratic_posSemidef V P)












end
end BoundaryV2
