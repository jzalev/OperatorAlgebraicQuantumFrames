module
public import PartIVRevisedV2
public import PartIVBridgeV2
@[expose] public section

/-!
# Part IV · the realized image of the stationary one-parent family

The corrected Part-IV domain is the four-window family

`K_μ V K_μ†`

derived from one parent direction `V`.  Results established only for the old
one-sided tuple `V K_μ` do not determine this image.  This file begins the
image calculation again on the stationary family and supplies an explicit
unitary parent whose derived defect bimodule is the complete boundary matrix
algebra.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder

/-! ## An explicit stationary full-image parent -/

/-- A phase-twisted Fourier parent.  It is one element of the single-parent
`U(4)` domain, rather than four independently chosen child windows. -/
def stationaryFullParent : BoundaryMatrix :=
  !![(1 : ℂ) / 2, 1 / 2, 1 / 2, 1 / 2;
     1 / 2, Complex.I / 2, -1 / 2, -Complex.I / 2;
     1 / 2, -1 / 2, 1 / 2, -1 / 2;
     -Complex.I / 2, -1 / 2, Complex.I / 2, 1 / 2]

theorem stationaryFullParent_unitary :
    IsMatrixUnitary stationaryFullParent := by
  constructor <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [stationaryFullParent, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.one_apply, star_ofNat] <;>
    simp only [starRingEnd_apply, star_ofNat] <;>
    ring_nf <;>
    norm_num [pow_two, Complex.I_mul_I]

/-- The `x`-resolved child of the stationary witness, written once in
explicit parent boundary coordinates. -/
def stationaryFullChildX : BoundaryMatrix :=
  !![(1 : ℂ) / 2, -1 / 2, 1 / 2, -1 / 2;
     Complex.I / 2, 1 / 2, -Complex.I / 2, -1 / 2;
     1 / 2, 1 / 2, 1 / 2, 1 / 2;
     -1 / 2, -Complex.I / 2, 1 / 2, Complex.I / 2]

theorem stationaryFullParent_childX :
    stationaryBoundaryFourWindow stationaryFullParent 1 =
      stationaryFullChildX := by
  rw [stationaryBoundaryFourWindow,
    boundaryWindowBranch_eq_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [stationaryFullParent, stationaryFullChildX,
      boundaryWindowBranchExplicit, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_four, star_ofNat]

/-- The temporal--`x` plaquette of the four *stationary* restrictions is the
three-block diagonal unitary used by the finite ternary-generation lemma. -/
theorem stationaryFullParent_temporalX_plaquette :
    matrixPlaquette
        (stationaryBoundaryFourWindow stationaryFullParent 0)
        (stationaryBoundaryFourWindow stationaryFullParent 1) =
      Matrix.diagonal phaseParentIEigenvalue := by
  rw [stationaryBoundaryFourWindow_temporal,
    stationaryFullParent_childX]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [stationaryFullParent, stationaryFullChildX,
      matrixPlaquette, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul_apply_eq_sum, Matrix.diagonal,
      phaseParentIEigenvalue, Fin.sum_univ_four,
      star_ofNat] <;>
    simp only [starRingEnd_apply, star_ofNat] <;>
    ring_nf <;>
    norm_num [pow_succ, Complex.I_sq] <;>
    ring

/-- Every matrix unit joining distinct spectral blocks of the displayed
stationary plaquette already belongs to the linear defect seed. -/
theorem stationaryFullParent_offBlockMatrixUnit_mem_seed
    (i j : Fin 4) (hij : phaseParentBlock i ≠ phaseParentBlock j) :
    boundaryMatrixUnit i j ∈
      defectSeed (stationaryBoundaryDefect stationaryFullParent) := by
  let coefficient :=
    phaseParentIEigenvalue i * star (phaseParentIEigenvalue j) - 1
  have hcoefficient : coefficient ≠ 0 :=
    phaseParentI_offBlockCoefficient_ne_zero i j hij
  have hgenerator :
      act (stationaryBoundaryDefect stationaryFullParent (0, 1))
          (boundaryMatrixUnit i j) ∈
        defectSeed (stationaryBoundaryDefect stationaryFullParent) := by
    exact Submodule.subset_span ⟨(0, 1), boundaryMatrixUnit i j, rfl⟩
  have hscaled : coefficient • boundaryMatrixUnit i j ∈
      defectSeed (stationaryBoundaryDefect stationaryFullParent) := by
    change act
        (oneWindowDefect (stationaryBoundaryFourWindow stationaryFullParent)
          (0, 1)) (boundaryMatrixUnit i j) ∈
      defectSeed
        (oneWindowDefect (stationaryBoundaryFourWindow stationaryFullParent))
      at hgenerator
    rw [oneWindowDefect,
      actionNonclosure_apply, windowNonclosure, windowPlaquette,
      stationaryFullParent_temporalX_plaquette,
      adjointAction_diagonal_boundaryMatrixUnit] at hgenerator
    simpa [stationaryBoundaryDefect, coefficient, sub_smul] using hgenerator
  have hinv :=
    (defectSeed (stationaryBoundaryDefect stationaryFullParent)).smul_mem
      coefficient⁻¹ hscaled
  simpa only [smul_smul, inv_mul_cancel₀ hcoefficient, one_smul] using hinv

/-- The stationary one-parent image contains the full-square defect stratum.
This is a realization theorem for the corrected family `K_μ V K_μ†`. -/
theorem stationaryFullParent_completeDefectBimodule_eq_top :
    completeDefectBimodule
        (stationaryBoundaryDefect stationaryFullParent) = ⊤ := by
  exact ternaryHull_eq_top_of_phaseParentOffBlockMatrixUnits
    (defectSeed (stationaryBoundaryDefect stationaryFullParent))
    stationaryFullParent_offBlockMatrixUnit_mem_seed

/-- The full-square realization transfers along the same conjugation used
for the stationary defect and the marked projectors. -/
theorem stationaryPauliDefect_complete_eq_top (V : BoundaryMatrix)
    (hfull : completeDefectBimodule (stationaryBoundaryDefect V) = ⊤) :
    completeDefectBimodule (stationaryPauliDefect V) = ⊤ := by
  let transport : BoundaryMatrix →ₗ[ℂ] BoundaryMatrix :=
    { toFun := boundaryInPauliCoordinates
      map_add' := by
        intro X Y
        simp only [boundaryInPauliCoordinates, adjointAction, Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro a X
        simp only [RingHom.id_apply, boundaryInPauliCoordinates, adjointAction,
          Matrix.mul_smul, Matrix.smul_mul] }
  let D := completeDefectBimodule (stationaryPauliDefect V)
  have hseed : defectSeed (stationaryBoundaryDefect V) ≤ D.comap transport := by
    rw [defectSeed, Submodule.span_le]
    rintro Y ⟨p, X, rfl⟩
    change boundaryInPauliCoordinates (act (stationaryBoundaryDefect V p) X) ∈ D
    rw [← stationaryPauliDefect_intertwines]
    exact le_ternaryHull _ (Submodule.subset_span ⟨p, _, rfl⟩)
  have hmul (X Y : BoundaryMatrix) :
      boundaryInPauliCoordinates (X * Y) =
        boundaryInPauliCoordinates X * boundaryInPauliCoordinates Y :=
    adjointAction_mul_of_unitary _ X Y (isMatrixUnitary_adjoint windowPauliFrame_unitary)
  have hstar (Y : BoundaryMatrix) :
      boundaryInPauliCoordinates Yᴴ = (boundaryInPauliCoordinates Y)ᴴ := by
    simp only [boundaryInPauliCoordinates, adjointAction, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
  have hclosed : IsTernaryClosed (D.comap transport) := by
    intro X Y Z hX hY hZ
    change boundaryInPauliCoordinates (X * Yᴴ * Z) ∈ D
    rw [hmul, hmul, hstar]
    exact completeDefectBimodule_closed _ hX hY hZ
  have hall : completeDefectBimodule (stationaryBoundaryDefect V) ≤ D.comap transport :=
    ternaryHull_minimal _ _ hseed hclosed
  rw [hfull] at hall
  apply top_unique
  intro X _
  have hX := hall (Submodule.mem_top (x := adjointAction windowPauliFrame X))
  change adjointAction windowPauliFrameᴴ (adjointAction windowPauliFrame X) ∈ D at hX
  have hcancel : adjointAction windowPauliFrameᴴ (adjointAction windowPauliFrame X) = X :=
    congrFun (adjointAction_adjoint_inverse windowPauliFrame_unitary).1 X
  rw [hcancel] at hX
  exact hX

/-- Projection of the realized full stationary bimodule gives exactly the
rooted rank-`(3,2)` rectangular corner. -/
theorem stationaryFullParent_projectedCompleteDefectCorner
    (s : Fin 4) :
    projectedCompleteDefectCorner
        (stationaryPauliDefect stationaryFullParent) s =
      rootedRank32Corner s := by
  rw [projectedCompleteDefectCorner,
    stationaryPauliDefect_complete_eq_top _
      stationaryFullParent_completeDefectBimodule_eq_top,
    Submodule.map_top, rootedRank32CornerMap_range]

/-- The complete rank-`(3,2)` marked corner is therefore realized by an
actual stationary parent for every nontrivial Pauli character. -/
theorem stationary_rank32_corner_occurs_in_parent_ensemble
    (s : Fin 4) (hs : s ≠ 0) :
    ∃ V : BoundaryMatrix,
      IsMatrixUnitary V ∧
      projectedCompleteDefectCorner (stationaryPauliDefect V) s =
        rootedRank32Corner s ∧
      Module.finrank ℂ (rootedRank32Corner s) = 6 := by
  exact ⟨stationaryFullParent, stationaryFullParent_unitary,
    stationaryFullParent_projectedCompleteDefectCorner s,
    rootedRank32Corner_finrank s hs⟩








end
end BoundaryV2
