module
public import PartIVStationaryImageV2
@[expose] public section

/-!
# Part IV: the actual stationary projected quadratic

This module forms the six plaquettes of the corrected stationary family
`K_mu V K_mu^dagger`, projects every defect sample into the rooted marked
corner before multiplication, and only then forms its left and right Gram
operators.  The explicit parent below is a realization witness, not a claim
that its numerical spectrum is universal over all parent directions.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000
open scoped BigOperators Matrix ComplexOrder

abbrev StationaryProjectedSampleIndex := Fin 6 × (Fin 4 × Fin 4)

/-- The plaquette derived from the one stationary parent direction at the
`n`-th oriented pair. -/
def stationaryParentPlaquette (V : BoundaryMatrix) (n : Fin 6) :
    BoundaryMatrix :=
  matrixPlaquette
    (stationaryBoundaryFourWindow V (orientedPlaquetteEquiv n).1.1)
    (stationaryBoundaryFourWindow V (orientedPlaquetteEquiv n).1.2)

/-- The same plaquette in the Pauli frame of the sector projectors. -/
def stationaryPauliParentPlaquette (V : BoundaryMatrix) (n : Fin 6) :
    BoundaryMatrix :=
  matrixPlaquette
    (stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.1)
    (stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.2)

theorem stationaryPauliParentPlaquette_eq
    (V : BoundaryMatrix) (n : Fin 6) :
    stationaryPauliParentPlaquette V n =
      boundaryInPauliCoordinates (stationaryParentPlaquette V n) :=
  matrixPlaquette_simultaneousFrameGauge windowPauliFrameᴴ _ _
    (isMatrixUnitary_adjoint windowPauliFrame_unitary)

/-- Project one actual stationary defect sample before forming a quadratic. -/
def stationaryProjectedDefectSample
    (V : BoundaryMatrix) (s : Fin 4)
    (a : StationaryProjectedSampleIndex) : BoundaryMatrix :=
  rootedRank32CornerMap s
    (onePlaquetteDifference (stationaryPauliParentPlaquette V a.1)
      (standardBoundaryMatrixUnit a.2))

theorem stationaryProjectedDefectSample_is_actual
    (V : BoundaryMatrix) (s : Fin 4)
    (a : StationaryProjectedSampleIndex) :
    stationaryProjectedDefectSample V s a =
      rootedRank32CornerMap s
        (oneWindowDefectSample (stationaryPauliFourWindow V)
          (orientedPlaquetteEquiv a.1, a.2)) := by
  rw [stationaryProjectedDefectSample, stationaryPauliParentPlaquette,
    oneWindowDefectSample, oneWindowDefectSampleInBasis,
    onePlaquetteDifference, windowNonclosure, windowPlaquette]

def stationaryProjectedLeftGram
    (V : BoundaryMatrix) (s : Fin 4) : BoundaryMatrix :=
  ∑ a, stationaryProjectedDefectSample V s a *
    (stationaryProjectedDefectSample V s a)ᴴ

def stationaryProjectedRightGram
    (V : BoundaryMatrix) (s : Fin 4) : BoundaryMatrix :=
  ∑ a, (stationaryProjectedDefectSample V s a)ᴴ *
    stationaryProjectedDefectSample V s a

theorem stationaryProjectedLeftGram_eq_plaquetteSum
    (V : BoundaryMatrix) (s : Fin 4) :
    stationaryProjectedLeftGram V s =
      ∑ n : Fin 6,
        projectedOnePlaquetteLeftGram rootedSpatialProjector
          (pauliCharacterPlusProjector s)
          (stationaryPauliParentPlaquette V n) := by
  classical
  rw [stationaryProjectedLeftGram, ← Finset.univ_product_univ,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n _
  rw [projectedOnePlaquetteLeftGram, ← Finset.univ_product_univ,
    Finset.sum_product]
  rfl

theorem stationaryProjectedRightGram_eq_plaquetteSum
    (V : BoundaryMatrix) (s : Fin 4) :
    stationaryProjectedRightGram V s =
      ∑ n : Fin 6,
        projectedOnePlaquetteRightGram rootedSpatialProjector
          (pauliCharacterPlusProjector s)
          (stationaryPauliParentPlaquette V n) := by
  classical
  rw [stationaryProjectedRightGram, ← Finset.univ_product_univ,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro n _
  rw [projectedOnePlaquetteRightGram, ← Finset.univ_product_univ,
    Finset.sum_product]
  rfl

/-- The six plaquettes forced by `stationaryFullParent` and the four fixed
Pauli restrictions.  They are outputs of one parent, not six inputs. -/
def stationaryFullPlaquetteExplicit : Fin 6 → BoundaryMatrix :=
  ![
    !![1, 0, 0, 0;
       0, Complex.I, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, -Complex.I],
    !![(1 : ℂ) / 2, 1 / 2, -Complex.I / 2, 1 / 2;
       Complex.I / 2, Complex.I / 2, -1 / 2, -Complex.I / 2;
       -Complex.I / 2, Complex.I / 2, 1 / 2, -Complex.I / 2;
       Complex.I / 2, -Complex.I / 2, 1 / 2, -Complex.I / 2],
    !![(1 : ℂ) / 2, Complex.I / 2, -Complex.I / 2, -Complex.I / 2;
       -Complex.I / 2, 1 / 2, 1 / 2, 1 / 2;
       -Complex.I / 2, -1 / 2, 1 / 2, -1 / 2;
       -Complex.I / 2, -1 / 2, -1 / 2, 1 / 2],
    !![(1 : ℂ) / 2, -1 / 2, -Complex.I / 2, -1 / 2;
       -1 / 2, 1 / 2, -Complex.I / 2, -1 / 2;
       -Complex.I / 2, -Complex.I / 2, 1 / 2, Complex.I / 2;
       1 / 2, 1 / 2, -Complex.I / 2, 1 / 2],
    !![(1 : ℂ) / 2, -Complex.I / 2, -Complex.I / 2, Complex.I / 2;
       1 / 2, -Complex.I / 2, Complex.I / 2, -Complex.I / 2;
       -Complex.I / 2, 1 / 2, 1 / 2, 1 / 2;
       -1 / 2, -Complex.I / 2, Complex.I / 2, Complex.I / 2],
    !![1, 0, 0, 0;
       0, -Complex.I, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, Complex.I]
  ]

theorem stationaryFullParent_plaquette_eq_explicit (n : Fin 6) :
    stationaryParentPlaquette stationaryFullParent n =
      stationaryFullPlaquetteExplicit n := by
  fin_cases n <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [stationaryParentPlaquette, stationaryBoundaryFourWindow,
      boundaryWindowBranch_eq_explicit, boundaryWindowBranchExplicit,
      orientedPlaquetteEquiv, orientedPlaquetteOfFin,
      stationaryFullParent, stationaryFullPlaquetteExplicit,
      matrixPlaquette, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_four, star_ofNat] <;>
    simp only [starRingEnd_apply, star_ofNat] <;>
    ring_nf <;>
    norm_num [pow_two, Complex.I_sq, Complex.I_mul_I] <;>
    ring

/-- The full-square witness plaquettes after the Pauli change of basis. -/
def stationaryFullPauliPlaquetteExplicit : Fin 6 → BoundaryMatrix :=
  ![
    (2 : ℂ)⁻¹ • !![1 - Complex.I, 0, 0, 1 + Complex.I;
       0, 1 + Complex.I, 1 + Complex.I, 0;
       0, -1 - Complex.I, 1 + Complex.I, 0;
       1 + Complex.I, 0, 0, 1 - Complex.I],
    (2 : ℂ)⁻¹ • !![1, 1 - Complex.I, 0, Complex.I;
       -Complex.I, Complex.I, 1, Complex.I;
       -1, -Complex.I, 1, -1;
       1, 0, 1 - Complex.I, -Complex.I],
    (2 : ℂ)⁻¹ • !![1 - Complex.I, -1, 1, 0;
       -Complex.I, 1, Complex.I, -Complex.I;
       Complex.I, Complex.I, 1, -Complex.I;
       0, 1, 1, 1 + Complex.I],
    (2 : ℂ)⁻¹ • !![1, -Complex.I, 1, 1;
       -1, 1 - Complex.I, 0, -Complex.I;
       -Complex.I, 0, 1 + Complex.I, -1;
       -1, -1, Complex.I, 1],
    (2 : ℂ)⁻¹ • !![Complex.I, -Complex.I, -1, -Complex.I;
       1 - Complex.I, 1, -1, 0;
       0, -Complex.I, -Complex.I, -1 + Complex.I;
       1, -Complex.I, 1, 1],
    (2 : ℂ)⁻¹ • !![1 + Complex.I, 0, 0, 1 - Complex.I;
       0, 1 - Complex.I, -1 + Complex.I, 0;
       0, 1 - Complex.I, 1 - Complex.I, 0;
       1 - Complex.I, 0, 0, 1 + Complex.I]
  ]

theorem stationaryFullPauliParentPlaquette_eq_explicit (n : Fin 6) :
    stationaryPauliParentPlaquette stationaryFullParent n =
      stationaryFullPauliPlaquetteExplicit n := by
  rw [stationaryPauliParentPlaquette_eq, stationaryFullParent_plaquette_eq_explicit,
    boundaryInPauliCoordinates_eq_half, windowPauliColumns_eq_explicit]
  fin_cases n <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [stationaryFullPlaquetteExplicit, stationaryFullPauliPlaquetteExplicit,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Fin.sum_univ_four] <;>
    ring_nf <;>
    norm_num [pow_two, Complex.I_sq] <;>
    ring

def stationaryFullProjectedLeftExpected (s : Fin 4) : BoundaryMatrix :=
  match s with
  | 0 => 0
  | 1 =>
      (2 : ℂ)⁻¹ • !![0, 0, 0, 0;
         0, 37, 2 - 5 * Complex.I, -1 + Complex.I;
         0, 2 + 5 * Complex.I, 41, 0;
         0, -1 - Complex.I, 0, 41]
  | 2 =>
      (2 : ℂ)⁻¹ • !![0, 0, 0, 0;
         0, 41, -5 * Complex.I, 2 * Complex.I;
         0, 5 * Complex.I, 37, -1 + Complex.I;
         0, -2 * Complex.I, -1 - Complex.I, 41]
  | 3 =>
      (2 : ℂ)⁻¹ • !![0, 0, 0, 0;
         0, 44, -10 * Complex.I, 1 + Complex.I;
         0, 10 * Complex.I, 44, -1 + Complex.I;
         0, 1 - Complex.I, -1 - Complex.I, 34]

def stationaryFullProjectedRightExpected (s : Fin 4) : BoundaryMatrix :=
  match s with
  | 0 => 0
  | 1 =>
      (2 : ℂ)⁻¹ • !![63, 1, 0, 0;
         1, 56, 0, 0;
         0, 0, 0, 0;
         0, 0, 0, 0]
  | 2 =>
      (2 : ℂ)⁻¹ • !![63, 0, -2 + Complex.I, 0;
         0, 0, 0, 0;
         -2 - Complex.I, 0, 56, 0;
         0, 0, 0, 0]
  | 3 =>
      (2 : ℂ)⁻¹ • !![63, 0, 0, -10 + Complex.I;
         0, 0, 0, 0;
         0, 0, 0, 0;
         -10 - Complex.I, 0, 0, 59]

theorem stationaryFullProjectedLeftGram_exact
    (s : Fin 4) (hs : s ≠ 0) :
    stationaryProjectedLeftGram stationaryFullParent s =
      stationaryFullProjectedLeftExpected s := by
  rw [stationaryProjectedLeftGram_eq_plaquetteSum]
  simp_rw [stationaryFullPauliParentPlaquette_eq_explicit]
  simp_rw [projectedOnePlaquetteLeftGram_formula
    rootedSpatialProjector (pauliCharacterPlusProjector s) _
    rootedSpatialProjector_selfadjoint
    (pauliCharacterPlusProjector_selfadjoint s)]
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rootedSpatialProjector, pauliCharacterPlusProjector,
        pauliFourierCharacter, stationaryFullPauliPlaquetteExplicit,
        stationaryFullProjectedLeftExpected, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal,
        Matrix.smul_apply, Fin.sum_univ_four, Fin.sum_univ_six,
        star_ofNat] <;>
      simp only [starRingEnd_apply, star_ofNat] <;>
      ring_nf <;>
      norm_num [pow_two, Complex.I_sq, Complex.I_mul_I] <;>
      ring

theorem stationaryFullProjectedRightGram_exact
    (s : Fin 4) (hs : s ≠ 0) :
    stationaryProjectedRightGram stationaryFullParent s =
      stationaryFullProjectedRightExpected s := by
  rw [stationaryProjectedRightGram_eq_plaquetteSum]
  simp_rw [stationaryFullPauliParentPlaquette_eq_explicit]
  simp_rw [projectedOnePlaquetteRightGram_formula
    rootedSpatialProjector (pauliCharacterPlusProjector s) _
    rootedSpatialProjector_selfadjoint
    (pauliCharacterPlusProjector_selfadjoint s)]
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [rootedSpatialProjector, pauliCharacterPlusProjector,
        pauliFourierCharacter, stationaryFullPauliPlaquetteExplicit,
        stationaryFullProjectedRightExpected, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal,
        Matrix.smul_apply, Fin.sum_univ_four, Fin.sum_univ_six,
        star_ofNat] <;>
      simp only [starRingEnd_apply, star_ofNat] <;>
      ring_nf <;>
      norm_num [pow_two, Complex.I_sq, Complex.I_mul_I] <;>
      ring







end
end BoundaryV2
