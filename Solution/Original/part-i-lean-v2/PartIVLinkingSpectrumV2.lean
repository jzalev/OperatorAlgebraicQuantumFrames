module
public import PartIVStationaryLinkingV2
public import PartIVGeneralSectorQuadraticV2
@[expose] public section

/-! # The stationary linking quadratic and its sector spectra

The two Gram operators are built from the same six defect maps that generate
the linking algebra. A central projection of that algebra selects a sector
before the spatial compression and the scale-free spectral calculation.
-/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

def stationaryLinkingDefectSample (V : BoundaryMatrix)
    (a : StationaryProjectedSampleIndex) : BoundaryMatrix :=
  act (stationaryOrientedDefect V a.1) (standardBoundaryMatrixUnit a.2)

private theorem stationaryLinkingDefectSample_mem_images (V : BoundaryMatrix)
    (a : StationaryProjectedSampleIndex) :
    stationaryLinkingDefectSample V a ∈ defectImages (stationaryOrientedDefect V) :=
  ⟨a.1, standardBoundaryMatrixUnit a.2, rfl⟩

theorem stationaryLinkingGrams_mem (V : BoundaryMatrix) :
    let E := completeDefectBimodule (stationaryOrientedDefect V)
    rectangularLeftGram (stationaryLinkingDefectSample V) ∈ leftAlgebraSpace E ∧
      rectangularRightGram (stationaryLinkingDefectSample V) ∈ rightAlgebraSpace E := by
  intro E
  have sample_mem (a : StationaryProjectedSampleIndex) : stationaryLinkingDefectSample V a ∈ E :=
    defectSeed_le_completeDefectBimodule _ (Submodule.subset_span
      (stationaryLinkingDefectSample_mem_images V a))
  constructor
  · apply (leftAlgebraSpace E).sum_mem
    intro a _
    exact Submodule.subset_span ⟨_, sample_mem a, _, sample_mem a, rfl⟩
  · apply (rightAlgebraSpace E).sum_mem
    intro a _
    exact Submodule.subset_span ⟨_, sample_mem a, _, sample_mem a, rfl⟩

/-- The actual left and right Gram actions are self-adjoint commuting
superoperators and both preserve the entire stationary defect bimodule. -/
theorem stationaryLinkingGram_actions (V : BoundaryMatrix) :
    let L := rectangularLeftGram (stationaryLinkingDefectSample V)
    let R := rectangularRightGram (stationaryLinkingDefectSample V)
    let E := completeDefectBimodule (stationaryOrientedDefect V)
    (twoSided L 1).IsHermitian ∧ (twoSided 1 R).IsHermitian ∧
      Commute (twoSided L 1) (twoSided 1 R) ∧
      ∀ X ∈ E, act (twoSided L 1) X ∈ E ∧ act (twoSided 1 R) X ∈ E := by
  intro L R E
  have hL : Lᴴ = L := (rectangularLeftGram_posSemidef _).isHermitian
  have hR : Rᴴ = R := (rectangularRightGram_posSemidef _).isHermitian
  obtain ⟨hLmem, hRmem⟩ := stationaryLinkingGrams_mem V
  have hE := completeDefectBimodule_closed (stationaryOrientedDefect V)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (twoSided L 1)ᴴ = twoSided L 1
    rw [twoSided_adjoint, hL, Matrix.conjTranspose_one]
  · change (twoSided 1 R)ᴴ = twoSided 1 R
    rw [twoSided_adjoint, hR, Matrix.conjTranspose_one]
  · simp only [commute_iff_eq, twoSided_mul, mul_one, one_mul]
  · intro X hX
    simp only [act_twoSided, mul_one, one_mul]
    exact ⟨leftAlgebraSpace_smul_defect E hE hLmem hX,
      defect_smul_rightAlgebraSpace E hE hX hRmem⟩

def stationaryLinkingQuadratic (V : BoundaryMatrix) : DefectLinkMatrix :=
  rectangularLinkingQuadratic (stationaryLinkingDefectSample V)

theorem stationaryLinkingQuadratic_mem (V : BoundaryMatrix) :
    stationaryLinkingQuadratic V ∈ stationaryLinkedDefects V := by
  obtain ⟨hL, hR⟩ := stationaryLinkingGrams_mem V
  rw [stationaryLinkedDefects_eq_linking, stationaryLinkingQuadratic,
    rectangularLinkingQuadratic_eq_fromBlocks]
  exact ⟨_, 0, 0, _, hL, zero_mem _, zero_mem _, hR, by simp⟩

private theorem stationaryLinkingSectorSample_eq (V L R : BoundaryMatrix)
    (a : StationaryProjectedSampleIndex) :
    stationaryGeneralSectorDefectSample V (twoSided L R) a =
      L * stationaryLinkingDefectSample V a * R := by
  rw [← act_twoSided]
  ext i j
  change (((twoSided L R) * stationaryOrientedDefect V a.1) *ᵥ
    vec (standardBoundaryMatrixUnit a.2)) (i, j) =
      (twoSided L R *ᵥ vec (stationaryLinkingDefectSample V a)) (i, j)
  rw [stationaryLinkingDefectSample, vec_act, Matrix.mulVec_mulVec]

/-- A central orthogonal projection in the generated linking algebra
selects exactly the same quadratic as applying its two-sided corner to
each original defect sample. -/
theorem stationaryLinkingQuadratic_sector (V L R : BoundaryMatrix)
    (hL : Lᴴ = L) (hR : Rᴴ = R) (hLL : L * L = L)
    (hcentral : ∀ A ∈ stationaryLinkedDefects V,
      Commute (Matrix.fromBlocks L 0 0 R : DefectLinkMatrix) A) :
    let Z : DefectLinkMatrix := Matrix.fromBlocks L 0 0 R
    Z * stationaryLinkingQuadratic V * Z =
      rectangularLinkingQuadratic (stationaryGeneralSectorDefectSample V (twoSided L R)) := by
  intro Z
  let X := stationaryLinkingDefectSample V
  let Y := stationaryGeneralSectorDefectSample V (twoSided L R)
  have hmatch (a : StationaryProjectedSampleIndex) : L * X a = X a * R := by
    have hmem : rectangularLinkingGenerator (X a) ∈ stationaryLinkedDefects V := by
      apply NonUnitalStarAlgebra.mem_adjoin_of_mem ℂ
      exact ⟨X a, stationaryLinkingDefectSample_mem_images V a, rfl⟩
    have h := congrArg (fun M : DefectLinkMatrix => M.toBlocks₁₂) (hcentral _ hmem).eq
    simpa only [rectangularLinkingGenerator, Matrix.fromBlocks_multiply,
      Matrix.toBlocks_fromBlocks₁₂, Matrix.mul_zero, Matrix.zero_mul, zero_add, add_zero] using h
  have hleft (a : StationaryProjectedSampleIndex) : Y a = L * X a := by
    calc
      Y a = L * X a * R := stationaryLinkingSectorSample_eq V L R a
      _ = L * (X a * R) := mul_assoc L (X a) R
      _ = L * X a := by rw [← hmatch a, ← mul_assoc, hLL]
  have hright (a : StationaryProjectedSampleIndex) : Y a = X a * R :=
    (hleft a).trans (hmatch a)
  have hGL : rectangularLeftGram Y = L * rectangularLeftGram X * L := by
    simp only [rectangularLeftGram, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [hleft, Matrix.conjTranspose_mul, hL]
    simp only [mul_assoc]
  have hGR : rectangularRightGram Y = R * rectangularRightGram X * R := by
    simp only [rectangularRightGram, Matrix.mul_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [hright, Matrix.conjTranspose_mul, hR]
    simp only [mul_assoc]
  change Z * rectangularLinkingQuadratic X * Z = rectangularLinkingQuadratic Y
  rw [rectangularLinkingQuadratic_eq_fromBlocks, rectangularLinkingQuadratic_eq_fromBlocks]
  simp [Z, Matrix.fromBlocks_multiply, hGL, hGR]

/-- The sector quadratic used for the three spectral levels and generalized
Koide is the spatial compression of the two diagonal blocks of the same
central restriction of the generated linking quadratic. -/
theorem stationaryLinkingQuadratic_sector_spatial (V L R : BoundaryMatrix)
    (hL : Lᴴ = L) (hR : Rᴴ = R) (hLL : L * L = L)
    (hcentral : ∀ A ∈ stationaryLinkedDefects V,
      Commute (Matrix.fromBlocks L 0 0 R : DefectLinkMatrix) A) :
    let Z : DefectLinkMatrix := Matrix.fromBlocks L 0 0 R
    let K := Z * stationaryLinkingQuadratic V * Z
    stationaryGeneralSectorSpatialQuadratic V (twoSided L R) =
      stationarySpatialRestriction (K.toBlocks₁₁ + K.toBlocks₂₂) := by
  intro Z K
  have hK : K = rectangularLinkingQuadratic
      (stationaryGeneralSectorDefectSample V (twoSided L R)) :=
    stationaryLinkingQuadratic_sector V L R hL hR hLL hcentral
  rw [hK, rectangularLinkingQuadratic_eq_fromBlocks]
  simp only [stationaryGeneralSectorSpatialQuadratic, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.toBlocks_fromBlocks₂₂, rectangularLeftGram, rectangularRightGram,
    quadraticDefectMatrix, Finset.sum_add_distrib]
  rw [add_comm]

def stationaryGeneralSectorLevel (V : BoundaryMatrix) (P : BoundaryDefect) (g : Fin 3) : ℝ :=
  (stationaryGeneralSectorSpatialQuadratic_posSemidef V P).isHermitian.eigenvalues g

theorem stationaryGeneralSectorSpatialQuadratic_roots (V : BoundaryMatrix) (P : BoundaryDefect) :
    (stationaryGeneralSectorSpatialQuadratic V P).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ stationaryGeneralSectorLevel V P)
        (Finset.univ : Finset (Fin 3)).val :=
  (stationaryGeneralSectorSpatialQuadratic_posSemidef V P).isHermitian.roots_charpoly_eq_eigenvalues

def stationaryGeneralSectorKoidePolynomial (V : BoundaryMatrix) (P : BoundaryDefect) :
    Polynomial ℂ :=
  generalizedKoidePolynomialOfLevels (stationaryGeneralSectorLevel V P)

/-- The scale-free polynomial records the normalized fourth-root
amplitudes of the spatial quadratic with their full multiplicities. -/
theorem stationaryGeneralSectorKoidePolynomial_roots (V : BoundaryMatrix) (P : BoundaryDefect) :
    (stationaryGeneralSectorKoidePolynomial V P).roots =
      Multiset.map (fun g =>
        (normalizedAmplitude (massAmplitude ∘ stationaryGeneralSectorLevel V P) g : ℂ))
        (Finset.univ : Finset (Fin 3)).val :=
  generalizedKoidePolynomial_roots _







end
end BoundaryV2
