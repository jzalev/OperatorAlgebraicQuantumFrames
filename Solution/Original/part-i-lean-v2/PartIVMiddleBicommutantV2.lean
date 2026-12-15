module
public import PartIVMiddleSectorsV2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basis
@[expose] public section

/-! # The forced two-scalar plaquette algebra in the stationary middle case -/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder Pointwise

def boundaryMatrixUnit' (i j : Fin 4) : BoundaryMatrix :=
  Matrix.single i j 1

theorem diagonal_sandwich_matrixUnit (d : Fin 4 → ℂ) (i j : Fin 4) :
    Matrix.diagonal d * boundaryMatrixUnit' i j * Matrix.diagonal d =
      (d i * d j) • boundaryMatrixUnit' i j := by
  ext a b
  by_cases hai : a = i
  · subst a
    by_cases hbj : b = j
    · subst b
      simp [boundaryMatrixUnit', Matrix.single]
    · simp [boundaryMatrixUnit', Matrix.single, Ne.symm hbj]
  · simp [boundaryMatrixUnit', Matrix.single, Ne.symm hai]

theorem matrixUnit_mem_projectionBlockDiagonal_diagonal
    (d : Fin 4 → ℂ) (i j : Fin 4)
    (hi : d i = d j) (hdi : d i = 0 ∨ d i = 1) :
    boundaryMatrixUnit' i j ∈ projectionBlockDiagonal (Matrix.diagonal d) := by
  change Matrix.diagonal d * boundaryMatrixUnit' i j * Matrix.diagonal d +
      (1 - Matrix.diagonal d) * boundaryMatrixUnit' i j *
        (1 - Matrix.diagonal d) = boundaryMatrixUnit' i j
  have hQ : 1 - Matrix.diagonal d =
      Matrix.diagonal (fun a => 1 - d a) := by
    ext a b
    by_cases hab : a = b <;>
      simp [Matrix.diagonal, hab]
  rw [diagonal_sandwich_matrixUnit,
    hQ, diagonal_sandwich_matrixUnit]
  rw [← hi]
  rcases hdi with hdi | hdi <;>
    simp [hdi]

theorem offDiagonal_entry_eq_zero_of_commute_diagonalUnit
    (Y : BoundaryMatrix) (i j : Fin 4) (hij : i ≠ j)
    (hcomm : Commute Y (boundaryMatrixUnit' j j)) : Y i j = 0 := by
  exact Matrix.col_eq_zero_of_commute_single hcomm.symm hij

theorem diagonal_entries_eq_of_commute_matrixUnit
    (Y : BoundaryMatrix) (i j : Fin 4)
    (hcomm : Commute Y (boundaryMatrixUnit' i j)) : Y i i = Y j j := by
  exact Matrix.diag_eq_of_commute_single hcomm.symm

theorem scalar_idempotent_zero_or_one
    (z : ℂ) (hz : z * z = z) : z = 0 ∨ z = 1 := by
  have hprod : z * (z - 1) = 0 := by
    calc
      z * (z - 1) = z * z - z := by ring
      _ = 0 := sub_eq_zero.mpr hz
  rcases mul_eq_zero.mp hprod with hzero | hone
  · exact Or.inl hzero
  · exact Or.inr (sub_eq_zero.mp hone)

theorem diagonalProjection_centralizer_twoScalar
    (d : Fin 4 → ℂ)
    (hidem : ∀ i, d i * d i = d i)
    (hone : ∃ i, d i = 1)
    (hzero : ∃ i, d i = 0)
    (Y : BoundaryMatrix)
    (hcomm : ∀ X : BoundaryMatrix,
      X ∈ projectionBlockDiagonal (Matrix.diagonal d) → Commute Y X) :
    ∃ a b : ℂ,
      Y = a • Matrix.diagonal d +
        b • (1 - Matrix.diagonal d) := by
  obtain ⟨iOne, hiOne⟩ := hone
  obtain ⟨iZero, hiZero⟩ := hzero
  have hdichotomy (i : Fin 4) : d i = 0 ∨ d i = 1 :=
    scalar_idempotent_zero_or_one (d i) (hidem i)
  refine ⟨Y iOne iOne, Y iZero iZero, ?_⟩
  ext i j
  by_cases hij : i = j
  · subst j
    rcases hdichotomy i with hi | hi
    · have hmem := matrixUnit_mem_projectionBlockDiagonal_diagonal
          d i iZero (by rw [hi, hiZero]) (hdichotomy i)
      have heq := diagonal_entries_eq_of_commute_matrixUnit
        Y i iZero (hcomm _ hmem)
      simp [Matrix.diagonal, hi, heq]
    · have hmem := matrixUnit_mem_projectionBlockDiagonal_diagonal
          d i iOne (by rw [hi, hiOne]) (hdichotomy i)
      have heq := diagonal_entries_eq_of_commute_matrixUnit
        Y i iOne (hcomm _ hmem)
      simp [Matrix.diagonal, hi, heq]
  · have hmem := matrixUnit_mem_projectionBlockDiagonal_diagonal
        d j j rfl (hdichotomy j)
    have hzeroEntry := offDiagonal_entry_eq_zero_of_commute_diagonalUnit
      Y i j hij (hcomm _ hmem)
    simp [Matrix.diagonal, hij, hzeroEntry]

theorem projectionBlockDiagonal_centralizer_twoScalar
    {P : BoundaryMatrix}
    (hPstar : Pᴴ = P)
    (hPidem : P * P = P)
    (hPzero : P ≠ 0)
    (hPone : P ≠ 1)
    (Y : BoundaryMatrix)
    (hcomm : ∀ X : BoundaryMatrix,
      X ∈ projectionBlockDiagonal P → Commute Y X) :
    ∃ a b : ℂ, Y = a • P + b • (1 - P) := by
  have hHerm : P.IsHermitian := hPstar
  let e := Unitary.conjStarAlgAut ℂ BoundaryMatrix
    (star hHerm.eigenvectorUnitary)
  let d : Fin 4 → ℂ := fun i => hHerm.eigenvalues i
  have heP : e P = Matrix.diagonal d := by
    exact hHerm.conjStarAlgAut_star_eigenvectorUnitary
  have hDIdem : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
    rw [← heP, ← map_mul, hPidem]
  have hdidem (i : Fin 4) : d i * d i = d i := by
    rw [Matrix.diagonal_mul_diagonal] at hDIdem
    exact congrFun (Matrix.diagonal_injective hDIdem) i
  have hdichotomy (i : Fin 4) : d i = 0 ∨ d i = 1 :=
    scalar_idempotent_zero_or_one (d i) (hdidem i)
  have hDzero : Matrix.diagonal d ≠ 0 := by
    intro hD
    apply hPzero
    apply e.injective
    exact heP.trans (hD.trans (map_zero e).symm)
  have hDone : Matrix.diagonal d ≠ 1 := by
    intro hD
    apply hPone
    apply e.injective
    exact heP.trans (hD.trans (map_one e).symm)
  have hone : ∃ i, d i = 1 := by
    by_contra h
    push Not at h
    apply hDzero
    ext i j
    by_cases hij : i = j
    · subst j
      have hdi : d i = 0 := (hdichotomy i).resolve_right (h i)
      simp [Matrix.diagonal, hdi]
    · simp [Matrix.diagonal, hij]
  have hzero : ∃ i, d i = 0 := by
    by_contra h
    push Not at h
    apply hDone
    ext i j
    by_cases hij : i = j
    · subst j
      have hdi : d i = 1 := (hdichotomy i).resolve_left (h i)
      simp [Matrix.diagonal, hdi]
    · simp [Matrix.diagonal, hij]
  have hcommDiagonal : ∀ X : BoundaryMatrix,
      X ∈ projectionBlockDiagonal (Matrix.diagonal d) →
        Commute (e Y) X := by
    intro X hX
    have hpreimage : e.symm X ∈ projectionBlockDiagonal P := by
      change P * e.symm X * P + (1 - P) * e.symm X * (1 - P) = e.symm X
      apply e.injective
      calc
        e (P * e.symm X * P + (1 - P) * e.symm X * (1 - P)) =
            e P * e (e.symm X) * e P +
              (1 - e P) * e (e.symm X) * (1 - e P) := by
                simp only [map_add, map_mul, map_sub, map_one]
        _ = Matrix.diagonal d * X * Matrix.diagonal d +
              (1 - Matrix.diagonal d) * X * (1 - Matrix.diagonal d) := by
                rw [heP, e.apply_symm_apply]
        _ = X := hX
        _ = e (e.symm X) := (e.apply_symm_apply X).symm
    have hmapped := (hcomm (e.symm X) hpreimage).map e
    exact (e.apply_symm_apply X) ▸ hmapped
  obtain ⟨a, b, hab⟩ := diagonalProjection_centralizer_twoScalar
    d hdidem hone hzero (e Y) hcommDiagonal
  refine ⟨a, b, ?_⟩
  apply e.injective
  calc
    e Y = a • Matrix.diagonal d + b • (1 - Matrix.diagonal d) := hab
    _ = a • e P + b • (1 - e P) := by rw [heP]
    _ = e (a • P + b • (1 - P)) := by
      simp only [map_add, map_smul, map_sub, map_one]

def projectionTwoScalarAlgebra
    (P : BoundaryMatrix) (hPstar : Pᴴ = P) (hPidem : P * P = P) :
    StarSubalgebra ℂ BoundaryMatrix where
  carrier := {X | ∃ a b : ℂ, X = a • P + b • (1 - P)}
  add_mem' := by
    rintro X Y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    refine ⟨a + c, b + d, ?_⟩
    module
  mul_mem' := by
    rintro X Y ⟨a, b, rfl⟩ ⟨c, d, rfl⟩
    have hPcomplement : P * (1 - P) = 0 := by
      rw [mul_sub, mul_one, hPidem, sub_self]
    have hComplementP : (1 - P) * P = 0 := by
      rw [sub_mul, one_mul, hPidem, sub_self]
    have hComplementIdem : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, one_mul, hPcomplement, sub_zero]
    refine ⟨a * c, b * d, ?_⟩
    simp only [add_mul, mul_add, smul_mul_smul, hPidem,
      hPcomplement, hComplementP, hComplementIdem, smul_zero,
      add_zero, zero_add]
  algebraMap_mem' := by
    intro a
    refine ⟨a, a, ?_⟩
    rw [Algebra.algebraMap_eq_smul_one, ← smul_add, add_sub_cancel]
  star_mem' := by
    rintro X ⟨a, b, rfl⟩
    refine ⟨star a, star b, ?_⟩
    have hPstar' : star P = P := hPstar
    have hComplementStar : (1 - P)ᴴ = 1 - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPstar]
    have hComplementStar' : star (1 - P) = 1 - P := hComplementStar
    rw [star_add, star_smul, star_smul, hPstar', hComplementStar']

theorem mem_projectionTwoScalarAlgebra_iff
    {P : BoundaryMatrix} (hPstar : Pᴴ = P) (hPidem : P * P = P)
    (X : BoundaryMatrix) :
    X ∈ projectionTwoScalarAlgebra P hPstar hPidem ↔
      ∃ a b : ℂ, X = a • P + b • (1 - P) :=
  Iff.rfl

theorem projectionAdjoin_eq_twoScalarAlgebra
    {P : BoundaryMatrix} (hPstar : Pᴴ = P) (hPidem : P * P = P) :
    StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix) =
      projectionTwoScalarAlgebra P hPstar hPidem := by
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    intro X hX
    rw [Set.mem_singleton_iff] at hX
    subst X
    exact ⟨1, 0, by simp⟩
  · intro X hX
    obtain ⟨a, b, rfl⟩ := hX
    have hPmem : P ∈ StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix) :=
      StarAlgebra.subset_adjoin ℂ ({P} : Set BoundaryMatrix)
        (Set.mem_singleton P)
    exact (StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).add_mem
      ((StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).smul_mem hPmem a)
      ((StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).smul_mem
        ((StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).sub_mem
          (StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).one_mem hPmem) b)

theorem stationary_middle_plaquette_twoScalar
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      P ≠ 0 ∧
      P ≠ 1 ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P ∧
      ∀ p : Fin 4 × Fin 4, ∃ a b : ℂ,
        stationaryPlaquetteMatrix V p = a • P + b • (1 - P) := by
  obtain ⟨P, hPstar, hPidem, hPzero, hPone, _hcomplete,
      hcommutant, _hseed⟩ :=
    stationary_completeDefectBimodule_middle_structure V hV hbot htop
  refine ⟨P, hPstar, hPidem, hPzero, hPone, hcommutant, ?_⟩
  intro p
  apply projectionBlockDiagonal_centralizer_twoScalar
    hPstar hPidem hPzero hPone
  intro X hX
  have hXcommutant : X ∈ stationaryCommonCommutant V := by
    change X ∈ stationaryCommonCommutantSpace V
    rw [hcommutant]
    exact hX
  exact (mem_stationaryCommonCommutant_iff V X).1 hXcommutant p

theorem stationary_middle_has_nonScalar_plaquette
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ p : Fin 4 × Fin 4, ∀ a : ℂ,
      stationaryPlaquetteMatrix V p ≠ a • (1 : BoundaryMatrix) := by
  obtain ⟨_P, _hPstar, _hPidem, _hPzero, _hPone, _hcomplete,
      _hcommutant, hseed⟩ :=
    stationary_completeDefectBimodule_middle_structure V hV hbot htop
  by_contra h
  push Not at h
  have hcommutantTop : stationaryCommonCommutantSpace V = ⊤ := by
    apply top_unique
    intro X _hX
    change X ∈ stationaryCommonCommutant V
    rw [mem_stationaryCommonCommutant_iff]
    intro p
    obtain ⟨a, ha⟩ := h p
    rw [ha]
    rw [commute_iff_eq]
    simpa only [Algebra.algebraMap_eq_smul_one] using (Algebra.commutes a X)
  have hseedBot : defectSeed (stationaryBoundaryDefect V) = ⊥ := by
    rw [stationary_defectSeed_eq_commutant_orthogonal V hV,
      hcommutantTop, hilbertSchmidtOrthogonal_top]
  apply hbot
  rw [← hseed, hseedBot]

theorem stationary_middle_plaquetteAlgebra_twoScalar
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      P ≠ 0 ∧
      P ≠ 1 ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P ∧
      stationaryPlaquetteAlgebra V = StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix) ∧
      ∀ p : Fin 4 × Fin 4, ∃ a b : ℂ,
        stationaryPlaquetteMatrix V p = a • P + b • (1 - P) := by
  obtain ⟨P, hPstar, hPidem, hPzero, hPone, hcommutant,
      htwoScalar⟩ :=
    stationary_middle_plaquette_twoScalar V hV hbot htop
  obtain ⟨p, hpNonScalar⟩ :=
    stationary_middle_has_nonScalar_plaquette V hV hbot htop
  obtain ⟨a, b, hpForm⟩ := htwoScalar p
  have hab : a ≠ b := by
    intro hab
    apply hpNonScalar a
    rw [hpForm, hab, ← smul_add, add_sub_cancel]
  have hPmem : P ∈ stationaryPlaquetteAlgebra V := by
    have hpMem := stationaryPlaquetteMatrix_mem_algebra V p
    have hOneMem : (1 : BoundaryMatrix) ∈ stationaryPlaquetteAlgebra V :=
      (stationaryPlaquetteAlgebra V).one_mem
    have hDifferenceMem :
        stationaryPlaquetteMatrix V p - b • (1 : BoundaryMatrix) ∈
          stationaryPlaquetteAlgebra V :=
      (stationaryPlaquetteAlgebra V).sub_mem hpMem
        ((stationaryPlaquetteAlgebra V).smul_mem hOneMem b)
    have hDifference :
        stationaryPlaquetteMatrix V p - b • (1 : BoundaryMatrix) =
          (a - b) • P := by
      rw [hpForm]
      module
    have hSolve :
        (a - b)⁻¹ •
            (stationaryPlaquetteMatrix V p - b • (1 : BoundaryMatrix)) = P := by
      rw [hDifference, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hab), one_smul]
    rw [← hSolve]
    exact (stationaryPlaquetteAlgebra V).smul_mem hDifferenceMem (a - b)⁻¹
  have hAlgebraLe :
      stationaryPlaquetteAlgebra V ≤
        StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix) := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨q, rfl⟩
    obtain ⟨c, d, hqForm⟩ := htwoScalar q
    rw [hqForm]
    apply (StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).add_mem
    · exact (StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).smul_mem
        (StarAlgebra.subset_adjoin ℂ ({P} : Set BoundaryMatrix)
          (Set.mem_singleton P)) c
    · exact (StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).smul_mem
        ((StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).sub_mem
          (StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix)).one_mem
          (StarAlgebra.subset_adjoin ℂ ({P} : Set BoundaryMatrix)
            (Set.mem_singleton P))) d
  have hAdjoinLe :
      StarAlgebra.adjoin ℂ ({P} : Set BoundaryMatrix) ≤
        stationaryPlaquetteAlgebra V := by
    apply StarAlgebra.adjoin_le
    intro X hX
    rw [Set.mem_singleton_iff] at hX
    simpa [hX] using hPmem
  refine ⟨P, hPstar, hPidem, hPzero, hPone, hcommutant,
    le_antisymm hAlgebraLe hAdjoinLe, htwoScalar⟩

theorem stationary_middle_plaquetteAlgebra_mem_iff_twoScalar
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      P ≠ 0 ∧
      P ≠ 1 ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P ∧
      ∀ X : BoundaryMatrix,
        X ∈ stationaryPlaquetteAlgebra V ↔
          ∃ a b : ℂ, X = a • P + b • (1 - P) := by
  obtain ⟨P, hPstar, hPidem, hPzero, hPone, hcommutant,
      hAlgebra, _htwoScalar⟩ :=
    stationary_middle_plaquetteAlgebra_twoScalar V hV hbot htop
  refine ⟨P, hPstar, hPidem, hPzero, hPone, hcommutant, ?_⟩
  intro X
  rw [hAlgebra, projectionAdjoin_eq_twoScalarAlgebra hPstar hPidem,
    mem_projectionTwoScalarAlgebra_iff]







end
end BoundaryV2
