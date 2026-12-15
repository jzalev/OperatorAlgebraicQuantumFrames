module
public import PartIVGramEnumerationV2
@[expose] public section

/-! # The exact phase-i parent under the derived spectral resolutions

The earlier signed comparison used supplied resolutions for the same
parent. Here all projector resolutions come from IV.1(vi). -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open scoped BigOperators Matrix

private theorem imaginarySwap_unitary : IsMatrixUnitary receivingImaginarySwapParent :=
  spatialSwapParent_unitary receivingImaginaryPhase

private theorem imaginarySwap_diagonal (p : Fin 6) :
    stationaryPauliParentPlaquette receivingImaginarySwapParent p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette receivingImaginarySwapParent p a a) :=
  spatialSwapPlaquette_isDiagonal receivingImaginaryPhase p

theorem imaginarySwap_faceGram_scalar (p : Fin 6) :
    stationaryFaceGram receivingImaginarySwapParent p =
      (if p = 2 ∨ p = 3 then (8 : ℂ) else 0) • (1 : BoundaryMatrix) := by
  rw [stationaryFaceGram_formula _ imaginarySwap_unitary p,
    receivingImaginarySwapParent, spatialSwapParent_plaquette]
  by_cases hp2 : p = 2
  · simp [spatialSwapPlaquetteInPauli, hp2, Matrix.diagonal_conjTranspose,
      Matrix.trace, Fin.sum_univ_four]
  · by_cases hp3 : p = 3
    · simp [spatialSwapPlaquetteInPauli, hp3, Matrix.diagonal_conjTranspose,
        Matrix.trace, Fin.sum_univ_four]
    · simp [spatialSwapPlaquetteInPauli, hp2, hp3, Matrix.trace_one, Fintype.card_fin]
      module

def imaginarySwapCross (a : Fin 4 × Fin 4) : Prop :=
  receivingSwapSide a.1 ≠ receivingSwapSide a.2

instance (a : Fin 4 × Fin 4) : Decidable (imaginarySwapCross a) :=
  inferInstanceAs (Decidable (receivingSwapSide a.1 ≠ receivingSwapSide a.2))

private theorem imaginarySwap_plaquette_value (p : Fin 6) (a : Fin 4 × Fin 4) :
    stationaryGramDiagonalTest receivingImaginarySwapParent (.inr (.inr p)) a =
      if (p = 2 ∨ p = 3) ∧ imaginarySwapCross a then (-1 : ℂ) else 1 := by
  have h := congrArg (fun T : BoundaryDefect => T a a)
    (stationaryOrientedDefect_imaginarySwap_diagonal p)
  change (stationaryGramAction receivingImaginarySwapParent (.inr (.inr p)) - 1) a a = _ at h
  rw [stationaryGramAction_diagonal _ imaginarySwap_unitary imaginarySwap_diagonal] at h
  simp only [Matrix.sub_apply, Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
  by_cases he : (p = 2 ∨ p = 3) ∧ imaginarySwapCross a
  · have hr : (p = 2 ∨ p = 3) ∧ receivingSwapSide a.1 ≠ receivingSwapSide a.2 := he
    rw [ite_eq_left hr] at h
    rw [ite_eq_left he]
    linear_combination h
  · have hr : ¬((p = 2 ∨ p = 3) ∧ receivingSwapSide a.1 ≠ receivingSwapSide a.2) := he
    rw [ite_eq_right hr] at h
    rw [ite_eq_right he]
    linear_combination h

private theorem imaginarySwap_gram_classes (a b : Fin 4 × Fin 4) :
    (∀ g, stationaryGramDiagonalTest receivingImaginarySwapParent g a =
      stationaryGramDiagonalTest receivingImaginarySwapParent g b) ↔
      (imaginarySwapCross a ↔ imaginarySwapCross b) := by
  constructor
  · intro h
    have he := h (.inr (.inr (2 : Fin 6)))
    rw [imaginarySwap_plaquette_value, imaginarySwap_plaquette_value] at he
    simp only [true_or, true_and] at he
    by_cases ha : imaginarySwapCross a <;> by_cases hb : imaginarySwapCross b
    · exact iff_of_true ha hb
    · norm_num [ha, hb] at he
    · norm_num [ha, hb] at he
    · exact iff_of_false ha hb
  · intro h g
    rcases g with p | p | p
    · simp [stationaryGramDiagonalTest, imaginarySwap_faceGram_scalar, Matrix.smul_apply,
        Matrix.one_apply_eq]
    · simp [stationaryGramDiagonalTest, imaginarySwap_faceGram_scalar, Matrix.smul_apply,
        Matrix.one_apply_eq]
    · simp only [imaginarySwap_plaquette_value, h]

private theorem imaginarySwap_retained_iff (a : Fin 4 × Fin 4) :
    (∃ p : Fin 6, stationaryGramDiagonalTest receivingImaginarySwapParent (.inr (.inr p)) a ≠ 1) ↔
      imaginarySwapCross a := by
  simp only [imaginarySwap_plaquette_value]
  constructor
  · rintro ⟨p, hp⟩
    by_contra h
    simp [h] at hp
  · intro h
    exact ⟨2, by norm_num [h]⟩

def imaginarySwapGramDefectSector : BoundaryDefect :=
  stationaryGramDiagonalSector receivingImaginarySwapParent (1, 0)

private theorem imaginarySwapGramDiagonalSector_eq (a : Fin 4 × Fin 4) (ha : imaginarySwapCross a) :
    stationaryGramDiagonalSector receivingImaginarySwapParent a =
      Matrix.diagonal (fun b => if imaginarySwapCross b then 1 else 0) := by
  classical
  rw [stationaryGramDiagonalSector, diagonalJointSector]
  apply congrArg Matrix.diagonal
  funext b
  simp only [imaginarySwap_gram_classes b a, ha, iff_true]

theorem imaginarySwapGramDefectSector_eq :
    imaginarySwapGramDefectSector = Matrix.diagonal (fun a => if imaginarySwapCross a then 1 else 0) :=
  imaginarySwapGramDiagonalSector_eq (1, 0) (by decide)

/-- There is exactly one retained central sector for this actual parent.
It contains both off-diagonal blocks of the defect bimodule. -/
theorem imaginarySwapGramSectorTable :
    stationaryGramDiagonalDefectSectors receivingImaginarySwapParent = {imaginarySwapGramDefectSector} := by
  classical
  ext P
  simp only [stationaryGramDiagonalDefectSectors, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, imaginarySwap_retained_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [imaginarySwapGramDiagonalSector_eq a ha, imaginarySwapGramDefectSector_eq]
  · intro h
    subst P
    exact ⟨(1, 0), by decide, rfl⟩

theorem imaginarySwapGramDefectSector_rank : imaginarySwapGramDefectSector.rank = 8 := by
  rw [imaginarySwapGramDefectSector_eq, Matrix.rank_diagonal]
  have hcard : Fintype.card {a : Fin 4 × Fin 4 // imaginarySwapCross a} = 8 := by decide
  refine (Fintype.card_congr (Equiv.subtypeEquivRight ?_)).trans hcard
  intro a
  by_cases ha : imaginarySwapCross a <;> simp [ha]

theorem imaginarySwapGramDefectSector_range (X : BoundaryMatrix) :
    act imaginarySwapGramDefectSector X = X ↔ X ∈ receivingSwapOffDiagonal := by
  rw [imaginarySwapGramDefectSector_eq]
  constructor
  · intro h a b hab
    have hentry := congrArg (fun Y : BoundaryMatrix => Y a b) h
    simpa [act, Matrix.mulVec_diagonal, vec, imaginarySwapCross, hab] using hentry.symm
  · intro h
    ext a b
    by_cases hab : receivingSwapSide a = receivingSwapSide b
    · simp [act, Matrix.mulVec_diagonal, vec, imaginarySwapCross, hab, h a b hab]
    · simp [act, Matrix.mulVec_diagonal, vec, imaginarySwapCross, hab]

theorem imaginarySwapGramDefectSector_quadratic :
    stationaryGeneralSectorSpatialQuadratic receivingImaginarySwapParent imaginarySwapGramDefectSector =
      (32 : ℂ) • (1 : Operator (Fin 3)) := by
  have h : imaginarySwapCross ((1, 0) : Fin 4 × Fin 4) := by decide
  have hweight : (∑ p : Fin 6,
      Complex.normSq (stationaryGramDiagonalTest receivingImaginarySwapParent
        (.inr (.inr p)) (1, 0) - 1)) = 8 := by
    simp only [imaginarySwap_plaquette_value, h, and_true]
    norm_num [Fin.sum_univ_succ, Complex.normSq]
  have hcard (i : Fin 4) :
      diagonalSectorIncidence (stationaryGramDiagonalTest receivingImaginarySwapParent) (1, 0) i = 4 := by
    unfold diagonalSectorIncidence
    simp only [imaginarySwap_gram_classes, h, iff_true]
    fin_cases i <;> decide
  have hweightC : (∑ p : Fin 6,
      (Complex.normSq (stationaryGramDiagonalTest receivingImaginarySwapParent
        (.inr (.inr p)) (1, 0) - 1) : ℂ)) = 8 := by
    exact_mod_cast hweight
  rw [imaginarySwapGramDefectSector,
    stationaryGramDiagonalSpectrum _ imaginarySwap_unitary imaginarySwap_diagonal, hweightC]
  simp only [hcard]
  ext i j
  by_cases h : i = j
  · subst j
    norm_num [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, Matrix.smul_apply]
  · simp [Matrix.smul_apply, h]

theorem imaginarySwapGramDefectSector_charpoly :
    (stationaryGeneralSectorSpatialQuadratic receivingImaginarySwapParent imaginarySwapGramDefectSector).charpoly =
      (Polynomial.X - Polynomial.C (32 : ℂ)) ^ 3 := by
  rw [imaginarySwapGramDefectSector_quadratic, ← Matrix.diagonal_one' (n := Fin 3) (α := ℂ),
    ← Matrix.diagonal_smul, Matrix.charpoly_diagonal]
  simp [Finset.prod_const, smul_eq_mul]







end
end BoundaryV2
