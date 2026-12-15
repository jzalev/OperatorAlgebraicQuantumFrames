module
public import PartIVGramSwapV2
public import PartIVBranchQuadraticV2
public import PartIVStationaryCommutantV2
@[expose] public section

/-! The actual spectral resolutions for the single-parent swap phase family. -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix

abbrev SwapTableCell := Fin 4 × Fin 4

private def swapPhaseFace (p : Fin 2) : Fin 6 := ![2, 3] p

def swapPhaseAddress (a : Fin 4) (p : Fin 2) : ℤ :=
  (![![0, -1], ![-1, 0], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℤ) a p

def swapPhaseDifference (a : SwapTableCell) (p : Fin 2) : ℤ :=
  swapPhaseAddress a.1 p - swapPhaseAddress a.2 p

private def swapPhaseGramLevel (w : ℂ) (active : Bool) : ℂ :=
  8 - (2 + w + star w) * (if active then w + star w else 2)

private theorem swapPhaseFace_entry (z : unitary ℂ) (p : Fin 2) (a : Fin 4) :
    stationaryPauliParentPlaquette (spatialSwapParent z) (swapPhaseFace p) a a =
      ↑((z ^ (2 : ℕ)) ^ swapPhaseAddress a p) := by
  rw [spatialSwapParent_plaquette]
  fin_cases p <;> fin_cases a <;>
    norm_num [swapPhaseFace, swapPhaseAddress, spatialSwapPlaquetteInPauli,
      Matrix.diagonal_apply, Unitary.coe_zpow, SubmonoidClass.coe_pow,
      zpow_neg, Unitary.coe_inv, star_pow]
  all_goals
    change (star (z : ℂ)) ^ 2 = ((z : ℂ) ^ 2)⁻¹
    rw [← Unitary.coe_star, Unitary.star_eq_inv, Unitary.coe_inv, inv_pow]

private theorem swapPhase_barred_entry (z : unitary ℂ) (p : Fin 2) (a : SwapTableCell) :
    stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr (swapPhaseFace p))) a =
      ↑((z ^ (2 : ℕ)) ^ swapPhaseDifference a p) := by
  change stationaryPauliParentPlaquette (spatialSwapParent z) (swapPhaseFace p) a.1 a.1 *
    star (stationaryPauliParentPlaquette (spatialSwapParent z) (swapPhaseFace p) a.2 a.2) = _
  rw [swapPhaseFace_entry, swapPhaseFace_entry, ← Unitary.coe_star, Unitary.star_eq_inv,
    ← Submonoid.coe_mul, swapPhaseDifference, zpow_sub]

private theorem swapPhase_other_face (z : unitary ℂ) (p : Fin 6)
    (h2 : p ≠ 2) (h3 : p ≠ 3) :
    stationaryPauliParentPlaquette (spatialSwapParent z) p = 1 := by
  rw [spatialSwapParent_plaquette]
  simp [spatialSwapPlaquetteInPauli, h2, h3]

private theorem swapPhaseFace_congr {z y : unitary ℂ} (h : (z : ℂ) ^ 2 = (y : ℂ) ^ 2)
    (p : Fin 6) :
    stationaryPauliParentPlaquette (spatialSwapParent z) p =
      stationaryPauliParentPlaquette (spatialSwapParent y) p := by
  have hstar : star (z : ℂ) ^ 2 = star (y : ℂ) ^ 2 := by
    simpa only [star_pow] using congrArg star h
  simp only [spatialSwapParent_plaquette, spatialSwapPlaquetteInPauli, h, hstar]

private theorem swapPhaseDiagonalTest_congr {z y : unitary ℂ}
    (h : (z : ℂ) ^ 2 = (y : ℂ) ^ 2) :
    stationaryGramDiagonalTest (spatialSwapParent z) =
      stationaryGramDiagonalTest (spatialSwapParent y) := by
  funext g a
  rcases g with p | p | p <;>
    simp only [stationaryGramDiagonalTest, stationaryFaceGram, swapPhaseFace_congr h p]

set_option maxHeartbeats 1000000 in
/-- When the phase squared is one the actual windows have zero plaquette
defect and the retained table is empty. -/
theorem swapPhaseVacuumTable (z : unitary ℂ) (h : (z : ℂ) ^ 2 = 1) :
    stationaryGramDiagonalDefectSectors (spatialSwapParent z) = ∅ := by
  have hf (p : Fin 6) : stationaryPauliParentPlaquette (spatialSwapParent z) p = 1 := by
    have h' : (z : ℂ) ^ 2 = ((1 : unitary ℂ) : ℂ) ^ 2 := by simpa using h
    rw [swapPhaseFace_congr h', spatialSwapParent_plaquette]
    apply Matrix.ext
    intro i j
    fin_cases p <;> fin_cases i <;> fin_cases j <;>
      norm_num [spatialSwapPlaquetteInPauli, Matrix.diagonal_apply, Matrix.one_apply]
  simp [stationaryGramDiagonalDefectSectors, stationaryGramDiagonalTest, hf]

/-- At the half turn the two oriented blocks of the actual defect merge
into a single retained central row of rank eight. -/
theorem swapPhaseHalfTurnTable (z : unitary ℂ) (h : (z : ℂ) ^ 2 = -1) :
    stationaryGramDiagonalDefectSectors (spatialSwapParent z) = {imaginarySwapGramDefectSector} ∧
    stationaryGeneralSectorSpatialQuadratic (spatialSwapParent z) imaginarySwapGramDefectSector =
      (32 : ℂ) • (1 : Operator (Fin 3)) := by
  have heq : (z : ℂ) ^ 2 = (receivingImaginaryPhase : ℂ) ^ 2 :=
    h.trans Complex.I_sq.symm
  have htest := swapPhaseDiagonalTest_congr heq
  have hrows : stationaryGramDiagonalDefectSectors (spatialSwapParent z) =
      stationaryGramDiagonalDefectSectors receivingImaginarySwapParent := by
    unfold stationaryGramDiagonalDefectSectors stationaryGramDiagonalSector
    rw [htest]
    rfl
  have hsample :
      stationaryGeneralSectorDefectSample (spatialSwapParent z) imaginarySwapGramDefectSector =
      stationaryGeneralSectorDefectSample receivingImaginarySwapParent imaginarySwapGramDefectSector := by
    funext a
    simp only [stationaryGeneralSectorDefectSample, stationaryOrientedDefect,
      receivingImaginarySwapParent, swapPhaseFace_congr heq]
  exact ⟨hrows.trans imaginarySwapGramSectorTable, by
    unfold stationaryGeneralSectorSpatialQuadratic
    rw [hsample]
    exact imaginarySwapGramDefectSector_quadratic⟩

private theorem swapPhase_gram_other (z : unitary ℂ) (p : Fin 6)
    (h2 : p ≠ 2) (h3 : p ≠ 3) :
    stationaryFaceGram (spatialSwapParent z) p = 0 := by
  rw [stationaryFaceGram_formula _ (spatialSwapParent_unitary z),
    swapPhase_other_face z p h2 h3]
  norm_num [Matrix.trace_one]
  module

private theorem swapPhase_gram_entry (z : unitary ℂ) (p : Fin 2) (a : Fin 4) :
    stationaryFaceGram (spatialSwapParent z) (swapPhaseFace p) a a =
      swapPhaseGramLevel ((z : ℂ) ^ 2)
        (if p = 0 then receivingSwapSide a else !receivingSwapSide a) := by
  rw [stationaryFaceGram_formula _ (spatialSwapParent_unitary z), spatialSwapParent_plaquette]
  fin_cases p <;> fin_cases a <;>
    norm_num [swapPhaseFace, spatialSwapPlaquetteInPauli, Matrix.diagonal_conjTranspose,
      Matrix.trace_diagonal, Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.smul_apply,
      Matrix.sub_apply, Matrix.one_apply_eq, swapPhaseGramLevel, receivingSwapSide, star_pow] <;>
    ring

private theorem swapPhase_gram_separates_of_unit (w : ℂ) (hnorm : w * star w = 1)
    (hne : w ≠ star w) : Function.Injective (swapPhaseGramLevel w) := by
  have hdiff : swapPhaseGramLevel w true - swapPhaseGramLevel w false =
      -(w - star w)^2 := by
    unfold swapPhaseGramLevel
    simp only [ite_true, Bool.false_eq_true, ite_false]
    linear_combination -4 * hnorm
  intro a b hab
  cases a <;> cases b <;> try rfl
  all_goals
    have he : swapPhaseGramLevel w true = swapPhaseGramLevel w false := by
      first | exact hab | exact hab.symm
    rw [he, sub_self] at hdiff
    exact (pow_ne_zero 2 (sub_ne_zero.mpr hne) (neg_eq_zero.mp hdiff.symm)).elim

private theorem swapPhase_gram_separates (z : unitary ℂ) (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) :
    Function.Injective (swapPhaseGramLevel ((z : ℂ) ^ 2)) := by
  let w : unitary ℂ := z ^ (2 : ℕ)
  apply swapPhase_gram_separates_of_unit (w : ℂ) (Unitary.coe_mul_star_self w)
  intro h
  apply hz
  apply Subtype.ext
  change ((w ^ (2 : ℕ) : unitary ℂ) : ℂ) = 1
  rw [SubmonoidClass.coe_pow, pow_two]
  calc
    _ = star (w : ℂ) * w := congrArg (fun c : ℂ => c * w) h
    _ = 1 := Unitary.coe_star_mul_self w

private theorem swapPhase_gram_same_side (z : unitary ℂ) (p : Fin 6) {a b : Fin 4}
    (h : receivingSwapSide a = receivingSwapSide b) :
    stationaryFaceGram (spatialSwapParent z) p a a =
      stationaryFaceGram (spatialSwapParent z) p b b := by
  have hface (q : Fin 2) :
      stationaryFaceGram (spatialSwapParent z) (swapPhaseFace q) a a =
        stationaryFaceGram (spatialSwapParent z) (swapPhaseFace q) b b := by
    rw [swapPhase_gram_entry, swapPhase_gram_entry, h]
  by_cases h2 : p = 2
  · subst p
    exact hface 0
  by_cases h3 : p = 3
  · subst p
    exact hface 1
  simp only [swapPhase_gram_other z p h2 h3, Matrix.zero_apply]

/-- The six signature observables of the swap phase distinguish exactly
the two blocks {t,z} and {x,y} when the fourth power of the phase is nontrivial. -/
theorem swapPhaseSignatureCommutant_iff (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) (G : BoundaryMatrix) :
    (∀ p, Commute G (stationaryFaceGram (spatialSwapParent z) p)) ↔
      ∀ a b, receivingSwapSide a ≠ receivingSwapSide b → G a b = 0 := by
  have hdiag (p : Fin 6) := stationaryFaceGram_diagonal (spatialSwapParent z)
    (spatialSwapParent_unitary z) p (spatialSwapPlaquette_isDiagonal z p)
  constructor
  · intro h a b hab
    let d (i : Fin 4) := stationaryFaceGram (spatialSwapParent z) (swapPhaseFace 0) i i
    have hne : d b ≠ d a := by
      change stationaryFaceGram (spatialSwapParent z) (swapPhaseFace 0) b b ≠
        stationaryFaceGram (spatialSwapParent z) (swapPhaseFace 0) a a
      simp only [swapPhase_gram_entry, ite_true]
      exact (swapPhase_gram_separates z hz).ne hab.symm
    have he := congrArg (fun M : BoundaryMatrix => M a b) (h (swapPhaseFace 0)).eq
    rw [hdiag, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hn : G a b * (d b - d a) = 0 := by
      change G a b * d b = d a * G a b at he
      rw [mul_sub, he, mul_comm (d a), sub_self]
    exact (mul_eq_zero.mp hn).resolve_right (sub_ne_zero.mpr hne)
  · intro h p
    change _ * _ = _ * _
    rw [hdiag p]
    ext i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hij : receivingSwapSide i = receivingSwapSide j
    · rw [swapPhase_gram_same_side z p hij, mul_comm]
    · simp [h i j hij]

/-- The center of the signature commutant consists of the two independent
block scalars. This uses the complete Gram signatures and no fixed-plaquette
test. -/
theorem swapPhaseSignatureCenter_iff (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) (H : BoundaryMatrix) :
    (∀ G : BoundaryMatrix,
      (∀ p, Commute G (stationaryFaceGram (spatialSwapParent z) p)) → Commute H G) ↔
      ∃! g : Bool → ℂ, H = Matrix.diagonal (fun i => g (receivingSwapSide i)) := by
  have unitsNeutral (a b : Fin 4) (hab : receivingSwapSide a = receivingSwapSide b) :
      ∀ p, Commute (E a b) (stationaryFaceGram (spatialSwapParent z) p) := by
    apply (swapPhaseSignatureCommutant_iff z hz _).mpr
    intro i j hij
    by_cases hi : a = i
    · subst i
      have hj : b ≠ j := fun hj => hij (hj ▸ hab)
      simp [E, hj]
    · simp [E, hi]
  constructor
  · intro h
    have hD := (commute_all_branchProjectors_iff_diagonal H).mp
      (fun i => h (E i i) (unitsNeutral i i rfl))
    have hSame (a b : Fin 4) (hab : receivingSwapSide a = receivingSwapSide b) :
        H a a = H b b := by
      have he := congrArg (fun A : BoundaryMatrix => A a b) (h (E a b) (unitsNeutral a b hab)).eq
      rw [hD, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      simpa [E] using he
    let g (s : Bool) := if s then H 1 1 else H 0 0
    have hside0 : receivingSwapSide (0 : Fin 4) = false := by decide
    have hside1 : receivingSwapSide (1 : Fin 4) = true := by decide
    have hg : H = Matrix.diagonal (fun i => g (receivingSwapSide i)) := by
      conv_lhs => rw [hD]
      apply congrArg Matrix.diagonal
      funext i
      cases e : receivingSwapSide i
      · simpa [g, e] using hSame i 0 (e.trans hside0.symm)
      · simpa [g, e] using hSame i 1 (e.trans hside1.symm)
    refine ⟨g, hg, fun f hf => ?_⟩
    funext s
    cases s
    · have he := congrArg (fun A : BoundaryMatrix => A 0 0) hf
      simpa [g, hside0] using he.symm
    · have he := congrArg (fun A : BoundaryMatrix => A 1 1) hf
      simpa [g, hside1] using he.symm
  · rintro ⟨g, rfl, _⟩ G h
    have hblock := (swapPhaseSignatureCommutant_iff z hz G).mp h
    change _ * _ = _ * _
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hij : receivingSwapSide i = receivingSwapSide j
    · rw [hij, mul_comm]
    · simp [hblock i j hij]

set_option maxHeartbeats 600000 in
private theorem swapPhase_tests_iff (z : unitary ℂ) (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1)
    (a b : SwapTableCell) :
    (∀ g, stationaryGramDiagonalTest (spatialSwapParent z) g a =
      stationaryGramDiagonalTest (spatialSwapParent z) g b) ↔
      receivingSwapSide a.1 = receivingSwapSide b.1 ∧
      receivingSwapSide a.2 = receivingSwapSide b.2 ∧
      ∀ p, (z ^ (2 : ℕ)) ^ swapPhaseDifference a p =
        (z ^ (2 : ℕ)) ^ swapPhaseDifference b p := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · apply swapPhase_gram_separates z hz
      simpa only [stationaryGramDiagonalTest, swapPhase_gram_entry z (0 : Fin 2), ite_true]
        using h (.inl (swapPhaseFace 0))
    · apply swapPhase_gram_separates z hz
      simpa only [stationaryGramDiagonalTest, swapPhase_gram_entry z (0 : Fin 2), ite_true]
        using h (.inr (.inl (swapPhaseFace 0)))
    · intro p
      apply Subtype.ext
      simpa only [swapPhase_barred_entry] using h (.inr (.inr (swapPhaseFace p)))
  · rintro ⟨hl, hr, hp⟩ g
    rcases g with q | q | q
    · exact swapPhase_gram_same_side z q hl
    · exact swapPhase_gram_same_side z q hr
    · have hface (p : Fin 2) :
          stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr (swapPhaseFace p))) a =
            stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr (swapPhaseFace p))) b := by
        rw [swapPhase_barred_entry, swapPhase_barred_entry, hp p]
      by_cases h2 : q = 2
      · subst q
        exact hface 0
      · by_cases h3 : q = 3
        · subst q
          exact hface 1
        · simp [stationaryGramDiagonalTest, swapPhase_other_face z q h2 h3]

private theorem swapPhaseDifference_diff_cases :
    ∀ a b : SwapTableCell,
      receivingSwapSide a.1 = receivingSwapSide b.1 →
      receivingSwapSide a.2 = receivingSwapSide b.2 →
      ∀ p, let n := swapPhaseDifference a p - swapPhaseDifference b p
        n = 0 ∨ n = 2 ∨ n = -2 ∨ n = 4 ∨ n = -4 := by
  decide

private theorem phasePowerDifference_eq_one (w : unitary ℂ) (hw : w ^ (2 : ℕ) ≠ 1) (n : ℤ)
    (hn : n = 0 ∨ n = 2 ∨ n = -2 ∨ n = 4 ∨ n = -4) :
    w ^ n = 1 ↔ n = 0 ∨ (w ^ (4 : ℕ) = 1 ∧ (n = 4 ∨ n = -4)) := by
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> norm_num [zpow_neg, hw]

def swapPhaseResidue (quarterTurn : Bool) (n : ℤ) : ℤ :=
  if quarterTurn then n % 4 else n

private theorem swapPhaseResidue_eq_iff (quarterTurn : Bool) {a b : ℤ}
    (h : a - b = 0 ∨ a - b = 2 ∨ a - b = -2 ∨ a - b = 4 ∨ a - b = -4) :
    swapPhaseResidue quarterTurn a = swapPhaseResidue quarterTurn b ↔
      a - b = 0 ∨ (quarterTurn = true ∧ (a - b = 4 ∨ a - b = -4)) := by
  cases quarterTurn <;> simp only [swapPhaseResidue, Bool.false_eq_true, ite_false,
    ite_true, false_and, or_false, true_and] <;> omega

/-- The ordered left/right Gram classes and the two nontrivial
plaquette phases. The reduced exponents apply at the fourth-root case. -/
def swapPhaseSectorKey (quarterTurn : Bool) (a : SwapTableCell) : Bool × Bool × ℤ × ℤ :=
  (receivingSwapSide a.1, receivingSwapSide a.2,
    swapPhaseResidue quarterTurn (swapPhaseDifference a 0),
    swapPhaseResidue quarterTurn (swapPhaseDifference a 1))

theorem swapPhaseSectorKey_exact (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1)
    (quarterTurn : Bool) (hquarter : (z ^ (2 : ℕ)) ^ (4 : ℕ) = 1 ↔ quarterTurn = true)
    (a b : SwapTableCell) :
    (∀ g, stationaryGramDiagonalTest (spatialSwapParent z) g a =
      stationaryGramDiagonalTest (spatialSwapParent z) g b) ↔
      swapPhaseSectorKey quarterTurn a = swapPhaseSectorKey quarterTurn b := by
  rw [swapPhase_tests_iff z hz]
  simp only [swapPhaseSectorKey, Prod.mk.injEq]
  apply and_congr_right
  intro hl
  apply and_congr_right
  intro hr
  have hp (p : Fin 2) :
      (z ^ (2 : ℕ)) ^ swapPhaseDifference a p = (z ^ (2 : ℕ)) ^ swapPhaseDifference b p ↔
        swapPhaseResidue quarterTurn (swapPhaseDifference a p) =
          swapPhaseResidue quarterTurn (swapPhaseDifference b p) := by
    let w := z ^ (2 : ℕ)
    let n := swapPhaseDifference a p
    let m := swapPhaseDifference b p
    have hn := swapPhaseDifference_diff_cases a b hl hr p
    change w ^ n = w ^ m ↔ swapPhaseResidue quarterTurn n = swapPhaseResidue quarterTurn m
    rw [← div_eq_one, div_eq_mul_inv, ← zpow_sub, phasePowerDifference_eq_one w hz _ hn,
      hquarter, swapPhaseResidue_eq_iff quarterTurn hn]
  simp only [hp, Fin.forall_fin_two]

/-- This finite enumeration uses the derived signatures to group matrix
units before counting any representation multiplicity. -/
def swapPhaseSectorCells (quarterTurn : Bool) (a : SwapTableCell) : Finset SwapTableCell :=
  Finset.univ.filter fun b => swapPhaseSectorKey quarterTurn b = swapPhaseSectorKey quarterTurn a

def swapPhaseRetainedRows (quarterTurn : Bool) : Finset (Finset SwapTableCell) :=
  (Finset.univ.filter fun a : SwapTableCell => a.1 ≠ a.2).image (swapPhaseSectorCells quarterTurn)

def swapPhaseCellProjector (cells : Finset SwapTableCell) : BoundaryDefect :=
  Matrix.diagonal fun a => if a ∈ cells then 1 else 0

theorem swapPhaseProjector_exact (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1)
    (quarterTurn : Bool) (hquarter : (z ^ (2 : ℕ)) ^ (4 : ℕ) = 1 ↔ quarterTurn = true)
    (a : SwapTableCell) :
    stationaryGramDiagonalSector (spatialSwapParent z) a =
      swapPhaseCellProjector (swapPhaseSectorCells quarterTurn a) := by
  classical
  simp only [stationaryGramDiagonalSector, diagonalJointSector, swapPhaseCellProjector]
  apply congrArg Matrix.diagonal
  funext b
  simp only [swapPhaseSectorKey_exact z hz quarterTurn hquarter, swapPhaseSectorCells,
    Finset.mem_filter, Finset.mem_univ, true_and]

private theorem swapPhaseDifference_nonzero_offdiag :
    ∀ a : SwapTableCell, a.1 ≠ a.2 → ∃ p, let n := swapPhaseDifference a p
      n = 1 ∨ n = -1 ∨ n = 2 ∨ n = -2 := by decide

private theorem swapPhase_retained_iff (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) (a : SwapTableCell) :
    (∃ p : Fin 6, stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr p)) a ≠ 1) ↔
      a.1 ≠ a.2 := by
  constructor
  · rintro ⟨p, hp⟩ ha
    have hW := stationaryPauliFace_unitary _ (spatialSwapParent_unitary z) p
    have hdiag := spatialSwapPlaquette_isDiagonal z p
    have hentry := congrArg (fun W : BoundaryMatrix => W a.1 a.1) hW.2
    conv_lhs at hentry => rw [hdiag]
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal'] at hentry
    apply hp
    simpa only [stationaryGramDiagonalTest, ha, Matrix.diagonal_apply_eq, Pi.mul_apply,
      Pi.star_apply, Matrix.one_apply_eq] using hentry
  · intro ha
    obtain ⟨p, h⟩ := swapPhaseDifference_nonzero_offdiag a ha
    refine ⟨swapPhaseFace p, ?_⟩
    rw [swapPhase_barred_entry]
    have hne : z ^ (2 : ℕ) ≠ 1 := fun eq => hz (by rw [eq, one_pow])
    intro he
    have he' : (z ^ (2 : ℕ)) ^ swapPhaseDifference a p = 1 := Subtype.ext he
    rcases h with h | h | h | h <;> rw [h] at he' <;> norm_num [zpow_neg, hne, hz] at he'

/-- Every retained minimal central sector of the actual phase parent
occurs in the finite table, with duplicate projectors removed. -/
theorem swapPhaseRetainedRows_exact (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1)
    (quarterTurn : Bool) (hquarter : (z ^ (2 : ℕ)) ^ (4 : ℕ) = 1 ↔ quarterTurn = true) :
    stationaryGramDiagonalDefectSectors (spatialSwapParent z) =
      (swapPhaseRetainedRows quarterTurn).image swapPhaseCellProjector := by
  classical
  have hset : (Finset.univ.filter fun a : SwapTableCell => ∃ p : Fin 6,
      stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr p)) a ≠ 1) =
      Finset.univ.filter (fun a : SwapTableCell => a.1 ≠ a.2) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact swapPhase_retained_iff z hz a
  have hfun : stationaryGramDiagonalSector (spatialSwapParent z) =
      swapPhaseCellProjector ∘ swapPhaseSectorCells quarterTurn :=
    funext (swapPhaseProjector_exact z hz quarterTurn hquarter)
  unfold stationaryGramDiagonalDefectSectors swapPhaseRetainedRows
  rw [Finset.image_image, hset, hfun]

theorem swapPhaseRetainedRows_count :
    (swapPhaseRetainedRows false).card = 12 ∧ (swapPhaseRetainedRows true).card = 10 := by
  decide

private theorem swapPhasePlaquette_separates (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) (i j : Fin 4) (hij : i ≠ j) :
    ∃ p : Fin 6, stationaryPauliParentPlaquette (spatialSwapParent z) p i i ≠
      stationaryPauliParentPlaquette (spatialSwapParent z) p j j := by
  obtain ⟨p, hp⟩ := (swapPhase_retained_iff z hz (i, j)).mpr hij
  let W := stationaryPauliParentPlaquette (spatialSwapParent z) p
  have hW : W = Matrix.diagonal (fun a => W a a) := spatialSwapPlaquette_isDiagonal z p
  have hjj : W j j * star (W j j) = 1 := by
    have hu := stationaryPauliFace_unitary _ (spatialSwapParent_unitary z) p
    have he := congrArg (fun (M : BoundaryMatrix) => M j j) hu.2
    change (W * Wᴴ) j j = (1 : BoundaryMatrix) j j at he
    rw [hW, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal'] at he
    simpa only [Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.star_apply, Matrix.one_apply_eq] using he
  refine ⟨p, fun he => hp ?_⟩
  change W i i = W j j at he
  change W i i * star (W j j) = 1
  rw [he, hjj]

/-- The common plaquette centralizer on this actual family is the diagonal
algebra. Its unitary adjoint on a cell has the left/right phase character. -/
theorem swapPhaseCommonPlaquetteCentralizer (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) (G : BoundaryMatrix) :
    (∀ p, Commute G (stationaryPauliParentPlaquette (spatialSwapParent z) p)) ↔
      G = Matrix.diagonal (fun i => G i i) := by
  constructor
  · intro h
    ext i j
    by_cases hij : i = j
    · subst j
      exact (Matrix.diagonal_apply_eq _ _).symm
    · obtain ⟨p, hne⟩ := swapPhasePlaquette_separates z hz i j hij
      let W := stationaryPauliParentPlaquette (spatialSwapParent z) p
      have hW : W = Matrix.diagonal (fun a => W a a) := spatialSwapPlaquette_isDiagonal z p
      have he := congrArg (fun (M : BoundaryMatrix) => M i j) (h p).eq
      change (G * W) i j = (W * G) i j at he
      rw [hW, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      have hzG : (W i i - W j j) * G i j = 0 := by
        rw [sub_mul, mul_comm (W j j), he, sub_self]
      rw [Matrix.diagonal_apply_ne _ hij]
      exact (mul_eq_zero.mp hzG).resolve_left (sub_ne_zero.mpr hne)
  · intro h p
    have hW := spatialSwapPlaquette_isDiagonal z p
    change G * _ = _ * G
    conv_lhs => rw [h, hW]
    conv_rhs => rw [h, hW]
    rw [Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

/-- For the complete phase data, requiring a window adjoint generator to
pass all eighteen tests gives precisely the diagonal ordinary generators. -/
theorem swapPhaseNeutralGenerator_iff (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) (H : BoundaryMatrix) :
    (∀ A ∈ stationaryGramSectorAlgebra (spatialSwapParent z),
        Commute (windowAdjointGenerator H) A) ↔ H = Matrix.diagonal (fun i => H i i) := by
  let V := spatialSwapParent z
  have hV := spatialSwapParent_unitary z
  rw [stationaryGram_commutes_iff _ hV]
  constructor
  · intro h
    apply (swapPhaseCommonPlaquetteCentralizer z hz H).1
    intro p
    exact (windowAdjointGenerator_commutes_plaquette_iff H _
      (stationaryPauliFace_unitary V hV p)).1 (h (.inr (.inr p)))
  · intro h g
    have hdiag : windowAdjointGenerator H =
        Matrix.diagonal (fun a : SwapTableCell => H a.1 a.1 - H a.2 a.2) := by
      have hone : (1 : BoundaryMatrix) = Matrix.diagonal (fun _ : Fin 4 => (1 : ℂ)) :=
        Matrix.diagonal_one'.symm
      conv_lhs => rw [windowAdjointGenerator, h, twoSided, twoSided, hone]
      rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose,
        Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
        ← Matrix.diagonal_sub]
      simp only [mul_one, one_mul]
    rw [hdiag, stationaryGramAction_diagonal V hV (spatialSwapPlaquette_isDiagonal z)]
    change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

theorem swapPhaseNeutralGenerator_dimension (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) :
    Module.finrank ℝ (neutralWindowGenerators
      (stationaryPauliParentPlaquette (spatialSwapParent z))) = 3 :=
  neutralWindowGenerators_finrank_of_separating_diagonal _
    (spatialSwapPlaquette_isDiagonal z) (swapPhasePlaquette_separates z hz)

theorem swapPhaseNeutralGenerator_cell (d : Fin 4 → ℝ) (i j : Fin 4) :
    act (windowAdjointGenerator (Matrix.diagonal fun a => (d a : ℂ))) (E i j) =
      (((d i - d j : ℝ) : ℂ)) • E i j := by
  rw [windowAdjointGenerator_apply]
  ext a b
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩
    simp [Matrix.mul_diagonal, E]
  · simp [Matrix.mul_diagonal, Matrix.diagonal_mul, E, h]

theorem swapPhaseDiagonalCharacter (g : Fin 4 → unitary ℂ) (i j : Fin 4) :
    adjointAction (Matrix.diagonal fun a => (g a : ℂ)) (E i j) =
      ((g i : ℂ) * star (g j : ℂ)) • E i j := by
  ext a b
  simp only [adjointAction, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Pi.star_apply, E, Matrix.single_apply]
  by_cases h : i = a ∧ j = b
  · rcases h with ⟨rfl, rfl⟩
    simp
  · simp [h]

/-- A row's membership is precisely the character profile supplied by
the actual generators, and its recorded size is the projector rank. -/
theorem swapPhaseCellProjector_rank (cells : Finset SwapTableCell) :
    (swapPhaseCellProjector cells).rank = cells.card := by
  classical
  rw [swapPhaseCellProjector, Matrix.rank_diagonal, ← Fintype.card_coe]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  by_cases ha : a ∈ cells <;> simp [ha]

def swapPhaseIncidence (cells : Finset SwapTableCell) (i : Fin 4) : ℕ :=
  (Finset.univ.filter (fun b => (i, b) ∈ cells)).card +
    (Finset.univ.filter (fun b => (b, i) ∈ cells)).card

private theorem swapPhase_barred_other (z : unitary ℂ) (p : Fin 6) (a : SwapTableCell)
    (h2 : p ≠ 2) (h3 : p ≠ 3) :
    stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr p)) a = 1 := by
  simp [stationaryGramDiagonalTest, swapPhase_other_face z p h2 h3]

def swapPhaseCellWeight (z : unitary ℂ) (a : SwapTableCell) : ℝ :=
  ∑ p : Fin 2, Complex.normSq
    ((↑((z ^ (2 : ℕ)) ^ swapPhaseDifference a p) : ℂ) - 1)

private theorem swapPhaseInverse_normSq (w : unitary ℂ) :
    Complex.normSq ((w⁻¹ : unitary ℂ) - (1 : ℂ)) = Complex.normSq ((w : ℂ) - 1) := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star]
  have h : star (w : ℂ) - 1 = star ((w : ℂ) - 1) := by simp
  rw [h]
  exact Complex.normSq_conj _

def swapPhaseWeightCross (z : unitary ℂ) : ℝ :=
  2 * Complex.normSq ((↑(z ^ (2 : ℕ)) : ℂ) - 1)

def swapPhaseWeightWithin (z : unitary ℂ) : ℝ :=
  Complex.normSq ((↑((z ^ (2 : ℕ)) ^ (2 : ℕ)) : ℂ) - 1)

/-- The two positive level values of the generic phase table have a
phase-dependent ratio even in a common choice of mass units. -/
theorem swapPhaseWeights_relation (z : unitary ℂ) :
    swapPhaseWeightWithin z =
      (1 + ((↑(z ^ (2 : ℕ)) : ℂ).re)) * swapPhaseWeightCross z := by
  let w : unitary ℂ := z ^ (2 : ℕ)
  have hw := Unitary.coe_star_mul_self w
  rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self] at hw
  have hn : Complex.normSq (w : ℂ) = 1 := by exact_mod_cast hw
  have hplus : Complex.normSq ((w : ℂ) + 1) = 2 * (1 + (w : ℂ).re) := by
    rw [Complex.normSq_apply] at hn ⊢
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, add_zero]
    nlinarith
  change Complex.normSq ((↑(w ^ (2 : ℕ)) : ℂ) - 1) =
    (1 + (w : ℂ).re) * (2 * Complex.normSq ((w : ℂ) - 1))
  rw [SubmonoidClass.coe_pow, show (w : ℂ) ^ 2 - 1 = ((w : ℂ) - 1) * ((w : ℂ) + 1) by ring,
    Complex.normSq_mul, hplus]
  ring

private theorem swapPhase_fourth_ne_of_re (w : unitary ℂ)
    (hlo : 0 < (w : ℂ).re) (hhi : (w : ℂ).re < 1) : w ^ (4 : ℕ) ≠ 1 := by
  intro h
  have hw : (w : ℂ) ^ 4 = 1 := by
    simpa only [SubmonoidClass.coe_pow, Submonoid.coe_one] using congrArg Subtype.val h
  have hw2 : ((w : ℂ) ^ 2) ^ 2 = (1 : ℂ) ^ 2 := by
    rw [← pow_mul]
    simpa using hw
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw2 with hpos | hneg
  · have hw1 : (w : ℂ) ^ 2 = (1 : ℂ) ^ 2 := by simpa using hpos
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hw1 with heq | heq
    · have hre := congrArg Complex.re heq
      norm_num at hre
      linarith
    · have hre := congrArg Complex.re heq
      norm_num at hre
      linarith
  · have him := congrArg Complex.im hneg
    norm_num [pow_two, Complex.mul_im] at him
    have hzero : (w : ℂ).re * (w : ℂ).im = 0 := by linarith
    have hi := (mul_eq_zero.mp hzero).resolve_left (ne_of_gt hlo)
    have hre := congrArg Complex.re hneg
    norm_num [pow_two, Complex.mul_re, hi] at hre
    nlinarith

/-- Each ratio strictly between one and two occurs in the same generic
sector table, with all four children still fixed by one parent. -/
theorem exists_swapPhase_positiveLevelRatio (s : ℝ) (hlo : 1 < s) (hhi : s < 2) :
    ∃ z : unitary ℂ, (z ^ (2 : ℕ)) ^ (4 : ℕ) ≠ 1 ∧
      0 < swapPhaseWeightCross z ∧ swapPhaseWeightCross z < swapPhaseWeightWithin z ∧
      swapPhaseWeightWithin z / swapPhaseWeightCross z = s := by
  let a : ℝ := Real.sqrt (s / 2)
  let b : ℝ := Real.sqrt (1 - s / 2)
  have ha : a ^ 2 = s / 2 := Real.sq_sqrt (by linarith)
  have hb : b ^ 2 = 1 - s / 2 := Real.sq_sqrt (by linarith)
  let z : unitary ℂ := ⟨circlePhase a b, Unitary.mem_iff_star_mul_self.mpr
    (circlePhase_star_mul a b (by linarith))⟩
  let w : unitary ℂ := z ^ (2 : ℕ)
  have hre : (w : ℂ).re = s - 1 := by
    change (↑(z ^ (2 : ℕ)) : ℂ).re = _
    rw [SubmonoidClass.coe_pow]
    change (circlePhase a b ^ 2).re = _
    simp [pow_two, circlePhase, Complex.mul_re]
    nlinarith
  have hn : (w : ℂ) ≠ 1 := by
    intro h
    have hr := congrArg Complex.re h
    norm_num at hr
    linarith
  have hpos : 0 < swapPhaseWeightCross z := by
    unfold swapPhaseWeightCross
    exact mul_pos (by norm_num) (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn))
  have hrel := swapPhaseWeights_relation z
  change swapPhaseWeightWithin z = (1 + (w : ℂ).re) * swapPhaseWeightCross z at hrel
  rw [hre, show 1 + (s - 1) = s by ring] at hrel
  refine ⟨z, swapPhase_fourth_ne_of_re w (by linarith) (by linarith), hpos, ?_, ?_⟩
  · rw [hrel]
    nlinarith
  · rw [hrel, mul_div_cancel_right₀ _ hpos.ne']

set_option maxHeartbeats 900000 in
theorem swapPhaseCellWeight_cases (z : unitary ℂ) (a : SwapTableCell) :
    swapPhaseCellWeight z a =
      if a.1 = a.2 then 0 else
        if receivingSwapSide a.1 = receivingSwapSide a.2
          then swapPhaseWeightWithin z else swapPhaseWeightCross z := by
  rcases a with ⟨i, j⟩
  rw [swapPhaseCellWeight, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    norm_num [swapPhaseDifference, swapPhaseAddress, receivingSwapSide, swapPhaseWeightWithin,
      swapPhaseWeightCross, zpow_neg, swapPhaseInverse_normSq] <;>
    ring

theorem swapPhase_weight_eq (z : unitary ℂ) (a : SwapTableCell) :
    (∑ p : Fin 6, Complex.normSq
      (stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr p)) a - 1)) =
      swapPhaseCellWeight z a := by
  rw [swapPhaseCellWeight, Fin.sum_univ_six, Fin.sum_univ_two]
  have h0 := swapPhase_barred_other z 0 a (by decide) (by decide)
  have h1 := swapPhase_barred_other z 1 a (by decide) (by decide)
  have h4 := swapPhase_barred_other z 4 a (by decide) (by decide)
  have h5 := swapPhase_barred_other z 5 a (by decide) (by decide)
  have h2 : _ := swapPhase_barred_entry z 0 a
  have h3 : _ := swapPhase_barred_entry z 1 a
  change stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr 2)) a = _ at h2
  change stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr 3)) a = _ at h3
  simp only [h0, h1, h2, h3, h4, h5, sub_self, Complex.normSq_zero, zero_add, add_zero]

private theorem swapPhase_incidence_eq (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1)
    (quarterTurn : Bool) (hquarter : (z ^ (2 : ℕ)) ^ (4 : ℕ) = 1 ↔ quarterTurn = true)
    (a : SwapTableCell) (i : Fin 4) :
    diagonalSectorIncidence (stationaryGramDiagonalTest (spatialSwapParent z)) a i =
      swapPhaseIncidence (swapPhaseSectorCells quarterTurn a) i := by
  unfold diagonalSectorIncidence swapPhaseIncidence
  have h (b : SwapTableCell) :
      (∀ g, stationaryGramDiagonalTest (spatialSwapParent z) g b =
        stationaryGramDiagonalTest (spatialSwapParent z) g a) ↔
        b ∈ swapPhaseSectorCells quarterTurn a := by
    rw [swapPhaseSectorKey_exact z hz quarterTurn hquarter b a]
    simp [swapPhaseSectorCells]
  congr 1
  · apply congrArg Finset.card
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h (i, b)]
  · apply congrArg Finset.card
    ext b
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, h (b, i)]

/-- Each squared-mass level of a retained phase row is the actual
plaquette weight times the corresponding spatial incidence. -/
theorem swapPhaseRow_quadratic (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1)
    (quarterTurn : Bool) (hquarter : (z ^ (2 : ℕ)) ^ (4 : ℕ) = 1 ↔ quarterTurn = true)
    (a : SwapTableCell) :
    let C := swapPhaseSectorCells quarterTurn a
    stationaryGeneralSectorSpatialQuadratic (spatialSwapParent z) (swapPhaseCellProjector C) =
      Matrix.diagonal (fun i : Fin 3 => (swapPhaseCellWeight z a : ℂ) * swapPhaseIncidence C i.succ) := by
  intro C
  let V := spatialSwapParent z
  let f := stationaryGramDiagonalTest V
  have hweight : (∑ p : Fin 6, (Complex.normSq (f (.inr (.inr p)) a - 1) : ℂ)) =
      (swapPhaseCellWeight z a : ℂ) := by
    exact_mod_cast (swapPhase_weight_eq z a)
  calc
    _ = stationaryGeneralSectorSpatialQuadratic V (stationaryGramDiagonalSector V a) :=
      congrArg (stationaryGeneralSectorSpatialQuadratic V)
        (swapPhaseProjector_exact z hz quarterTurn hquarter a).symm
    _ = Matrix.diagonal (fun i : Fin 3 =>
        (∑ p : Fin 6, (Complex.normSq (f (.inr (.inr p)) a - 1) : ℂ)) *
          diagonalSectorIncidence f a i.succ) :=
      stationaryGramDiagonalSpectrum V (spatialSwapParent_unitary z)
        (spatialSwapPlaquette_isDiagonal z) a
    _ = _ := by
      apply congrArg Matrix.diagonal
      funext i
      exact congrArg₂ (fun (w : ℂ) (d : ℕ) => w * d) hweight
        (swapPhase_incidence_eq z hz quarterTurn hquarter a i.succ)

theorem swapPhaseRow_roots (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1)
    (quarterTurn : Bool) (hquarter : (z ^ (2 : ℕ)) ^ (4 : ℕ) = 1 ↔ quarterTurn = true)
    (a : SwapTableCell) :
    let C := swapPhaseSectorCells quarterTurn a
    let m (i : Fin 3) := (swapPhaseCellWeight z a : ℂ) * swapPhaseIncidence C i.succ
    (stationaryGeneralSectorSpatialQuadratic (spatialSwapParent z)
      (swapPhaseCellProjector C)).charpoly.roots = {m 0, m 1, m 2} := by
  intro C m
  have h : stationaryGeneralSectorSpatialQuadratic (spatialSwapParent z)
      (swapPhaseCellProjector C) = Matrix.diagonal m :=
    swapPhaseRow_quadratic z hz quarterTurn hquarter a
  rw [h, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  rw [Polynomial.roots_mul
    (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero (m 0))
      (Polynomial.X_sub_C_ne_zero (m 1))) (Polynomial.X_sub_C_ne_zero (m 2))),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero (m 0))
      (Polynomial.X_sub_C_ne_zero (m 1)))]
  simp [Polynomial.roots_X_sub_C]

def swapPhaseIndexedCells : List SwapTableCell :=
  (List.finRange 4).flatMap fun i => (List.finRange 4).map fun j => (i, j)

def swapPhaseDisplayCells (quarterTurn : Bool) (a : SwapTableCell) : List SwapTableCell :=
  swapPhaseIndexedCells.filter fun b => swapPhaseSectorKey quarterTurn b = swapPhaseSectorKey quarterTurn a

theorem swapPhaseDisplayCells_exact :
    ∀ quarterTurn a, (swapPhaseDisplayCells quarterTurn a).toFinset =
      swapPhaseSectorCells quarterTurn a := by decide

def swapPhaseDisplayRows (quarterTurn : Bool) :
    List (List SwapTableCell × ℕ × List ℕ × Bool) :=
  ((swapPhaseIndexedCells.filter fun a => a.1 ≠ a.2).map fun a =>
    let cells := swapPhaseDisplayCells quarterTurn a
    (cells, cells.length, (List.finRange 3).map (fun i => swapPhaseIncidence cells.toFinset i.succ),
      receivingSwapSide a.1 != receivingSwapSide a.2)).eraseDups














end
end BoundaryV2
