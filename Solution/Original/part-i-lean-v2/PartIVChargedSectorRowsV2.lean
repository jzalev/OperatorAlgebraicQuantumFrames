module
public import PartIVHyperchargeV2
@[expose] public section

/-! Individual charge and spectral rows of the swap phase family.
Both the marked central action and the quadratic use the same projector. -/

namespace BoundaryV2

set_option autoImplicit false
open scoped Matrix BigOperators

private theorem swapPhase_generic_cells :
    ∀ a : SwapTableCell, a.1 ≠ a.2 → swapPhaseSectorCells false a = {a} := by
  decide

/-- The fields identify the ordered matrix unit, its relative neutral
character, its marked circle exponent, temporal ranks and spatial quadratic. The
Boolean distinguishes the two actual ordinary Gram classes. -/
structure ChargedPhaseSectorRow where
  cell : SwapTableCell
  relativeWeight : ℤ × ℤ × ℤ
  hyperchargeWeight : ℤ
  temporalRanks : ℕ × ℕ
  oppositeGramClasses : Bool
  spatialIncidences : ℕ × ℕ × ℕ
  deriving Repr, DecidableEq

def chargedPhaseSectorRow (a : SwapTableCell) : ChargedPhaseSectorRow :=
  { cell := a
    relativeWeight := phaseFundamentalWeight a
    hyperchargeWeight := rootedRecordCharge a
    temporalRanks := (if a.1 = 0 then 1 else 0, if a.2 = 0 then 1 else 0)
    oppositeGramClasses := receivingSwapSide a.1 != receivingSwapSide a.2
    spatialIncidences :=
      let count (i : Fin 3) := swapPhaseIncidence (swapPhaseSectorCells false a) i.succ
      (count 0, count 1, count 2) }

def chargedPhaseSectorRows : List ChargedPhaseSectorRow :=
  phaseFundamentalRows.map fun r => chargedPhaseSectorRow r.1

theorem chargedPhaseSectorRows_count :
    chargedPhaseSectorRows.length = 12 ∧
      (chargedPhaseSectorRows.map ChargedPhaseSectorRow.relativeWeight).Nodup := by
  decide

/-- The coefficient and incidence fields evaluate the three quadratic levels
using the same unitary parent, with no separately chosen mass scale. -/
noncomputable def chargedPhaseSectorLevel (z : unitary ℂ) (r : ChargedPhaseSectorRow)
    (i : Fin 3) : ℝ :=
  (if r.oppositeGramClasses then swapPhaseWeightCross z else swapPhaseWeightWithin z) *
    (![r.spatialIncidences.1, r.spatialIncidences.2.1, r.spatialIncidences.2.2] i : ℕ)

theorem chargedPhaseSectorLevel_nonneg (z : unitary ℂ) (r : ChargedPhaseSectorRow)
    (i : Fin 3) : 0 ≤ chargedPhaseSectorLevel z r i := by
  unfold chargedPhaseSectorLevel
  apply mul_nonneg _ (Nat.cast_nonneg _)
  split
  · exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)
  · exact Complex.normSq_nonneg _

theorem diagonal_mul_phaseSingleton (g : SwapTableCell → ℂ) (a : SwapTableCell) :
    Matrix.diagonal g * swapPhaseCellProjector {a} = g a • swapPhaseCellProjector {a} := by
  rw [swapPhaseCellProjector, Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_smul]
  apply congrArg Matrix.diagonal
  funext b
  by_cases h : b = a
  · subst b
    simp
  · simp [h]

private theorem swapPhaseSingleton_quadratic (z : unitary ℂ) (a : SwapTableCell) :
    stationaryGeneralSectorSpatialQuadratic (spatialSwapParent z) (swapPhaseCellProjector {a}) =
      Matrix.diagonal (fun i : Fin 3 => (swapPhaseCellWeight z a : ℂ) *
        swapPhaseIncidence {a} i.succ) := by
  classical
  let V := spatialSwapParent z
  let P := swapPhaseCellProjector {a}
  let c (p : Fin 6) := stationaryGramDiagonalTest V (.inr (.inr p)) a - 1
  let S (p : Fin 6) := P * stationaryOrientedDefect V p
  have hpoint (p : Fin 6) (i j : Fin 4) :
      (∑ b : SwapTableCell,
        ((act (S p) (E b.1 b.2))ᴴ * act (S p) (E b.1 b.2) +
          act (S p) (E b.1 b.2) * (act (S p) (E b.1 b.2))ᴴ)) i j =
        (Complex.normSq (c p) : ℂ) *
          (if i = j then (swapPhaseIncidence {a} i : ℂ) else 0) := by
    let g : StationaryGramGenerator := .inr (.inr p)
    have hd : stationaryOrientedDefect V p =
        Matrix.diagonal (fun b => stationaryGramDiagonalTest V g b - 1) := by
      have hone : Matrix.diagonal (fun _ : SwapTableCell => (1 : ℂ)) =
          (1 : BoundaryDefect) := Matrix.diagonal_one'
      rw [← Matrix.diagonal_sub, hone]
      exact congrArg (fun A : BoundaryDefect => A - 1)
        (stationaryGramAction_diagonal V (spatialSwapParent_unitary z)
          (spatialSwapPlaquette_isDiagonal z) g)
    have hS : S p = c p • P := by
      change swapPhaseCellProjector {a} * stationaryOrientedDefect V p =
        c p • swapPhaseCellProjector {a}
      simp only [hd, swapPhaseCellProjector, Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_smul]
      exact congrArg Matrix.diagonal (funext fun b => by
        by_cases h : b = a <;> simp [h, c, g, smul_eq_mul])
    have hPstar : Pᴴ = P := by simp [P, swapPhaseCellProjector, Matrix.diagonal_conjTranspose]
    have hPprod : P * P = P := by
      change Matrix.diagonal _ * swapPhaseCellProjector {a} = _
      rw [diagonal_mul_phaseSingleton]
      simp [P]
    have hSS : S p * (S p)ᴴ = (Complex.normSq (c p) : ℂ) • P := by
      rw [hS, Matrix.conjTranspose_smul, hPstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        hPprod, Complex.normSq_eq_conj_mul_self, mul_comm (c p)]
      rfl
    rw [Finset.sum_add_distrib, Matrix.add_apply, matrixUnit_rightGram_eq,
      matrixUnit_leftGram_eq, hSS]
    simp only [Matrix.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    congr 1
    by_cases hij : i = j
    · subst j
      have count (m : Fin 4 → Prop) [DecidablePred m] :
          (∑ b : Fin 4, if m b then (1 : ℂ) else 0) = ↑(Finset.univ.filter m).card := by
        rw [← Finset.sum_filter]
        simp
      simp only [P, swapPhaseCellProjector, Matrix.diagonal_apply_eq, swapPhaseIncidence,
        ite_true, Nat.cast_add]
      rw [count, count, add_comm]
    · simp [P, swapPhaseCellProjector, hij, Ne.symm hij]
  ext i j
  have hweight : (∑ p : Fin 6, (Complex.normSq (c p) : ℂ)) = (swapPhaseCellWeight z a : ℂ) := by
    exact_mod_cast swapPhase_weight_eq z a
  calc
    _ = ∑ p : Fin 6, (∑ b : SwapTableCell,
        ((act (S p) (E b.1 b.2))ᴴ * act (S p) (E b.1 b.2) +
          act (S p) (E b.1 b.2) * (act (S p) (E b.1 b.2))ᴴ)) i.succ j.succ := by
      simp only [stationaryGeneralSectorSpatialQuadratic, stationarySpatialRestriction,
        quadraticDefectMatrix, Fintype.sum_prod_type, Matrix.sum_apply,
        stationaryGeneralSectorDefectSample, standardBoundaryMatrixUnit, E, S, P, V]
    _ = _ := by
      simp_rw [hpoint]
      by_cases h : i = j
      · subst j
        simp [← Finset.sum_mul, hweight]
      · simp [h]

theorem swapPhaseCharacter_refines (quarterTurn : Bool) (a : SwapTableCell) (ha : a.1 ≠ a.2) :
    (swapPhaseSectorCells quarterTurn a).filter
      (fun b => phaseFundamentalWeight b = phaseFundamentalWeight a) = {a} := by
  have h : ∀ q b, b.1 ≠ b.2 →
      (swapPhaseSectorCells q b).filter
        (fun c => phaseFundamentalWeight c = phaseFundamentalWeight b) = {b} := by decide
  exact h quarterTurn a ha

/-- Full neutral characters resolve the original retained rows, including
the two merged rows at the quarter turns of the squared phase. -/
theorem swapPhaseChargeProjector_from_retainedSector (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1)
    (quarterTurn : Bool) (hquarter : (z ^ (2 : ℕ)) ^ (4 : ℕ) = 1 ↔ quarterTurn = true)
    (a : SwapTableCell) (ha : a.1 ≠ a.2) :
    let C := swapPhaseSectorCells quarterTurn a
    stationaryGramDiagonalSector (spatialSwapParent z) a = swapPhaseCellProjector C ∧
      swapPhaseCellProjector C ∈ stationaryGramDiagonalDefectSectors (spatialSwapParent z) ∧
      swapPhaseCellProjector (C.filter (fun b => phaseFundamentalWeight b =
        phaseFundamentalWeight a)) = swapPhaseCellProjector {a} := by
  intro C
  refine ⟨swapPhaseProjector_exact z hz quarterTurn hquarter a, ?_, ?_⟩
  · rw [swapPhaseRetainedRows_exact z hz quarterTurn hquarter]
    apply Finset.mem_image.mpr
    refine ⟨C, ?_, rfl⟩
    unfold swapPhaseRetainedRows
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  · exact congrArg swapPhaseCellProjector (swapPhaseCharacter_refines quarterTurn a ha)

theorem rootedRecordHypercharge_singleton (a : SwapTableCell) :
    rootedRecordHypercharge * swapPhaseCellProjector {a} =
      (rootedRecordCharge a : ℂ) • swapPhaseCellProjector {a} := by
  rw [rootedRecordHypercharge_diagonal]
  exact diagonal_mul_phaseSingleton _ a

theorem chargedPhaseSector_temporalRanks (a : SwapTableCell) :
    let P := swapPhaseCellProjector {a}
    let r := chargedPhaseSectorRow a
    (twoSided rootedTemporalProjector 1 * P).rank = r.temporalRanks.1 ∧
      (twoSided 1 rootedTemporalProjector * P).rank = r.temporalRanks.2 := by
  intro P r
  have hone : (1 : BoundaryMatrix) = Matrix.diagonal (fun _ : Fin 4 => (1 : ℂ)) :=
    Matrix.diagonal_one'.symm
  have hl : twoSided rootedTemporalProjector 1 =
      Matrix.diagonal (fun b : SwapTableCell => if b.1 = 0 then (1 : ℂ) else 0) := by
    conv_lhs => rw [twoSided, rootedTemporalProjector, hone]
    simp only [Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal, mul_one]
  have hr : twoSided 1 rootedTemporalProjector =
      Matrix.diagonal (fun b : SwapTableCell => if b.2 = 0 then (1 : ℂ) else 0) := by
    conv_lhs => rw [twoSided, rootedTemporalProjector, hone]
    simp only [Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal, one_mul]
  constructor
  · rw [hl, show P = swapPhaseCellProjector {a} from rfl, diagonal_mul_phaseSingleton]
    by_cases h : a.1 = 0 <;> simp [r, chargedPhaseSectorRow, h, swapPhaseCellProjector_rank]
  · rw [hr, show P = swapPhaseCellProjector {a} from rfl, diagonal_mul_phaseSingleton]
    by_cases h : a.2 = 0 <;> simp [r, chargedPhaseSectorRow, h, swapPhaseCellProjector_rank]

theorem chargedPhaseSectorWeight_eq_temporalRanks (a : SwapTableCell) :
    let r := chargedPhaseSectorRow a
    r.hyperchargeWeight = (r.temporalRanks.2 : ℤ) - (r.temporalRanks.1 : ℤ) := by
  intro r
  by_cases hl : a.1 = 0 <;> by_cases hr : a.2 = 0 <;>
    norm_num [r, chargedPhaseSectorRow, rootedRecordCharge, hl, hr]

private theorem chargedPhaseSectorLevel_from_row (z : unitary ℂ)
    (a : SwapTableCell) (ha : a.1 ≠ a.2) (i : Fin 3) :
    chargedPhaseSectorLevel z (chargedPhaseSectorRow a) i =
      swapPhaseCellWeight z a * swapPhaseIncidence (swapPhaseSectorCells false a) i.succ := by
  rw [chargedPhaseSectorLevel, swapPhaseCellWeight_cases z a]
  have h :
      ![(chargedPhaseSectorRow a).spatialIncidences.1,
        (chargedPhaseSectorRow a).spatialIncidences.2.1,
        (chargedPhaseSectorRow a).spatialIncidences.2.2] i =
        swapPhaseIncidence (swapPhaseSectorCells false a) i.succ := by
    fin_cases i <;> rfl
  rw [h]
  simp only [chargedPhaseSectorRow, ha, ite_false]
  by_cases he : receivingSwapSide a.1 = receivingSwapSide a.2 <;> simp [he]

theorem chargedPhaseSectorRow_refinedRoots (z : unitary ℂ)
    (a : SwapTableCell) (ha : a.1 ≠ a.2) :
    let level (i : Fin 3) := chargedPhaseSectorLevel z (chargedPhaseSectorRow a) i
    (stationaryGeneralSectorSpatialQuadratic (spatialSwapParent z)
      (swapPhaseCellProjector {a})).charpoly.roots =
        {(level 0 : ℂ), (level 1 : ℂ), (level 2 : ℂ)} := by
  intro level
  have he (i : Fin 3) : (level i : ℂ) =
      (swapPhaseCellWeight z a : ℂ) * swapPhaseIncidence {a} i.succ := by
    dsimp only [level]
    rw [chargedPhaseSectorLevel_from_row z a ha i, swapPhase_generic_cells a ha]
    push_cast
    rfl
  rw [swapPhaseSingleton_quadratic]
  simp_rw [← he]
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
  rw [Polynomial.roots_mul
    (mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))
      (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _))]
  simp [Polynomial.roots_X_sub_C]

/-- The actual stationary projector, its one common marked charge, all
three quadratic levels with multiplicity, and their spectral masses. -/
theorem chargedPhaseSectorRow_verified (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (4 : ℕ) ≠ 1) (a : SwapTableCell) (ha : a.1 ≠ a.2) :
    let P := swapPhaseCellProjector {a}
    let r := chargedPhaseSectorRow a
    let level (i : Fin 3) := chargedPhaseSectorLevel z r i
    P ∈ stationaryGramDiagonalDefectSectors (spatialSwapParent z) ∧ P.rank = 1 ∧
      rootedRecordHypercharge * P = (r.hyperchargeWeight : ℂ) • P ∧
      (stationaryGeneralSectorSpatialQuadratic (spatialSwapParent z) P).charpoly.roots =
        {(level 0 : ℂ), (level 1 : ℂ), (level 2 : ℂ)} ∧
      ∀ i, massFromQuadraticLevel (level i) ^ 2 = level i := by
  intro P r level
  have hz2 : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1 := by
    intro h
    apply hz
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h, one_pow]
  have hquarter : (z ^ (2 : ℕ)) ^ (4 : ℕ) = 1 ↔ false = true := by simp [hz]
  have hcell := swapPhase_generic_cells a ha
  refine ⟨?_, ?_, rootedRecordHypercharge_singleton a, ?_, ?_⟩
  · have hr := (swapPhaseChargeProjector_from_retainedSector z hz2 false hquarter a ha).2.1
    simpa only [hcell] using hr
  · simp [P, swapPhaseCellProjector_rank]
  · exact chargedPhaseSectorRow_refinedRoots z a ha
  · intro i
    exact massFromQuadraticLevel_sq _ (chargedPhaseSectorLevel_nonneg z r i)

/-- An exact generic phase example for evaluating the charged table. -/
noncomputable def rationalSwapPhase : unitary ℂ :=
  ⟨circlePhase (4 / 5) (3 / 5),
    Unitary.mem_iff_star_mul_self.mpr (circlePhase_star_mul _ _ (by norm_num))⟩

theorem rationalSwapPhase_generic : (rationalSwapPhase ^ (2 : ℕ)) ^ (4 : ℕ) ≠ 1 := by
  intro h
  have hre := congrArg (fun z : unitary ℂ => (z : ℂ).re) h
  norm_num [SubmonoidClass.coe_pow, rationalSwapPhase, circlePhase, pow_succ,
    Complex.mul_re, Complex.mul_im] at hre

theorem rationalSwapPhase_levelWeights :
    swapPhaseWeightCross rationalSwapPhase = 72 / 25 ∧
      swapPhaseWeightWithin rationalSwapPhase = 2304 / 625 := by
  norm_num [swapPhaseWeightCross, swapPhaseWeightWithin, SubmonoidClass.coe_pow,
    rationalSwapPhase, circlePhase, Complex.normSq_apply, pow_succ,
    Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]

theorem quarterTurnSwapPhase_levelWeights (z : unitary ℂ)
    (h : (z : ℂ) ^ 2 = Complex.I ∨ (z : ℂ) ^ 2 = -Complex.I) :
    swapPhaseWeightCross z = 4 ∧ swapPhaseWeightWithin z = 4 := by
  rcases h with h | h <;>
    simp only [swapPhaseWeightCross, swapPhaseWeightWithin, SubmonoidClass.coe_pow, h] <;>
    norm_num [Complex.I_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]

theorem rationalSwapPhase_spectralMasses :
    massFromQuadraticLevel (72 / 25) = 6 * Real.sqrt 2 / 5 ∧
      massFromQuadraticLevel (2304 / 625) = 48 / 25 := by
  have h : (Real.sqrt (2 : ℝ)) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 72 / 25)]
    rw [div_pow, mul_pow, h]
    norm_num
  · apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2304 / 625)]
    norm_num

def chargedRationalPhaseLevel (r : ChargedPhaseSectorRow) (i : Fin 3) : ℚ :=
  (if r.oppositeGramClasses then 72 / 25 else 2304 / 625) *
    (![r.spatialIncidences.1, r.spatialIncidences.2.1, r.spatialIncidences.2.2] i : ℕ)

theorem chargedRationalPhaseLevel_eq (r : ChargedPhaseSectorRow) (i : Fin 3) :
    chargedPhaseSectorLevel rationalSwapPhase r i = (chargedRationalPhaseLevel r i : ℝ) := by
  rw [chargedPhaseSectorLevel, chargedRationalPhaseLevel, Rat.cast_mul, Rat.cast_natCast,
    rationalSwapPhase_levelWeights.1, rationalSwapPhase_levelWeights.2]
  split <;> norm_num

def chargedRationalPhaseRows :
    List (SwapTableCell × (ℤ × ℤ × ℤ) × ℤ × (ℕ × ℕ) × List ℚ) :=
  chargedPhaseSectorRows.map fun r =>
    (r.cell, r.relativeWeight, r.hyperchargeWeight, r.temporalRanks,
      (List.finRange 3).map (chargedRationalPhaseLevel r))














end BoundaryV2
