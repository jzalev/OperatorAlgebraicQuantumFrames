module
public import PartIVChargeResolutionV2
public import PartIVBranchSectorV2
public import PartIVChargedSectorRowsV2
@[expose] public section

/-! The neutral commutant of the six stationary signature resolutions.
The calculation uses the carrier Gram observables of IV.1(vi). -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

/-- Commutation with every signature projector of the six ordinary Gram
resolutions is precisely commutation with their six Hermitian observables. -/
theorem stationaryFaceSignatures_commute_iff (V H : BoundaryMatrix) :
    (∀ p (q : ℝ), Commute H (hermitianSpectralProjector (stationaryFaceHermitian V p) q)) ↔
      ∀ p, Commute H (stationaryFaceGram V p) := by
  constructor
  · intro h p
    let hA := stationaryFaceHermitian V p
    have hsum : (∑ q ∈ Finset.univ.image hA.eigenvalues,
        (q : ℂ) • hermitianSpectralProjector hA q) = stationaryFaceGram V p :=
      (hermitianSpectralProjector_weighted_sum hA (fun q => (q : ℂ))).trans
        hA.spectral_theorem.symm
    rw [← hsum]
    apply Commute.sum_right
    intro q _
    change H * ((q : ℂ) • hermitianSpectralProjector hA q) =
      ((q : ℂ) • hermitianSpectralProjector hA q) * H
    rw [Matrix.mul_smul, Matrix.smul_mul, (h p q).eq]
  · intro h p q
    exact commute_hermitianChargeProjector (stationaryFaceHermitian V p) (h p) q

/-- Four times the first four actual Gram observables, in the common
boundary coordinate system before the Pauli change of basis. -/
private def fullSignatureGramNumerator : Fin 4 → BoundaryMatrix :=
  ![Matrix.diagonal ![16, 32, 16, 32],
    !![28, -2 + 2 * Complex.I, 0, -2 + 2 * Complex.I;
       -2 - 2 * Complex.I, 32, 2 + 2 * Complex.I, 0;
       0, 2 - 2 * Complex.I, 28, -2 + 2 * Complex.I;
       -2 - 2 * Complex.I, 0, -2 - 2 * Complex.I, 32],
    !![24, -8 * Complex.I, 0, 0;
       8 * Complex.I, 24, 0, 0;
       0, 0, 24, 8;
       0, 0, 8, 24],
    !![24, 8, 0, 0;
       8, 24, 0, 0;
       0, 0, 24, -8 * Complex.I;
       0, 0, 8 * Complex.I, 24]]

set_option maxHeartbeats 3500000 in
private theorem fullSignatureGramNumerator_eq (p : Fin 4) :
    fullSignatureGramNumerator p =
      (4 : ℂ) • faceGramFromUnitary (stationaryParentPlaquette stationaryFullParent
        (Fin.castLE (by decide : 4 ≤ 6) p)) := by
  rw [stationaryFullParent_plaquette_eq_explicit]
  fin_cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [fullSignatureGramNumerator, faceGramFromUnitary, stationaryFullPlaquetteExplicit,
      Matrix.trace, Fin.sum_univ_four, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
      Matrix.one_apply, Fin.castLE, Matrix.sub_apply, Matrix.smul_apply, Complex.star_def,
      Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply]

set_option maxHeartbeats 800000 in
private theorem fullSignatureGramNumerator_commute_scalar (H : BoundaryMatrix)
    (h : ∀ p, Commute H (fullSignatureGramNumerator p)) :
    H = H 0 0 • (1 : BoundaryMatrix) := by
  let d : Fin 4 → ℂ := ![16, 32, 16, 32]
  have hD : Commute H (Matrix.diagonal d) := h 0
  have hz (i j : Fin 4) (hne : d j ≠ d i) : H i j = 0 := by
    have he := congrArg (fun A : BoundaryMatrix => A i j) hD.eq
    change (H * Matrix.diagonal d) i j = (Matrix.diagonal d * H) i j at he
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have he' : H i j * (d j - d i) = 0 := by
      rw [mul_sub, he, mul_comm (d i), sub_self]
    exact (mul_eq_zero.mp he').resolve_right (sub_ne_zero.mpr hne)
  have h01 := hz 0 1 (by norm_num [d])
  have h03 := hz 0 3 (by norm_num [d])
  have h10 := hz 1 0 (by norm_num [d])
  have h12 := hz 1 2 (by norm_num [d])
  have h21 := hz 2 1 (by norm_num [d])
  have h23 := hz 2 3 (by norm_num [d])
  have h30 := hz 3 0 (by norm_num [d])
  have h32 := hz 3 2 (by norm_num [d])
  have entry (p : Fin 4) (i j : Fin 4) :
      (∑ k, H i k * fullSignatureGramNumerator p k j) =
        ∑ k, fullSignatureGramNumerator p i k * H k j := by
    simpa only [Matrix.mul_apply] using congrArg (fun A : BoundaryMatrix => A i j) (h p).eq
  have e2_03 := entry 2 0 3
  have e3_12 := entry 3 1 2
  have e2_21 := entry 2 2 1
  have e3_30 := entry 3 3 0
  have e3_01 := entry 3 0 1
  have e2_23 := entry 2 2 3
  have e1_03 := entry 1 0 3
  norm_num [fullSignatureGramNumerator, Fin.sum_univ_four, h01, h03, h10, h12, h21, h23,
    h30, h32] at e2_03 e3_12 e2_21 e3_30 e3_01 e2_23 e1_03
  have h02 : H 0 2 = 0 := by
    linear_combination (e2_03 - e3_12) / 16
  have h31 : H 3 1 = 0 := by
    linear_combination (e3_30 - e2_21) / 16
  have h13 : H 1 3 = 0 := by
    have he : Complex.I * H 1 3 = 0 := by linear_combination e2_03 / 8 - h02
    exact (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  have h20 : H 2 0 = 0 := by
    have he : Complex.I * H 2 0 = 0 := by linear_combination -e2_21 / 8 - h31
    exact (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  have h11 : H 1 1 = H 0 0 := by linear_combination -e3_01 / 8
  have h33 : H 3 3 = H 2 2 := by linear_combination -e2_23 / 8
  have h22 : H 2 2 = H 0 0 := by
    have he : (-2 + 2 * Complex.I) * (H 2 2 - H 0 0) = 0 := by
      linear_combination -e1_03 + (-2 + 2 * Complex.I) * (h02 - h13 - h33)
    have hne : (-2 + 2 * Complex.I : ℂ) ≠ 0 := by
      intro hzero
      have hr := congrArg Complex.re hzero
      norm_num [Complex.mul_re] at hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hne)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [h01, h02, h03, h10, h11, h12, h13,
      h20, h21, h22, h23, h30, h31, h32, h33]

/-- The actual six signature resolutions for the full parent have scalar
ordinary commutant. No condition on preserving individual defect maps is
used in this computation. -/
theorem stationaryFullSignatureCommutant_eq_scalar (H : BoundaryMatrix) :
    (∀ p (q : ℝ), Commute H
      (hermitianSpectralProjector (stationaryFaceHermitian stationaryFullParent p) q)) ↔
      ∃ z : ℂ, H = z • (1 : BoundaryMatrix) := by
  rw [stationaryFaceSignatures_commute_iff]
  constructor
  · intro h
    let U := windowPauliFrame
    let K := adjointAction U H
    have hU : IsMatrixUnitary U := windowPauliFrame_unitary
    have hK (p : Fin 4) : Commute K (fullSignatureGramNumerator p) := by
      let q : Fin 6 := Fin.castLE (by decide : 4 ≤ 6) p
      have he := congrArg (adjointAction U) (h q).eq
      rw [adjointAction_mul_of_unitary U _ _ hU, adjointAction_mul_of_unitary U _ _ hU] at he
      have hg : adjointAction U (stationaryFaceGram stationaryFullParent q) =
          faceGramFromUnitary (stationaryParentPlaquette stationaryFullParent q) := by
        rw [stationaryFaceGram_formula _ stationaryFullParent_unitary q]
        change adjointAction U (faceGramFromUnitary
          (stationaryPauliParentPlaquette stationaryFullParent q)) = _
        rw [faceGramFromUnitary_reframe U _ hU, stationaryPauliParentPlaquette_eq]
        change faceGramFromUnitary (adjointAction U
          (adjointAction Uᴴ (stationaryParentPlaquette stationaryFullParent q))) = _
        rw [adjointAction_comp, hU.2]
        simp [adjointAction]
      rw [hg] at he
      change K * fullSignatureGramNumerator p = fullSignatureGramNumerator p * K
      rw [fullSignatureGramNumerator_eq, Matrix.mul_smul, Matrix.smul_mul, he]
    have hscalar := fullSignatureGramNumerator_commute_scalar K hK
    refine ⟨K 0 0, ?_⟩
    have he := congrArg (adjointAction Uᴴ) hscalar
    change adjointAction Uᴴ (adjointAction U H) =
      adjointAction Uᴴ ((K 0 0) • (1 : BoundaryMatrix)) at he
    rw [adjointAction_comp, hU.1] at he
    simpa [adjointAction, Matrix.mul_smul, Matrix.smul_mul, hU.1] using he
  · rintro ⟨z, rfl⟩ p
    change _ * _ = _ * _
    simp

private theorem leftGramSlice_commutes (T : BoundaryDefect) (A : BoundaryMatrix)
    (h : Commute T (twoSided A 1)) (b d : Fin 4) :
    Commute (Matrix.of (fun i j : Fin 4 => T (i, b) (j, d))) A := by
  change _ * _ = _ * _
  ext i j
  have he := congrArg (fun M : BoundaryDefect => M (i, b) (j, d)) h.eq
  simpa [twoSided, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul,
    mul_assoc] using he

private theorem rightGramSlice_commutes (T : BoundaryDefect) (A : BoundaryMatrix)
    (h : Commute T (twoSided 1 A)) (a c : Fin 4) :
    Commute (Matrix.of (fun i j : Fin 4 => T (a, j) (c, i))) A := by
  change _ * _ = _ * _
  ext i j
  have he := congrArg (fun M : BoundaryDefect => M (a, j) (c, i)) h.eq.symm
  fin_cases a <;> fin_cases c <;>
    simpa [twoSided, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
      Fin.sum_univ_four, mul_ite, ite_mul, mul_assoc, mul_comm] using he

/-- The same signature computation on the operator space, with no
assumption that the tested superoperator arises from an ordinary adjoint. -/
theorem stationaryFullSignatureSupercommutant_eq_scalar (T : BoundaryDefect) :
    (∀ p q x y, Commute T (stationaryGramCorner stationaryFullParent p q x y)) ↔
      ∃ z : ℂ, T = z • (1 : BoundaryDefect) := by
  constructor
  · intro h
    obtain ⟨hL, hR⟩ := stationaryGramActions_commute_of_corners stationaryFullParent T h
    have left (b d : Fin 4) : ∃ z : ℂ,
        Matrix.of (fun i j : Fin 4 => T (i, b) (j, d)) = z • (1 : BoundaryMatrix) := by
      apply (stationaryFullSignatureCommutant_eq_scalar _).mp
      apply (stationaryFaceSignatures_commute_iff _ _).mpr
      intro p
      exact leftGramSlice_commutes _ _ (hL p) b d
    have right (a c : Fin 4) : ∃ z : ℂ,
        Matrix.of (fun i j : Fin 4 => T (a, j) (c, i)) = z • (1 : BoundaryMatrix) := by
      apply (stationaryFullSignatureCommutant_eq_scalar _).mp
      apply (stationaryFaceSignatures_commute_iff _ _).mpr
      intro p
      exact rightGramSlice_commutes _ _ (hR p) a c
    refine ⟨T (0, 0) (0, 0), ?_⟩
    ext ⟨a, b⟩ ⟨c, d⟩
    obtain ⟨zL, hleft⟩ := left b d
    obtain ⟨zR, hright⟩ := right 0 0
    have xL := congrArg (fun A : BoundaryMatrix => A a c) hleft
    have xL0 := congrArg (fun A : BoundaryMatrix => A 0 0) hleft
    have xR := congrArg (fun A : BoundaryMatrix => A d b) hright
    have xR0 := congrArg (fun A : BoundaryMatrix => A 0 0) hright
    by_cases ha : a = c
    · subst c
      have hA : T (a, b) (a, d) = zL := by simpa using xL
      have h0 : T (0, b) (0, d) = zL := by simpa using xL0
      have hZ : T (0, 0) (0, 0) = zR := by simpa using xR0
      rw [hA.trans h0.symm, hZ]
      simpa [Matrix.one_apply, eq_comm] using xR
    · simpa [Matrix.one_apply, Matrix.smul_apply, ha] using xL
  · rintro ⟨z, rfl⟩ p q x y
    exact (Commute.one_left _).smul_left z

theorem stationaryFull_unitalSignatureAction_eq_identity (T : BoundaryDefect)
    (h : ∀ p q x y, Commute T (stationaryGramCorner stationaryFullParent p q x y))
    (hI : act T (1 : BoundaryMatrix) = 1) : T = 1 := by
  obtain ⟨z, rfl⟩ := (stationaryFullSignatureSupercommutant_eq_scalar T).mp h
  have he := congrArg (fun X : BoundaryMatrix => X 0 0) hI
  have hz : z = 1 := by
    simpa [act, vec, Matrix.smul_mulVec, Matrix.one_apply_eq] using he
  simp [hz]

def swapSignaturePhaseAt (u : unitary ℂ) (i : Fin 4) : unitary ℂ :=
  if receivingSwapSide i then u else 1

/-- The relative phase of the two signature blocks. The common phase is
fixed on the signature block containing the temporal line. -/
def swapSignatureNeutralPhase : unitary ℂ →* Matrix.unitaryGroup (Fin 4) ℂ where
  toFun u := ⟨Matrix.diagonal fun i => (swapSignaturePhaseAt u i : ℂ), by
    rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
    exact fun i => (swapSignaturePhaseAt u i).prop⟩
  map_one' := Subtype.ext (by simp [swapSignaturePhaseAt])
  map_mul' u v := Subtype.ext (by
    simp only [Submonoid.coe_mul, Matrix.diagonal_mul_diagonal']
    apply congrArg Matrix.diagonal
    funext i
    cases h : receivingSwapSide i <;> simp [swapSignaturePhaseAt, h, Submonoid.coe_mul])

/-- Every normalized unitary in the center of the swap-phase signature
commutant is uniquely the displayed relative phase. -/
theorem swapPhaseSignatureCenter_normalized_unitary_iff (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1) (G : Matrix.unitaryGroup (Fin 4) ℂ) :
    ((∀ H : BoundaryMatrix,
      (∀ p, Commute H (stationaryFaceGram (spatialSwapParent z) p)) →
        Commute (G : BoundaryMatrix) H) ∧ (G : BoundaryMatrix) 0 0 = 1) ↔
      ∃! u : unitary ℂ, G = swapSignatureNeutralPhase u := by
  have h0 : receivingSwapSide (0 : Fin 4) = false := by decide
  have h1 : receivingSwapSide (1 : Fin 4) = true := by decide
  constructor
  · rintro ⟨h, ht⟩
    obtain ⟨g, hg, _⟩ := (swapPhaseSignatureCenter_iff z hz (G : BoundaryMatrix)).mp h
    have hg0 : g false = 1 := by
      have he := congrArg (fun A : BoundaryMatrix => A 0 0) hg
      simpa [h0, ht] using he.symm
    have hu := Matrix.UnitaryGroup.star_mul_self G
    change (G : BoundaryMatrix)ᴴ * (G : BoundaryMatrix) = 1 at hu
    have hunit : star (g true) * g true = 1 := by
      rw [hg, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal'] at hu
      simpa [h1] using congrArg (fun A : BoundaryMatrix => A 1 1) hu
    let u : unitary ℂ := ⟨g true, Unitary.mem_iff_star_mul_self.mpr hunit⟩
    have he : G = swapSignatureNeutralPhase u := by
      apply Subtype.ext
      change (G : BoundaryMatrix) = Matrix.diagonal (fun i => (swapSignaturePhaseAt u i : ℂ))
      rw [hg]
      apply congrArg Matrix.diagonal
      funext i
      cases hs : receivingSwapSide i <;> simp [swapSignaturePhaseAt, hs, u, hg0]
    refine ⟨u, he, fun v hv => ?_⟩
    apply Subtype.ext
    have hvu := congrArg (fun A : Matrix.unitaryGroup (Fin 4) ℂ => (A : BoundaryMatrix) 1 1)
      (hv.symm.trans he)
    simpa [swapSignatureNeutralPhase, swapSignaturePhaseAt, h1] using hvu
  · rintro ⟨u, rfl, _⟩
    constructor
    · intro H h
      have hblock := (swapPhaseSignatureCommutant_iff z hz H).mp h
      let D := Matrix.diagonal (fun i => (swapSignaturePhaseAt u i : ℂ))
      change D * H = H * D
      ext i j
      dsimp only [D]
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
      by_cases hij : receivingSwapSide i = receivingSwapSide j
      · simp [swapSignaturePhaseAt, hij, mul_comm]
      · simp [hblock i j hij]
    · simp [swapSignatureNeutralPhase, swapSignaturePhaseAt, h0]

def swapSignatureCharge (a : SwapTableCell) : ℤ :=
  (if receivingSwapSide a.1 then 1 else 0) - (if receivingSwapSide a.2 then 1 else 0)

def swapSignatureChargeOperator : BoundaryDefect :=
  windowAdjointGenerator (Matrix.diagonal
    (fun i => if receivingSwapSide i then (1 : ℂ) else 0))

theorem swapSignatureChargeOperator_on_row (a : SwapTableCell) :
    swapSignatureChargeOperator * swapPhaseCellProjector {a} =
      (swapSignatureCharge a : ℂ) • swapPhaseCellProjector {a} := by
  have hone : (1 : BoundaryMatrix) = Matrix.diagonal (fun _ : Fin 4 => (1 : ℂ)) :=
    Matrix.diagonal_one'.symm
  have hd : swapSignatureChargeOperator = Matrix.diagonal
      (fun b : SwapTableCell => (swapSignatureCharge b : ℂ)) := by
    conv_lhs => rw [swapSignatureChargeOperator, windowAdjointGenerator, twoSided, twoSided, hone]
    rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal,
      Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_sub]
    apply congrArg Matrix.diagonal
    funext b
    cases hl : receivingSwapSide b.1 <;> cases hr : receivingSwapSide b.2 <;>
      norm_num [swapSignatureCharge, hl, hr]
  rw [hd, diagonal_mul_phaseSingleton]

theorem swapSignatureCharge_on_row (u : unitary ℂ) (a : SwapTableCell) :
    barredUnitary (swapSignatureNeutralPhase u : BoundaryMatrix) * swapPhaseCellProjector {a} =
      ((u ^ swapSignatureCharge a : unitary ℂ) : ℂ) • swapPhaseCellProjector {a} := by
  have hp (i : Fin 4) : swapSignaturePhaseAt u i =
      u ^ (if receivingSwapSide i then (1 : ℤ) else 0) := by
    cases h : receivingSwapSide i <;> simp [swapSignaturePhaseAt, h]
  change barredUnitary (Matrix.diagonal fun i => (swapSignaturePhaseAt u i : ℂ)) * _ = _
  simp only [barredUnitary, twoSided, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
  rw [diagonal_mul_phaseSingleton]
  congr 1
  simp only [Pi.star_apply]
  rw [← Unitary.coe_star, Unitary.star_eq_inv, ← Submonoid.coe_mul, hp a.1, hp a.2,
    swapSignatureCharge, zpow_sub]

/-- The signature charge and the spectrum concern the very same retained
projector of the fixed stationary window. -/
theorem swapSignatureChargedRow_verified (z : unitary ℂ)
    (hz : (z ^ (2 : ℕ)) ^ (4 : ℕ) ≠ 1) (a : SwapTableCell) (ha : a.1 ≠ a.2) :
    let P := swapPhaseCellProjector {a}
    let level (i : Fin 3) := chargedPhaseSectorLevel z (chargedPhaseSectorRow a) i
    P ∈ stationaryGramDiagonalDefectSectors (spatialSwapParent z) ∧ P.rank = 1 ∧
      swapSignatureChargeOperator * P = (swapSignatureCharge a : ℂ) • P ∧
      (∀ u : unitary ℂ,
        barredUnitary (swapSignatureNeutralPhase u : BoundaryMatrix) * P =
          ((u ^ swapSignatureCharge a : unitary ℂ) : ℂ) • P) ∧
      (stationaryGeneralSectorSpatialQuadratic (spatialSwapParent z) P).charpoly.roots =
        {(level 0 : ℂ), (level 1 : ℂ), (level 2 : ℂ)} := by
  obtain ⟨hP, hRank, _, hRoots, _⟩ := chargedPhaseSectorRow_verified z hz a ha
  exact ⟨hP, hRank, swapSignatureChargeOperator_on_row a, fun u => swapSignatureCharge_on_row u a, hRoots⟩

def swapSignatureChargedRationalRows : List (SwapTableCell × ℤ × List ℚ) :=
  chargedPhaseSectorRows.map fun r =>
    (r.cell, swapSignatureCharge r.cell, (List.finRange 3).map (chargedRationalPhaseLevel r))

private def swapSignatureIntegerRows : List (SwapTableCell × ℤ × Bool × List ℕ) :=
  chargedPhaseSectorRows.map fun r =>
    (r.cell, swapSignatureCharge r.cell, r.oppositeGramClasses,
      (List.finRange 3).map fun i =>
        ![r.spatialIncidences.1, r.spatialIncidences.2.1, r.spatialIncidences.2.2] i)

private theorem swapSignatureIntegerRows_exact : swapSignatureIntegerRows =
    [((0, 1), -1, true, [1, 0, 0]), ((0, 2), -1, true, [0, 1, 0]),
     ((0, 3), 0, false, [0, 0, 1]), ((1, 0), 1, true, [1, 0, 0]),
     ((1, 2), 0, false, [1, 1, 0]), ((1, 3), 1, true, [1, 0, 1]),
     ((2, 0), 1, true, [0, 1, 0]), ((2, 1), 0, false, [1, 1, 0]),
     ((2, 3), 1, true, [0, 1, 1]), ((3, 0), 0, false, [0, 0, 1]),
     ((3, 1), -1, true, [1, 0, 1]), ((3, 2), -1, true, [0, 1, 1])] := by decide

theorem swapSignatureChargedRationalRows_exact :
    swapSignatureChargedRationalRows =
      [((0, 1), -1, [72 / 25, 0, 0]), ((0, 2), -1, [0, 72 / 25, 0]),
       ((0, 3), 0, [0, 0, 2304 / 625]), ((1, 0), 1, [72 / 25, 0, 0]),
       ((1, 2), 0, [2304 / 625, 2304 / 625, 0]), ((1, 3), 1, [72 / 25, 0, 72 / 25]),
       ((2, 0), 1, [0, 72 / 25, 0]), ((2, 1), 0, [2304 / 625, 2304 / 625, 0]),
       ((2, 3), 1, [0, 72 / 25, 72 / 25]), ((3, 0), 0, [0, 0, 2304 / 625]),
       ((3, 1), -1, [72 / 25, 0, 72 / 25]), ((3, 2), -1, [0, 72 / 25, 72 / 25])] := by
  have he : swapSignatureChargedRationalRows =
      swapSignatureIntegerRows.map (fun (a, n, cross, levels) =>
        (a, n, levels.map fun count : ℕ => (if cross then 72 / 25 else 2304 / 625 : ℚ) * (count : ℚ))) := by
    simp only [swapSignatureChargedRationalRows, swapSignatureIntegerRows, List.map_map,
      Function.comp_def]
    rfl
  rw [he, swapSignatureIntegerRows_exact]
  norm_num











end
end BoundaryV2
