module
public import PartIVMiddleBicommutantV2
public import PartIVStationarySpectrumV2
@[expose] public section

/-! # Part IV · Enumeration in the single stationary parent window -/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

/-- The Pauli label after multiplying two Pauli matrices, with the scalar
phase removed. -/
def pauliProductLabel : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

private def pauliProductPhase : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I],
    ![1, -Complex.I, 1, Complex.I], ![1, Complex.I, -Complex.I, 1]]

private theorem pauliProductPhase_unit (a b : Fin 4) :
    star (pauliProductPhase a b) * pauliProductPhase a b = 1 := by
  fin_cases a <;> fin_cases b <;> norm_num [pauliProductPhase, Complex.I_mul_I]

set_option maxHeartbeats 4000000 in
private theorem boundaryWindowBranch_product (a b : Fin 4) :
    boundaryWindowBranch a * boundaryWindowBranch b =
      pauliProductPhase a b • boundaryWindowBranch (pauliProductLabel a b) := by
  simp only [boundaryWindowBranch_eq_explicit]
  fin_cases a <;> fin_cases b <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [boundaryWindowBranchExplicit, pauliProductLabel, pauliProductPhase,
      Matrix.mul_apply, Fin.sum_univ_four, Matrix.smul_apply, Complex.I_mul_I]

private theorem adjointAction_smul_unitPhase
    (z : ℂ) (hz : star z * z = 1) (G X : BoundaryMatrix) :
    adjointAction (z • G) X = adjointAction G X := by
  simp only [adjointAction, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hz, one_smul]

/-- Conjugating by a Pauli branch permutes all four child windows of the
same parent. -/
theorem stationaryBoundaryFourWindow_pauliConjugation
    (V : BoundaryMatrix) (a b : Fin 4) :
    adjointAction (boundaryWindowBranch a) (stationaryBoundaryFourWindow V b) =
      stationaryBoundaryFourWindow V (pauliProductLabel a b) := by
  change adjointAction (boundaryWindowBranch a)
      (adjointAction (boundaryWindowBranch b) V) = _
  rw [adjointAction_comp, boundaryWindowBranch_product,
    adjointAction_smul_unitPhase _ (pauliProductPhase_unit a b)]
  rfl

theorem stationaryPlaquetteMatrix_pauliConjugation
    (V : BoundaryMatrix) (a mu nu : Fin 4) :
    adjointAction (boundaryWindowBranch a) (stationaryPlaquetteMatrix V (mu, nu)) =
      stationaryPlaquetteMatrix V (pauliProductLabel a mu, pauliProductLabel a nu) := by
  unfold stationaryPlaquetteMatrix
  rw [← matrixPlaquette_simultaneousFrameGauge _ _ _ (boundaryWindowBranch_unitary a)]
  simp only [stationaryBoundaryFourWindow_pauliConjugation]


/-- The plaquette algebra is preserved by every Pauli branch conjugation. -/
theorem stationaryPlaquetteAlgebra_pauliConjugation
    (V X : BoundaryMatrix) (a : Fin 4) (hX : X ∈ stationaryPlaquetteAlgebra V) :
    adjointAction (boundaryWindowBranch a) X ∈ stationaryPlaquetteAlgebra V := by
  let K := boundaryWindowBranch a
  have hK : IsMatrixUnitary K := boundaryWindowBranch_unitary a
  change X ∈ StarAlgebra.adjoin ℂ (Set.range (stationaryPlaquetteMatrix V)) at hX
  change adjointAction K X ∈ stationaryPlaquetteAlgebra V
  induction hX using StarAlgebra.adjoin_induction with
  | mem x hx =>
      obtain ⟨⟨mu, nu⟩, rfl⟩ := hx
      dsimp only [K]
      rw [stationaryPlaquetteMatrix_pauliConjugation]
      exact stationaryPlaquetteMatrix_mem_algebra _ _
  | algebraMap z =>
      have hfix : adjointAction K (algebraMap ℂ BoundaryMatrix z) =
          algebraMap ℂ BoundaryMatrix z := by
        rw [Algebra.algebraMap_eq_smul_one]
        simp [adjointAction, hK.2]
      rw [hfix]
      exact (stationaryPlaquetteAlgebra V).algebraMap_mem z
  | add x y _ _ hx hy =>
      have hadd : adjointAction K (x + y) = adjointAction K x + adjointAction K y := by
        simp only [adjointAction, Matrix.mul_add, Matrix.add_mul]
      rw [hadd]
      exact add_mem hx hy
  | mul x y _ _ hx hy =>
      rw [adjointAction_mul_of_unitary K x y hK]
      exact (stationaryPlaquetteAlgebra V).mul_mem hx hy
  | star x _ hx =>
      change adjointAction K xᴴ ∈ stationaryPlaquetteAlgebra V
      have hstar : adjointAction K xᴴ = (adjointAction K x)ᴴ := by
        simp only [adjointAction, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, mul_assoc]
      rw [hstar]
      exact star_mem hx

private theorem scalar_idempotent_of_multiply
    (A P : BoundaryMatrix) (a : ℂ) (hA : A * A = A) (hP : P ≠ 0)
    (ha : A * P = a • P) : a = 0 ∨ a = 1 := by
  have heq : (a * a) • P = a • P := by
    calc
      (a * a) • P = a • (A * P) := by rw [ha, smul_smul]
      _ = A * (A * P) := by rw [ha, Matrix.mul_smul, ha]
      _ = a • P := by rw [← mul_assoc, hA, ha]
  have hzero : (a * a - a) • P = 0 := by rw [sub_smul, heq, sub_self]
  exact scalar_idempotent_zero_or_one a
    (sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hP))

private theorem twoScalar_idempotent_cases
    (A P : BoundaryMatrix) (hA : A * A = A) (hA0 : A ≠ 0) (hA1 : A ≠ 1)
    (hP : P * P = P) (hP0 : P ≠ 0) (hP1 : P ≠ 1)
    (a b : ℂ) (hform : A = a • P + b • (1 - P)) :
    A = P ∨ A = 1 - P := by
  have hQ0 : (1 - P : BoundaryMatrix) ≠ 0 := sub_ne_zero.mpr hP1.symm
  have hmulP : A * P = a • P := by
    rw [hform]
    simp [Matrix.add_mul, Matrix.sub_mul, hP]
  have hmulQ : A * (1 - P) = b • (1 - P) := by
    rcases orthogonalProjection_blocks hP with ⟨hpq, _, hqq⟩
    rw [hform]
    simp [Matrix.add_mul, hpq, hqq]
  rcases scalar_idempotent_of_multiply A P a hA hP0 hmulP with ha | ha <;>
    rcases scalar_idempotent_of_multiply A (1 - P) b hA hQ0 hmulQ with hb | hb
  · exact False.elim (hA0 (by simpa [ha, hb] using hform))
  · exact Or.inr (by simpa [ha, hb] using hform)
  · exact Or.inl (by simpa [ha, hb] using hform)
  · exact False.elim (hA1 (by simpa [ha, hb] using hform))

/-- In the middle case the branch conjugations preserve or exchange the
two nonzero minimal projectors. -/
theorem stationary_middle_pauliProjection_cases
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧ P * P = P ∧ P ≠ 0 ∧ P ≠ 1 ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P ∧
      (∀ X : BoundaryMatrix, X ∈ stationaryPlaquetteAlgebra V ↔
        ∃ a b : ℂ, X = a • P + b • (1 - P)) ∧
      ∀ a : Fin 4, adjointAction (boundaryWindowBranch a) P = P ∨
        adjointAction (boundaryWindowBranch a) P = 1 - P := by
  obtain ⟨P, hPstar, hPidem, hP0, hP1, hcomm, hform⟩ :=
    stationary_middle_plaquetteAlgebra_mem_iff_twoScalar V hV hbot htop
  refine ⟨P, hPstar, hPidem, hP0, hP1, hcomm, hform, ?_⟩
  intro a
  let K := boundaryWindowBranch a
  have hK : IsMatrixUnitary K := boundaryWindowBranch_unitary a
  have hPmem : P ∈ stationaryPlaquetteAlgebra V :=
    (hform P).2 ⟨1, 0, by simp⟩
  have hA := stationaryPlaquetteAlgebra_pauliConjugation V P a hPmem
  obtain ⟨u, v, huv⟩ := (hform _).1 hA
  have hinverse : adjointAction Kᴴ (adjointAction K P) = P := by
    rw [adjointAction_comp, hK.1]
    simp [adjointAction]
  have h0 : adjointAction K P ≠ 0 := by
    intro h
    apply hP0
    rw [h] at hinverse
    simpa [adjointAction] using hinverse.symm
  have h1 : adjointAction K P ≠ 1 := by
    intro h
    apply hP1
    rw [h] at hinverse
    simpa [adjointAction, hK.1] using hinverse.symm
  have hIdem : adjointAction K P * adjointAction K P = adjointAction K P := by
    rw [← adjointAction_mul_of_unitary K P P hK, hPidem]
  exact twoScalar_idempotent_cases _ P hIdem h0 h1 hPidem hP0 hP1 u v huv


private theorem commute_of_adjointFix
    (K P : BoundaryMatrix) (hK : IsMatrixUnitary K) (hfix : adjointAction K P = P) :
    K * P = P * K := by
  calc
    K * P = adjointAction K P * K := by
      simp [adjointAction, mul_assoc, hK.1]
    _ = P * K := by rw [hfix]

/-- An idempotent fixed by both anticommuting Pauli conjugations has even
rank. The two spectral subprojections of the z action have equal trace. -/
private theorem evenRank_of_pauliFixed (P : BoundaryMatrix) (hP : P * P = P)
    (hx : adjointAction (boundaryWindowBranch 1) P = P)
    (hz : adjointAction (boundaryWindowBranch 3) P = P) :
    ∃ r : ℕ, P.rank = 2 * r := by
  let K := boundaryWindowBranch 1
  let Z := boundaryWindowBranch 3
  let Q : BoundaryMatrix := (1 / 2 : ℂ) • (1 + Z)
  have hK : IsMatrixUnitary K := boundaryWindowBranch_unitary 1
  have hflip : adjointAction K Z = -Z := by
    dsimp only [K, Z]
    rw [adjointAction, boundaryWindowBranch_selfadjoint, boundaryWindowBranch_product]
    norm_num [pauliProductLabel, pauliProductPhase, Matrix.smul_mul,
      boundaryWindowBranch_product, smul_smul, Complex.I_mul_I]
  have hQ : Q * Q = Q := by
    dsimp only [Q]
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      one_mul, mul_one, show Z * Z = 1 from boundaryWindowBranch_square 3]
    module
  have hcommZ := commute_of_adjointFix Z P (boundaryWindowBranch_unitary 3) hz
  have hcomm : Q * P = P * Q := by
    simp [Q, Matrix.mul_add, Matrix.add_mul, hcommZ]
  have hPQ : (P * Q) * (P * Q) = P * Q := by
    rw [mul_assoc, ← mul_assoc Q P Q, hcomm, mul_assoc P Q Q, hQ, ← mul_assoc, hP]
  have hQflip : adjointAction K Q = 1 - Q := by
    calc
      adjointAction K Q = (1 / 2 : ℂ) •
          (adjointAction K (1 : BoundaryMatrix) + adjointAction K Z) := by
        simp [Q, adjointAction, Matrix.mul_add, Matrix.add_mul]
      _ = 1 - Q := by
        rw [hflip, show adjointAction K (1 : BoundaryMatrix) = 1 by
          simp [adjointAction, hK.2]]
        dsimp only [Q]
        module
  have htracePair : Matrix.trace (P * Q) = Matrix.trace (P * (1 - Q)) := by
    have h := trace_adjointAction (X := P * Q) hK.1
    rwa [adjointAction_mul_of_unitary K P Q hK, hx, hQflip, eq_comm] at h
  have htrace : Matrix.trace P = 2 * Matrix.trace (P * Q) := by
    calc
      Matrix.trace P = Matrix.trace (P * Q + P * (1 - Q)) := by
        rw [← Matrix.mul_add, add_sub_cancel, mul_one]
      _ = 2 * Matrix.trace (P * Q) := by
        rw [Matrix.trace_add, ← htracePair, two_mul]
  rw [idempotent_trace_eq_rank hP, idempotent_trace_eq_rank hPQ] at htrace
  exact ⟨(P * Q).rank, by exact_mod_cast htrace⟩

/-- A stationary middle bimodule has a `2+2` split. In particular the
ambient `1+3` and `3+1` two-block alternatives cannot occur. -/
theorem stationary_middle_projection_rank_eq_two
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hbot : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊥)
    (htop : completeDefectBimodule (stationaryBoundaryDefect V) ≠ ⊤) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧ P * P = P ∧ P.rank = 2 ∧ (1 - P : BoundaryMatrix).rank = 2 ∧
      stationaryCommonCommutantSpace V = projectionBlockDiagonal P ∧
      completeDefectBimodule (stationaryBoundaryDefect V) = projectionOffDiagonal P := by
  obtain ⟨P, hstar, hP, hP0, hP1, hcomm, _, hcases⟩ :=
    stationary_middle_pauliProjection_cases V hV hbot htop
  have hsum := idempotent_rank_add_complement_rank hP
  have hrank : P.rank = 2 := by
    by_contra hne
    have hfix (a : Fin 4) : adjointAction (boundaryWindowBranch a) P = P := by
      apply (hcases a).resolve_right
      intro hswap
      have htrace := trace_adjointAction (X := P) (boundaryWindowBranch_unitary a).1
      rw [hswap, idempotent_trace_eq_rank (orthogonalProjection_blocks hP).2.2,
        idempotent_trace_eq_rank hP] at htrace
      have heq : (1 - P : BoundaryMatrix).rank = P.rank := by exact_mod_cast htrace
      omega
    obtain ⟨r, hr⟩ := evenRank_of_pauliFixed P hP (hfix 1) (hfix 3)
    have hranks := nontrivialOrthogonalProjection_rank_cases hP hP0 hP1
    omega
  obtain ⟨Q, hQstar, hQ, hQ0, hQ1, hcomplete, hcommQ, _⟩ :=
    stationary_completeDefectBimodule_middle_structure V hV hbot htop
  have hcentral (X : BoundaryMatrix) (hx : X ∈ projectionBlockDiagonal Q) :
      Commute P X := by
    have hin : X ∈ projectionBlockDiagonal P := by
      rwa [← hcomm, hcommQ]
    change P * X * P + (1 - P) * X * (1 - P) = X at hin
    change P * X = X * P
    obtain ⟨hPQ, hQP, _⟩ := orthogonalProjection_blocks hP
    calc
      P * X = P * X * P := by
        conv_lhs => rw [← hin]
        simp only [Matrix.mul_add, ← mul_assoc, hP, hPQ, Matrix.zero_mul, add_zero]
      _ = X * P := by
        conv_rhs => rw [← hin]
        simp only [Matrix.add_mul, mul_assoc, hP, hQP, Matrix.mul_zero, add_zero]
  obtain ⟨a, b, hab⟩ :=
    projectionBlockDiagonal_centralizer_twoScalar hQstar hQ hQ0 hQ1 P hcentral
  refine ⟨P, hstar, hP, hrank, by omega, hcomm, ?_⟩
  rcases twoScalar_idempotent_cases P Q hP hP0 hP1 hQ hQ0 hQ1 a b hab with h | h
  · simpa only [h] using hcomplete
  · rw [h, hcomplete]
    ext X
    rw [projectionOffDiagonal_mem_iff hQ,
      projectionOffDiagonal_mem_iff (orthogonalProjection_blocks hQ).2.2]
    rw [show (1 - (1 - Q) : BoundaryMatrix) = Q by abel, add_comm]




/-! ## Degree two on the ordered tensor factors and in one window -/

section TensorFactors

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- The two tensor-slot actions commute and their product is the
Kronecker representation of the simple tensor. -/
theorem fusionTensorActions (A : Operator L) (B : Operator R) :
    (A ⊗ₖ (1 : Operator R)) * ((1 : Operator L) ⊗ₖ B) = A ⊗ₖ B ∧
      ((1 : Operator L) ⊗ₖ B) * (A ⊗ₖ (1 : Operator R)) = A ⊗ₖ B := by
  constructor <;> simp [← Matrix.mul_kronecker_mul]

omit [DecidableEq L] [DecidableEq R] in
/-- Tensor-slot multiplication preserves the Hilbert–Schmidt pairing on
simple tensors. -/
theorem fusionTensor_pairing (A C : Operator L) (B D : Operator R) :
    Matrix.trace ((A ⊗ₖ B)ᴴ * (C ⊗ₖ D)) =
      Matrix.trace (Aᴴ * C) * Matrix.trace (Bᴴ * D) := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

omit [DecidableEq L] [DecidableEq R] in
/-- The adjoint action of the product of the two slot unitaries is the
factorwise adjoint action on a simple tensor. -/
theorem fusionTensor_adjointAction (U A : Operator L) (V B : Operator R) :
    adjointAction (U ⊗ₖ V) (A ⊗ₖ B) =
      adjointAction U A ⊗ₖ adjointAction V B := by
  simp only [adjointAction, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

omit [Fintype L] [Fintype R] in
/-- Paired matrix units give the matrix-unit basis of the tensor slot. -/
theorem fusionTensor_matrixUnits (i j : L) (a b : R) :
    (Matrix.single i j (1 : ℂ)) ⊗ₖ (Matrix.single a b (1 : ℂ)) =
      Matrix.single (i, a) (j, b) 1 := by
  rw [Matrix.single_kronecker_single, one_mul]

omit [DecidableEq L] [DecidableEq R] in
/-- A pair of opposite rectangular orientations has left and right window
products with the same trace. -/
theorem rectangularOppositeProducts_trace
    (X : Matrix L R ℂ) (Y : Matrix R L ℂ) :
    Matrix.trace (X * Y) = Matrix.trace (Y * X) :=
  Matrix.trace_mul_comm X Y

omit [Fintype L] in
/-- Multiplying an oriented matrix unit with an oppositely oriented one
contracts the right index. -/
theorem rectangularOppositeProducts_matrixUnitLeft (i j : L) (a b : R) :
    (Matrix.single i a 1 : Matrix L R ℂ) * Matrix.single b j (1 : ℂ) =
      if a = b then Matrix.single i j 1 else 0 := by
  by_cases h : a = b
  · subst b
    simp
  · simp [h, Matrix.single_mul_single_of_ne]

end TensorFactors

/-! ## A scale-free inequality for a three-level spectrum -/

/-- If the largest quadratic level is at most nineteen times the sum of
the other two, the ordinary three-mass Koide quotient is at most 5/8.
Here x and y are fourth-root amplitudes divided by the largest amplitude. -/
theorem threeLevelKoide_le_five_eighths
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hx1 : x ≤ 1) (hy1 : y ≤ 1)
    (hlevels : 1 ≤ 19 * (x ^ 4 + y ^ 4)) :
    (1 + x ^ 2 + y ^ 2) / (1 + x + y) ^ 2 ≤ 5 / 8 := by
  have hsum : 1 / 3 ≤ x + y := by
    by_contra! h
    have hpow : (x + y) ^ 4 ≤ (1 / 3 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (add_nonneg hx hy) h.le 4
    have hcombine : x ^ 4 + y ^ 4 ≤ (x + y) ^ 4 := by
      have hterms : 0 ≤ 4 * x ^ 3 * y + 6 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 := by positivity
      nlinarith only [hterms]
    nlinarith only [hlevels, hpow, hcombine]
  have hden : 0 < (1 + x + y) ^ 2 := by positivity
  apply (div_le_iff₀ hden).2
  by_cases hsmall : x + y ≤ 1
  · have hfactor : 0 ≤ (3 * (x + y) - 1) * (3 - (x + y)) := by
      apply mul_nonneg <;> linarith
    have hxy : 0 ≤ x * y := mul_nonneg hx hy
    nlinarith only [hfactor, hxy]
  · have hsquares : x ^ 2 + y ^ 2 ≤ x + y := by
      nlinarith only [mul_nonneg hx (sub_nonneg.mpr hx1),
        mul_nonneg hy (sub_nonneg.mpr hy1)]
    have hprod : 0 ≤ (1 + x + y) * (x + y - 1) := by
      apply mul_nonneg <;> linarith
    nlinarith only [hsquares, hprod, hden]




/-- The scalar inequality used after splitting the marked spatial Gram
operator along a test direction and its two-dimensional complement. -/
theorem markedSpatialLevel_le_nineteen
    (d_t d_s d_st r p other : ℝ)
    (hr : 0 ≤ r) (hp1 : p ≤ 1) (hds : 0 ≤ d_s)
    (hs : p * d_s ≤ 4 * r)
    (htri : d_t ≤ 2 * (d_s + d_st))
    (hrest : r + (1 - p) * d_s ≤ other)
    (hst : d_st ≤ other) :
    d_t + d_s + p * (r + d_s) ≤ 19 * other := by
  nlinarith only [hs, htri, hrest, hst, mul_nonneg hr (sub_nonneg.mpr hp1),
    mul_nonneg hds (sub_nonneg.mpr hp1)]




/-- One middle sector's left Gram is a scalar on its range, forced by the
two scalar plaquette blocks and the complete matrix-unit sum. -/
private theorem twoBlock_leftGram
    (P W : BoundaryMatrix) (hPstar : Pᴴ = P) (hPid : P * P = P)
    (htrace : Matrix.trace (1 - P) = 2) (hW : IsMatrixUnitary W)
    (a b : ℂ) (hform : W = a • P + b • (1 - P)) :
    projectedOnePlaquetteLeftGram P (1 - P) W =
      (4 - 2 * (a * star b + star a * b)) • P := by
  let Q := (1 - P : BoundaryMatrix)
  have hQstar : Qᴴ = Q := by simp [Q, Matrix.conjTranspose_sub, hPstar]
  obtain ⟨hPQ, hQP, hQidem⟩ := orthogonalProjection_blocks hPid
  change P * Q = 0 at hPQ
  change Q * P = 0 at hQP
  change Q * Q = Q at hQidem
  have htraceQ : Matrix.trace Q = 2 := htrace
  change W = a • P + b • Q at hform
  have hformStar : Wᴴ = star a • P + star b • Q := by
    rw [hform, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_smul, hPstar, hQstar]
  have hleft : P * W * P = a • P := by
    rw [hform]
    simp only [Matrix.mul_add, Matrix.mul_smul, hPQ, hPid, smul_zero, add_zero,
      Matrix.smul_mul]
  have hleftStar : P * Wᴴ * P = star a • P := by
    rw [hformStar]
    simp only [Matrix.mul_add, Matrix.mul_smul, hPQ, hPid, smul_zero, add_zero,
      Matrix.smul_mul]
  have hright : Q * W = b • Q := by
    rw [hform]
    simp only [Matrix.mul_add, Matrix.mul_smul, hQP, smul_zero, zero_add, hQidem]
  have hrightStar : Wᴴ * Q = star b • Q := by
    rw [hformStar]
    simp only [Matrix.add_mul, Matrix.smul_mul, hPQ, smul_zero, zero_add, hQidem]
  have htraceConj : Matrix.trace (Wᴴ * Q * W) = 2 := by
    have ht := trace_adjointAction (U := Wᴴ) (X := Q)
      (isMatrixUnitary_adjoint hW).1
    simpa only [adjointAction, Matrix.conjTranspose_conjTranspose, htraceQ] using ht
  have ht0 : Matrix.trace (Wᴴ * Q * Q * W) = 2 := by
    rw [mul_assoc Wᴴ Q Q, hQidem, htraceConj]
  have ht1 : Matrix.trace (Wᴴ * Q * Q) = star b * 2 := by
    rw [mul_assoc Wᴴ Q Q, hQidem, hrightStar, Matrix.trace_smul, htraceQ, smul_eq_mul]
  have ht2 : Matrix.trace (Q * Q * W) = b * 2 := by
    rw [hQidem, hright, Matrix.trace_smul, htraceQ, smul_eq_mul]
  have hprod : P * W * Wᴴ * P = P := by
    rw [mul_assoc P W Wᴴ, hW.2, mul_one, hPid]
  change projectedOnePlaquetteLeftGram P Q W = _
  rw [projectedOnePlaquetteLeftGram_formula P Q W hPstar hQstar, ht0, ht1, ht2,
    hprod, hleft, hleftStar, hQidem, htraceQ, hPid]
  module

/-- The spatial quadratic of either complete oriented middle block has
three equal levels. This identity is the scalar contribution from one
plaquette before summing over the six orientations. -/
theorem twoBlock_projectedGram_scalar
    (P W : BoundaryMatrix) (hPstar : Pᴴ = P) (hP : P * P = P)
    (hL : Matrix.trace P = 2) (hR : Matrix.trace (1 - P) = 2)
    (hW : IsMatrixUnitary W) (a b : ℂ)
    (hform : W = a • P + b • (1 - P)) :
    projectedOnePlaquetteLeftGram P (1 - P) W +
        projectedOnePlaquetteRightGram P (1 - P) W =
      (4 - 2 * (a * star b + star a * b)) • (1 : BoundaryMatrix) := by
  have hQstar : (1 - P : BoundaryMatrix)ᴴ = 1 - P := by
    simp [Matrix.conjTranspose_sub, hPstar]
  have hComplement : (1 - (1 - P) : BoundaryMatrix) = P := by abel
  have hform' : W = b • (1 - P) + a • (1 - (1 - P)) := by
    rw [hComplement, add_comm, hform]
  have hleft := twoBlock_leftGram P W hPstar hP hR hW a b hform
  have htrace' : Matrix.trace (1 - (1 - P) : BoundaryMatrix) = 2 := by
    rw [hComplement, hL]
  have hright := twoBlock_leftGram (1 - P) W hQstar
    (orthogonalProjection_blocks hP).2.2 htrace' hW b a hform'
  rw [hComplement] at hright
  rw [projectedOnePlaquetteRightGram_eq_leftGram P (1 - P) W hPstar hQstar, hleft, hright]
  module




set_option maxHeartbeats 3000000 in
/-- The actual full-parent plaquette carries the marked matrix unit
E_(x,t) partly into E_(x,z). Thus its adjoint action does not restrict to
the x-marked spatial corner. -/
theorem stationaryFullPlaquette_markedLeakage :
    let W := stationaryPauliParentPlaquette stationaryFullParent 0
    adjointAction W (E (1 : Fin 4) 0) 1 3 = (1 / 2 : ℂ) := by
  intro W
  have hW : W =
      (2 : ℂ)⁻¹ • !![1 - Complex.I, 0, 0, 1 + Complex.I;
        0, 1 + Complex.I, 1 + Complex.I, 0;
        0, -1 - Complex.I, 1 + Complex.I, 0;
        1 + Complex.I, 0, 0, 1 - Complex.I] := by
    dsimp only [W]
    rw [stationaryPauliParentPlaquette_eq, stationaryFullParent_plaquette_eq_explicit,
      boundaryInPauliCoordinates_eq_half, windowPauliColumns_eq_explicit]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stationaryFullPlaquetteExplicit, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Fin.sum_univ_four] <;>
      ring_nf
  have hentry : adjointAction W (E (1 : Fin 4) 0) 1 3 = W 1 1 * star (W 3 0) := by
    simp [adjointAction, E, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.single_apply, Matrix.conjTranspose_apply]
  rw [hentry, hW]
  norm_num [Matrix.smul_apply, Complex.star_def]
  ring_nf
  norm_num [Complex.I_sq]

/-- Real algebra for the squared Hilbert–Schmidt distances in the
marked spatial Gram estimate. -/
theorem markedPauliPairDistance_triangle (a b c : ℂ)
    (ha : a.re ^ 2 + a.im ^ 2 ≤ 1) (hb : b.re ^ 2 + b.im ^ 2 ≤ 1)
    (hc : c.re ^ 2 + c.im ^ 2 ≤ 1) :
    2 - 2 * (a * star c).re ≤
      2 * ((2 - 2 * (a * star b).re) + (2 - 2 * (b * star c).re)) := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith only [ha, hb, hc, sq_nonneg (a.re - 2 * b.re + c.re),
    sq_nonneg (a.im - 2 * b.im + c.im)]

theorem markedPauliPairDistance_deficit (a b : ℂ)
    (ha : a.re ^ 2 + a.im ^ 2 ≤ 1) :
    1 - (b.re ^ 2 + b.im ^ 2) ≤ 2 - 2 * (a * star b).re := by
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]
  nlinarith only [ha, sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)]




/-- A rank-one central projection cannot be fixed by every Pauli
conjugation. This also excludes the represented rank split 3+1 for a
plaquette algebra with two central blocks. -/
theorem rankOneProjection_pauli_not_fixed (P : BoundaryMatrix)
    (hP : P * P = P) (hr : P.rank = 1) :
    ¬ (adjointAction (boundaryWindowBranch 1) P = P ∧
       adjointAction (boundaryWindowBranch 3) P = P) := by
  rintro ⟨hx, hz⟩
  obtain ⟨r, heven⟩ := evenRank_of_pauliFixed P hP hx hz
  omega



end
end BoundaryV2
