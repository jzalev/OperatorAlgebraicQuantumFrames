module
public import PartIIIV2
@[expose] public section

/-!
# Part III.3 · Rooted one-hop geometry

This file continues Part III from an arbitrary admissible unitary direction.
It first finishes the exact rank-one polar transport selected by a nonzero
Pauli component.  Later sections add the finite holonomy and contraction
statements only after their defining identities have been derived.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

section RankOnePolar

variable {ι : Type*} [Fintype ι]

/-- The squared Hilbert--Schmidt norm, retained as the real part of the
unscaled trace pairing. -/
def hilbertSchmidtNormSqReal (A : Operator ι) : ℝ :=
  (Matrix.trace (Aᴴ * A)).re

/-- The Hilbert--Schmidt norm forced by the unscaled trace pairing. -/
def hilbertSchmidtNormReal (A : Operator ι) : ℝ :=
  Real.sqrt (hilbertSchmidtNormSqReal A)

/-- The support projection of a nonzero operator line. -/
def operatorLineSupport (A : Operator ι) : Superoperator ι :=
  (Matrix.trace (Aᴴ * A))⁻¹ • rawOuter A A

/-- The explicit rank-one partial isometry from the line of `B` to the line
of `A`.  Its normalization is derived from the two unscaled trace norms. -/
def rankOnePolarTransport (A B : Operator ι) : Superoperator ι :=
  (((hilbertSchmidtNormReal A * hilbertSchmidtNormReal B : ℝ) : ℂ)⁻¹) •
    rawOuter A B

private theorem polar_left_scalar
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    star (((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹) * (a : ℂ) =
      ((b : ℂ)⁻¹) := by
  have hsa : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
  have hsb : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hb)
  have hstar :
      star (((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹) =
        (((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹) := by simp
  rw [hstar]
  push_cast
  field_simp [hsa, hsb, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  norm_cast
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]

private theorem polar_right_scalar
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹) *
        star (((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹) * (b : ℂ) =
      ((a : ℂ)⁻¹) := by
  have hsa : Real.sqrt a ≠ 0 := ne_of_gt (Real.sqrt_pos.2 ha)
  have hsb : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hb)
  have hstar :
      star (((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹) =
        (((Real.sqrt a * Real.sqrt b : ℝ) : ℂ)⁻¹) := by simp
  rw [hstar]
  push_cast
  field_simp [hsa, hsb, Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  norm_cast
  rw [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
  field_simp [ha.ne', hb.ne']

theorem rankOnePolarTransport_initialSupport
    (A B : Operator ι) (a b : ℝ)
    (hA : Matrix.trace (Aᴴ * A) = (a : ℂ))
    (hB : Matrix.trace (Bᴴ * B) = (b : ℂ))
    (ha : 0 < a) (hb : 0 < b) :
    (rankOnePolarTransport A B)ᴴ * rankOnePolarTransport A B =
      operatorLineSupport B := by
  have hnA : hilbertSchmidtNormReal A = Real.sqrt a := by
    simp [hilbertSchmidtNormReal, hilbertSchmidtNormSqReal, hA]
  have hnB : hilbertSchmidtNormReal B = Real.sqrt b := by
    simp [hilbertSchmidtNormReal, hilbertSchmidtNormSqReal, hB]
  rw [rankOnePolarTransport, hnA, hnB, Matrix.conjTranspose_smul,
    outer_adjoint, Matrix.smul_mul, Matrix.mul_smul, outer_mul, hA,
    operatorLineSupport, hB]
  rw [smul_smul, smul_smul, polar_left_scalar a b ha hb]

theorem rankOnePolarTransport_finalSupport
    (A B : Operator ι) (a b : ℝ)
    (hA : Matrix.trace (Aᴴ * A) = (a : ℂ))
    (hB : Matrix.trace (Bᴴ * B) = (b : ℂ))
    (ha : 0 < a) (hb : 0 < b) :
    rankOnePolarTransport A B * (rankOnePolarTransport A B)ᴴ =
      operatorLineSupport A := by
  have hnA : hilbertSchmidtNormReal A = Real.sqrt a := by
    simp [hilbertSchmidtNormReal, hilbertSchmidtNormSqReal, hA]
  have hnB : hilbertSchmidtNormReal B = Real.sqrt b := by
    simp [hilbertSchmidtNormReal, hilbertSchmidtNormSqReal, hB]
  rw [rankOnePolarTransport, hnA, hnB, Matrix.conjTranspose_smul,
    outer_adjoint, Matrix.smul_mul, Matrix.mul_smul, outer_mul, hB,
    operatorLineSupport, hA]
  rw [smul_smul, smul_smul, polar_right_scalar a b ha hb]

theorem rankOnePolarTransport_carriesSupport
    (A B : Operator ι) (a b : ℝ)
    (hA : Matrix.trace (Aᴴ * A) = (a : ℂ))
    (hB : Matrix.trace (Bᴴ * B) = (b : ℂ))
    (ha : 0 < a) (hb : 0 < b) :
    rankOnePolarTransport A B * operatorLineSupport B *
        (rankOnePolarTransport A B)ᴴ =
      operatorLineSupport A := by
  have hinit := rankOnePolarTransport_initialSupport A B a b hA hB ha hb
  have hfinal := rankOnePolarTransport_finalSupport A B a b hA hB ha hb
  calc
    rankOnePolarTransport A B * operatorLineSupport B *
        (rankOnePolarTransport A B)ᴴ =
      rankOnePolarTransport A B *
          ((rankOnePolarTransport A B)ᴴ * rankOnePolarTransport A B) *
            (rankOnePolarTransport A B)ᴴ := by rw [hinit]
    _ = (rankOnePolarTransport A B * (rankOnePolarTransport A B)ᴴ) *
          (rankOnePolarTransport A B * (rankOnePolarTransport A B)ᴴ) := by
      simp only [Matrix.mul_assoc]
    _ = operatorLineSupport A * operatorLineSupport A := by rw [hfinal]
    _ = operatorLineSupport A := by
      simp only [operatorLineSupport, Matrix.smul_mul, Matrix.mul_smul,
        outer_mul, smul_smul, hA]
      have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
      field_simp

end RankOnePolar

/-! ## III.3(i) · The Bures polar of an arbitrary measured direction -/

/-- The canonical rank-one polar transport from the complete arbitrary
unitary direction to one of its nonzero Pauli components. -/
def pauliBuresPolar (W : Operator (Fin 2)) (μ : Fin 4) :
    Superoperator (Fin 2) :=
  rankOnePolarTransport (stationaryPauliComponent W μ) W

theorem stationaryPauliComponent_normSq
    (W : Operator (Fin 2)) (μ : Fin 4) :
    Matrix.trace
        ((stationaryPauliComponent W μ)ᴴ * stationaryPauliComponent W μ) =
      ((2 * Complex.normSq (stationaryPauliCoefficient W μ) : ℝ) : ℂ) := by
  rw [stationaryPauliComponent_self_pairing]
  rw [Complex.star_def]
  rw [← Complex.normSq_eq_conj_mul_self]
  norm_cast

theorem stationaryPauliComponent_normSq_pos
    (W : Operator (Fin 2)) (μ : Fin 4)
    (hμ : stationaryPauliComponent W μ ≠ 0) :
    0 < 2 * Complex.normSq (stationaryPauliCoefficient W μ) := by
  exact mul_pos (by norm_num)
    (Complex.normSq_pos.mpr
      (stationaryPauliCoefficient_ne_zero_of_component_ne_zero W μ hμ))

theorem pauliBuresPolar_initialSupport
    (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1)
    (hμ : stationaryPauliComponent W μ ≠ 0) :
    (pauliBuresPolar W μ)ᴴ * pauliBuresPolar W μ =
      operatorLineSupport W := by
  exact rankOnePolarTransport_initialSupport
    (stationaryPauliComponent W μ) W
    (2 * Complex.normSq (stationaryPauliCoefficient W μ)) 2
    (stationaryPauliComponent_normSq W μ)
    (unitary_pauli_trace W hW)
    (stationaryPauliComponent_normSq_pos W μ hμ) (by norm_num)

theorem pauliBuresPolar_finalSupport
    (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1)
    (hμ : stationaryPauliComponent W μ ≠ 0) :
    pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ =
      operatorLineSupport (stationaryPauliComponent W μ) := by
  exact rankOnePolarTransport_finalSupport
    (stationaryPauliComponent W μ) W
    (2 * Complex.normSq (stationaryPauliCoefficient W μ)) 2
    (stationaryPauliComponent_normSq W μ)
    (unitary_pauli_trace W hW)
    (stationaryPauliComponent_normSq_pos W μ hμ) (by norm_num)

theorem pauliBuresPolar_carriesSupport
    (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1)
    (hμ : stationaryPauliComponent W μ ≠ 0) :
    pauliBuresPolar W μ * operatorLineSupport W *
        (pauliBuresPolar W μ)ᴴ =
      operatorLineSupport (stationaryPauliComponent W μ) := by
  exact rankOnePolarTransport_carriesSupport
    (stationaryPauliComponent W μ) W
    (2 * Complex.normSq (stationaryPauliCoefficient W μ)) 2
    (stationaryPauliComponent_normSq W μ)
    (unitary_pauli_trace W hW)
    (stationaryPauliComponent_normSq_pos W μ hμ) (by norm_num)

/-- The arbitrary-first Part-III certificate.  Its input is any unitary
two-dimensional direction and any one of its nonzero Pauli components; no
recursive-generation hypothesis occurs in the statement. -/
theorem arbitraryUnitaryPauliBures_certificate
    (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1)
    (hμ : stationaryPauliComponent W μ ≠ 0) :
    ((pauliBuresPolar W μ)ᴴ * pauliBuresPolar W μ =
        operatorLineSupport W) ∧
      (pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ =
        operatorLineSupport (stationaryPauliComponent W μ)) ∧
      (pauliBuresPolar W μ * operatorLineSupport W *
          (pauliBuresPolar W μ)ᴴ =
        operatorLineSupport (stationaryPauliComponent W μ)) := by
  exact ⟨pauliBuresPolar_initialSupport W μ hW hμ,
    pauliBuresPolar_finalSupport W μ hW hμ,
    pauliBuresPolar_carriesSupport W μ hW hμ⟩

theorem operatorLineSupport_eq_projection
    (A : Operator (Fin 2)) :
    operatorLineSupport A = operatorLineProjection A := rfl

/-! ## III.3(ii) · The Hermitian Pauli carrier -/

/-- The four real Pauli coefficients give the usual explicit Hermitian
two-by-two carrier.  This is an entry identity, not a choice of signature. -/
theorem pauliEventCarrier_entries (v : Fin 4 → ℝ) :
    pauliEventCarrier v = fun i j =>
      if i = 0 ∧ j = 0 then (v 0 + v 3 : ℂ)
      else if i = 0 ∧ j = 1 then (v 1 : ℂ) - Complex.I * (v 2 : ℂ)
      else if i = 1 ∧ j = 0 then (v 1 : ℂ) + Complex.I * (v 2 : ℂ)
      else (v 0 - v 3 : ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauliEventCarrier, pauli, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;> ring

/-- For a two-by-two complex matrix, rank one is exactly nonzero singularity. -/
theorem matrix_fin_two_rank_eq_one_iff
    (A : Matrix (Fin 2) (Fin 2) ℂ) :
    A.rank = 1 ↔ Matrix.det A = 0 ∧ A ≠ 0 := by
  constructor
  · intro hrank
    constructor
    · by_contra hdet
      have hfull := Matrix.rank_of_det_ne_zero hdet
      norm_num at hfull
      omega
    · intro hzero
      subst A
      simp at hrank
  · rintro ⟨hdet, hne⟩
    have hle : A.rank ≤ 2 := by
      simpa using Matrix.rank_le_card_width A
    have hne0 : A.rank ≠ 0 := by
      intro hrank
      have hrange : LinearMap.range A.mulVecLin = ⊥ := by
        rw [← Submodule.finrank_eq_zero]
        exact hrank
      have hlin : A.mulVecLin = 0 := LinearMap.range_eq_bot.mp hrange
      have hmatrix : A = 0 := by
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_apply', Matrix.toLin'_apply', hlin]
        simp
      exact hne hmatrix
    have hne2 : A.rank ≠ 2 := by
      intro hrank
      have hsurj : Function.Surjective A.mulVec :=
        Matrix.mulVec_surjective_iff_rank_eq_card.mpr (by simpa using hrank)
      have hunitA : IsUnit A := Matrix.mulVec_surjective_iff_isUnit.mp hsurj
      have hunitDet : IsUnit (Matrix.det A) :=
        (Matrix.isUnit_iff_isUnit_det A).mp hunitA
      rw [hdet] at hunitDet
      exact not_isUnit_zero hunitDet
    omega

/-- A polynomial form of the null condition supplied by the Pauli
determinant identity. -/
def pauliNull (v : Fin 4 → ℝ) : Prop :=
  (v 0)^2 - (v 1)^2 - (v 2)^2 - (v 3)^2 = 0

/-- Spinor row used only to prove positivity in the nondegenerate chart
`v⁰ + v³ > 0`; it introduces no additional state. -/
def pauliFutureFactor (v : Fin 4 → ℝ) : Fin 2 → ℂ
  | 0 => (v 0 + v 3 : ℂ)
  | 1 => (v 1 : ℂ) + Complex.I * (v 2 : ℂ)

theorem pauliEventCarrier_factorization
    (v : Fin 4 → ℝ) (hnull : pauliNull v)
    (hchart : 0 < v 0 + v 3) :
    pauliEventCarrier v =
      ((v 0 + v 3)⁻¹ : ℝ) •
        Matrix.vecMulVec (pauliFutureFactor v) (star (pauliFutureFactor v)) := by
  rw [pauliEventCarrier_entries]
  have hdenC : (v 0 : ℂ) + (v 3 : ℂ) ≠ 0 := by
    exact_mod_cast hchart.ne'
  ext i j
  fin_cases i <;> fin_cases j
  · simp [pauliFutureFactor, Matrix.vecMulVec]
    field_simp [hdenC]
  · simp [pauliFutureFactor, Matrix.vecMulVec]
    field_simp [hdenC]
    ring
  · simp [pauliFutureFactor, Matrix.vecMulVec]
    field_simp [hdenC]
  · simp [pauliFutureFactor, Matrix.vecMulVec]
    field_simp [hdenC]
    apply Complex.ext
    · norm_num
      dsimp [pauliNull] at hnull
      nlinarith
    · norm_num
      ring

theorem pauliEventCarrier_posSemidef_of_null_future
    (v : Fin 4 → ℝ) (hnull : pauliNull v) (ht : 0 ≤ v 0) :
    (pauliEventCarrier v).PosSemidef := by
  by_cases hchart : 0 < v 0 + v 3
  · rw [pauliEventCarrier_factorization v hnull hchart]
    exact (Matrix.posSemidef_vecMulVec_self_star (pauliFutureFactor v)).smul
      (inv_nonneg.mpr hchart.le)
  · have hchart_nonpos : v 0 + v 3 ≤ 0 := le_of_not_gt hchart
    have hzlower : -(v 0) ≤ v 3 := by
      dsimp [pauliNull] at hnull
      nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
    have hsum : v 0 + v 3 = 0 := by linarith
    have hz : v 3 = -(v 0) := by linarith
    have hxy : (v 1)^2 + (v 2)^2 = 0 := by
      dsimp [pauliNull] at hnull
      nlinarith
    have hx2 : (v 1)^2 = 0 := by nlinarith [sq_nonneg (v 2)]
    have hy2 : (v 2)^2 = 0 := by nlinarith [sq_nonneg (v 1)]
    have hx : v 1 = 0 := sq_eq_zero_iff.mp hx2
    have hy : v 2 = 0 := sq_eq_zero_iff.mp hy2
    rw [pauliEventCarrier_entries]
    have hdiag :
        (fun i j : Fin 2 =>
          if i = 0 ∧ j = 0 then (v 0 + v 3 : ℂ)
          else if i = 0 ∧ j = 1 then (v 1 : ℂ) - Complex.I * (v 2 : ℂ)
          else if i = 1 ∧ j = 0 then (v 1 : ℂ) + Complex.I * (v 2 : ℂ)
          else (v 0 - v 3 : ℂ)) =
        Matrix.diagonal (fun i : Fin 2 => if i = 0 then 0 else (2 * v 0 : ℂ)) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hz, hx, hy]
      ring
    rw [hdiag]
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i
    · simp
    · simpa using Complex.zero_le_real.mpr
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht)

/-- The future null cone is exactly the positive rank-one boundary of the
Hermitian Pauli carrier. -/
theorem pauliEventCarrier_posSemidef_rank_one_iff
    (v : Fin 4 → ℝ) :
    (pauliEventCarrier v).PosSemidef ∧ (pauliEventCarrier v).rank = 1 ↔
      pauliNull v ∧ 0 ≤ v 0 ∧ v ≠ 0 := by
  constructor
  · rintro ⟨hpos, hrank⟩
    have hrank' := (matrix_fin_two_rank_eq_one_iff (pauliEventCarrier v)).mp hrank
    have hnull : pauliNull v := by
      rw [pauliNull, ← Complex.ofReal_inj]
      simpa [pauliEventCarrier_det] using hrank'.1
    have h00 := hpos.diag_nonneg (i := (0 : Fin 2))
    have h11 := hpos.diag_nonneg (i := (1 : Fin 2))
    rw [pauliEventCarrier_entries] at h00 h11
    norm_num at h00 h11
    have h00r : 0 ≤ v 0 + v 3 := by
      exact_mod_cast h00
    have ht : 0 ≤ v 0 := by
      nlinarith [h00r, h11]
    have hv : v ≠ 0 := by
      intro hv
      apply hrank'.2
      exact (pauliEventCarrier_eq_zero_iff v).mpr hv
    exact ⟨hnull, ht, hv⟩
  · rintro ⟨hnull, ht, hv⟩
    constructor
    · exact pauliEventCarrier_posSemidef_of_null_future v hnull ht
    · apply (matrix_fin_two_rank_eq_one_iff (pauliEventCarrier v)).mpr
      constructor
      · rw [pauliEventCarrier_det]
        exact_mod_cast hnull
      · intro hzero
        exact hv ((pauliEventCarrier_eq_zero_iff v).mp hzero)

/-- Conditional reduction fixes a leaf-independent observable to that same
value at every positive-probability event. -/
theorem reducedCurvature_const
    {ι : Type*} [Fintype ι]
    (s : FiniteFutureState ι) (x : ι → EventPoint)
    (c : ℝ) (p : EventPoint)
    (hpositive : 0 < pointProbability s x p) :
    reducedCurvature s x (fun _ => c) p = c := by
  have hpoint : pointCurvature s x (fun _ => c) p =
      c * pointProbability s x p := by
    rw [pointCurvature_eq_fiber_sum, pointProbability_eq_fiber_sum,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [reducedCurvature, hpoint]
  exact div_eq_iff hpositive.ne' |>.2 (by ring)

/-- Metric reconstructed from the rooted one-hop basis. -/
def oneHopLeafMetric (depth : ℕ) (eta : Word depth) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (oneHopBasis depth eta)ᵀ * pauliMinkowskiForm * oneHopBasis depth eta

@[simp] theorem oneHopLeafMetric_eq_pauliMinkowskiForm
    (depth : ℕ) (eta : Word depth) :
    oneHopLeafMetric depth eta = pauliMinkowskiForm := by
  exact oneHopBasis_metric depth eta

/-- The point metric is the forced conditional value of the diagonal
forward-record metric observable. -/
theorem reducedOneHopMetric_eq_pauliMinkowskiForm
    (depth : ℕ) (s : FiniteFutureState (Word depth))
    (x : Word depth → EventPoint) (p : EventPoint)
    (hpositive : 0 < pointProbability s x p)
    (alpha beta : Fin 4) :
    reducedCurvature s x
        (fun eta => oneHopLeafMetric depth eta alpha beta) p =
      pauliMinkowskiForm alpha beta := by
  simp_rw [oneHopLeafMetric_eq_pauliMinkowskiForm]
  exact reducedCurvature_const s x (pauliMinkowskiForm alpha beta) p hpositive

/-! ## III.3(iii) · What the finite plaquette supplies exactly -/

/-- The exact one-hop basis, now regarded as a complex boundary basis on
which the `U(4)` window matrices act. -/
def oneHopBasisComplex (depth : ℕ) (eta : Word depth) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fun alpha mu => (oneHopBasis depth eta alpha mu : ℂ)

@[simp] theorem oneHopBasisComplex_eq_one (depth : ℕ) (eta : Word depth) :
    oneHopBasisComplex depth eta = 1 := by
  ext alpha mu
  simp [oneHopBasisComplex, oneHopBasis_eq_one, Matrix.one_apply]
  split_ifs <;> simp_all

/-- Transporting the rooted one-hop basis around an oriented window
plaquette.  The transport uses exactly the Part-II group commutator. -/
def oneHopPlaquetteTransport
    (U V : Matrix (Fin 4) (Fin 4) ℂ)
    (depth : ℕ) (eta : Word depth) : Matrix (Fin 4) (Fin 4) ℂ :=
  windowPlaquette U V * oneHopBasisComplex depth eta

/-- Because the rooted one-hop basis is the identity, its finite holonomy
is exactly the represented Part-II boundary-window plaquette. -/
theorem oneHopPlaquetteTransport_eq_windowPlaquette
    (U V : Matrix (Fin 4) (Fin 4) ℂ)
    (depth : ℕ) (eta : Word depth) :
    oneHopPlaquetteTransport U V depth eta = windowPlaquette U V := by
  rw [oneHopPlaquetteTransport, oneHopBasisComplex_eq_one, mul_one]

/-- The additive action curvature is exactly antisymmetric in the two
oriented branch directions. -/
theorem actionCurvatureMatrix_reverse
    {ι : Type*} [Fintype ι]
    (U V : Matrix ι ι ℂ) :
    actionCurvatureMatrix V U = -actionCurvatureMatrix U V := by
  unfold actionCurvatureMatrix matrixCommutator
  abel

/-- The exact additive Bianchi identity available from the commutator
construction is its Jacobi identity. -/
theorem matrixCommutator_jacobi
    {ι : Type*} [Fintype ι]
    (A B C : Matrix ι ι ℂ) :
    matrixCommutator A (matrixCommutator B C) +
      matrixCommutator B (matrixCommutator C A) +
      matrixCommutator C (matrixCommutator A B) = 0 := by
  unfold matrixCommutator
  noncomm_ring

theorem pauli_one_mul_two :
    pauli 1 * pauli 2 = Complex.I • pauli 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply]

theorem pauli_two_mul_one :
    pauli 2 * pauli 1 = (-Complex.I) • pauli 3 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [pauli, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.smul_apply]

theorem pauli_one_two_plaquette :
    matrixPlaquette (pauli 1) (pauli 2) =
      -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [matrixPlaquette, pauli_selfadjoint, pauli_selfadjoint]
  calc
    pauli 1 * pauli 2 * pauli 1 * pauli 2 =
        (pauli 1 * pauli 2) * (pauli 1 * pauli 2) := by
          simp only [mul_assoc]
    _ = (Complex.I • pauli 3) * (Complex.I • pauli 3) := by
          rw [pauli_one_mul_two]
    _ = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, pauli_square]
          ext i j
          simp [Matrix.smul_apply, Matrix.one_apply]
          split_ifs <;> simp_all

theorem pauli_two_one_plaquette :
    matrixPlaquette (pauli 2) (pauli 1) =
      -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [matrixPlaquette, pauli_selfadjoint, pauli_selfadjoint]
  calc
    pauli 2 * pauli 1 * pauli 2 * pauli 1 =
        (pauli 2 * pauli 1) * (pauli 2 * pauli 1) := by
          simp only [mul_assoc]
    _ = ((-Complex.I) • pauli 3) * ((-Complex.I) • pauli 3) := by
          rw [pauli_two_mul_one]
    _ = -(1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, pauli_square]
          ext i j
          simp [Matrix.smul_apply, Matrix.one_apply]

/-- A finite group-plaquette residual is not, in general, the negative of
its reversed orientation.  Thus an additive Riemann antisymmetry cannot be
read directly from `W - I`; it belongs to the additive commutator layer (or
requires an additional logarithmic/infinitesimal construction). -/
theorem finitePlaquetteResidual_not_additively_antisymmetric :
    matrixPlaquetteResidual (pauli 1) (pauli 2) ≠
      -matrixPlaquetteResidual (pauli 2) (pauli 1) := by
  have hxy : matrixPlaquetteResidual (pauli 1) (pauli 2) =
      (-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [matrixPlaquetteResidual, pauli_one_two_plaquette]
    module
  have hyx : matrixPlaquetteResidual (pauli 2) (pauli 1) =
      (-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [matrixPlaquetteResidual, pauli_two_one_plaquette]
    module
  rw [hxy, hyx]
  intro h
  have h00 := congrArg
    (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) h
  norm_num [Matrix.smul_apply, Matrix.one_apply] at h00

/-- Indices of the complete Hilbert--Schmidt component array already
constructed in III.2: two superoperator matrix-unit labels and the two
oriented branch labels. -/
abbrev CompleteStationaryCurvatureIndex :=
  ((WindowIndex × WindowIndex) × (WindowIndex × WindowIndex)) ×
    (Fin 4 × Fin 4)

/-- Indices of an ordinary four-index event-coordinate curvature array. -/
abbrev EventRiemannIndex := (Fin 4 × Fin 4) × (Fin 4 × Fin 4)

theorem completeStationaryCurvatureIndex_card :
    Fintype.card CompleteStationaryCurvatureIndex = 4096 := by
  simp [CompleteStationaryCurvatureIndex, WindowIndex]

theorem eventRiemannIndex_card :
    Fintype.card EventRiemannIndex = 256 := by
  simp [EventRiemannIndex]

/-- Therefore the full III.2 component array cannot become a four-index
Riemann array by a change of basis alone.  A separately derived projection,
quotient, or invariant subspace is mathematically necessary. -/
theorem no_changeOfBasis_from_completeCurvature_to_Riemann :
    ¬ Nonempty (CompleteStationaryCurvatureIndex ≃ EventRiemannIndex) := by
  rintro ⟨e⟩
  have hcard := Fintype.card_congr e
  rw [completeStationaryCurvatureIndex_card, eventRiemannIndex_card] at hcard
  omega










end
end BoundaryV2
