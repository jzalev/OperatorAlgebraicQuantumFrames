module
public import PartIIIFieldV2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section

/-!
# III.3(vi): event metric from the local path

See S.III.3(vi) in docs/Solution/PartIII.md.

This module proves the path-coordinate, Fourier, and metric algebra of the
approved statement. `basis` is an explicit input in the intermediate lemmas.
The actual realization of that real, nonsingular basis by the stationary
window family is still required by III.3(vi)(a). No realization axiom,
admitted proof, or choice of the old constant hop-count chart is used here.

The reduced Lorentzian conclusion below is conditional on common event-fiber
metrics. Its derivation for the actual refinement, and independence from
representatives of the complete compatible ensemble, remain obligations.
-/

namespace BoundaryV2.MetricFromHistory

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix

abbrev EventMatrix := Matrix (Fin 4) (Fin 4) ℝ

/-- At fixed root `j`, this is the real basis attached to each continuation.
The map from the actual stationary window comparisons to this family has
not been constructed by accepting this type as an intermediate argument. -/
abbrev RootedBasisFamily :=
  (k : ℕ) → Word k → (depth : ℕ) → Word depth → EventMatrix

/-- The approved path sum, written recursively over the actual ordered word. -/
def pathPosition (basis : RootedBasisFamily) (k : ℕ) (j : Word k) :
    (depth : ℕ) → Word depth → EventPoint
  | 0, _ => 0
  | depth + 1, (eta, nu) =>
      pathPosition basis k j depth eta + fun alpha => basis k j depth eta alpha nu

@[simp] theorem pathPosition_origin
    (basis : RootedBasisFamily) (k : ℕ) (j : Word k) (eta : Word 0) :
    pathPosition basis k j 0 eta = 0 := rfl

@[simp] theorem pathPosition_step
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k)
    (eta : Word depth) (nu alpha : Fin 4) :
    pathPosition basis k j (depth + 1) (eta, nu) alpha -
      pathPosition basis k j depth eta alpha = basis k j depth eta alpha nu := by
  simp [pathPosition]

/-- Once the actual displacement basis is known, zero origin and the
prescribed increments determine the entire event-coordinate family. -/
theorem pathPosition_unique
    (basis : RootedBasisFamily) (k : ℕ) (j : Word k)
    (x : (depth : ℕ) → Word depth → EventPoint)
    (horigin : ∀ eta : Word 0, x 0 eta = 0)
    (hstep : ∀ depth (eta : Word depth) nu alpha,
      x (depth + 1) (eta, nu) alpha - x depth eta alpha =
        basis k j depth eta alpha nu) :
    ∀ depth (eta : Word depth), x depth eta = pathPosition basis k j depth eta := by
  intro depth
  induction depth with
  | zero =>
      intro eta
      exact horigin eta
  | succ depth ih =>
      rintro ⟨eta, nu⟩
      funext alpha
      have hs := hstep depth eta nu alpha
      rw [ih eta] at hs
      simpa only [pathPosition, Pi.add_apply, add_comm] using (sub_eq_iff_eq_add.mp hs)

/-- Fourier coefficients are calculated from the path coordinates. -/
def pathCoefficients (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k) :
    PauliFourierAmplitude depth :=
  pauliFourierCoefficient depth (pathPosition basis k j depth)

theorem pathFourier_reconstructs
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k) :
    pauliFourierEventPosition depth (pathCoefficients basis k depth j) =
      pathPosition basis k j depth :=
  pauliFourier_reconstructs_eventMap depth (pathPosition basis k j depth)

theorem fourier_recovers_coefficients (depth : ℕ)
    (a : PauliFourierAmplitude depth) :
    pauliFourierCoefficient depth (pauliFourierEventPosition depth a) = a := by
  funext alpha r
  simp only [pauliFourierCoefficient, pauliFourierEventPosition]
  have hN : (4 ^ depth : ℝ) ≠ 0 := by positivity
  calc
    (4 ^ depth : ℝ)⁻¹ * ∑ eta : Word depth,
        (∑ s : Word depth, a alpha s * pauliFourierKernel depth s eta) *
          pauliFourierKernel depth r eta =
        (4 ^ depth : ℝ)⁻¹ * ∑ s : Word depth,
          a alpha s * (∑ eta : Word depth,
            pauliFourierKernel depth s eta * pauliFourierKernel depth r eta) := by
      congr 1
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro eta _
      ring
    _ = a alpha r := by
      simp_rw [pauliFourierKernel_orthogonality]
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      field_simp

theorem pathFourier_unique
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k)
    (a : PauliFourierAmplitude depth)
    (ha : pauliFourierEventPosition depth a = pathPosition basis k j depth) :
    a = pathCoefficients basis k depth j := by
  have h := congrArg (pauliFourierCoefficient depth) ha
  simpa only [fourier_recovers_coefficients, pathCoefficients] using h

theorem pathFourier_displacement_basis
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k) (eta : Word depth) :
    representedOneHopBasis depth
      (pauliFourierEventPosition depth (pathCoefficients basis k depth j))
      (pauliFourierEventPosition (depth + 1) (pathCoefficients basis k (depth + 1) j))
      eta = basis k j depth eta := by
  rw [pathFourier_reconstructs, pathFourier_reconstructs]
  ext alpha nu
  exact pathPosition_step basis k depth j eta nu alpha

/-- The diagonal character observable on the same finite record. -/
def fourierRecord (depth : ℕ) (s : Word depth) : Operator (Word depth) :=
  Matrix.diagonal fun eta => (pauliFourierKernel depth s eta : ℂ)

theorem pathCoefficient_trace
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k)
    (s : Word depth) (alpha : Fin 4) :
    (pathCoefficients basis k depth j alpha s : ℂ) =
      (4 ^ depth : ℂ)⁻¹ * Matrix.trace
        (fourierRecord depth s *
          coordinateObservable (pathPosition basis k j depth) alpha) := by
  simp only [pathCoefficients, pauliFourierCoefficient, fourierRecord,
    coordinateObservable, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro eta _
  ring

theorem pathEventObservable_hermitian
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k) (alpha : Fin 4) :
    (coordinateObservable (pathPosition basis k j depth) alpha)ᴴ =
      coordinateObservable (pathPosition basis k j depth) alpha :=
  coordinateObservable_selfadjoint _ _

/-- The metric in event coordinates uses the inverse of the displacement
basis, as in the approved Markdown. -/
def metricFromBasis (E : EventMatrix) : EventMatrix :=
  (E⁻¹)ᵀ * pauliMinkowskiForm * E⁻¹

theorem pauliMinkowskiForm_symmetric :
    pauliMinkowskiFormᵀ = pauliMinkowskiForm := by
  ext i j
  simp only [pauliMinkowskiForm, Matrix.transpose_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst j
    rfl
  · simp [h, Ne.symm h]

theorem metricFromBasis_symmetric (E : EventMatrix) :
    (metricFromBasis E)ᵀ = metricFromBasis E := by
  simp only [metricFromBasis, Matrix.transpose_mul, Matrix.transpose_transpose,
    pauliMinkowskiForm_symmetric, Matrix.mul_assoc]

theorem metricFromBasis_normalization (E : EventMatrix) (hE : E.det ≠ 0) :
    Eᵀ * metricFromBasis E * E = pauliMinkowskiForm := by
  have hunit : IsUnit E.det := isUnit_iff_ne_zero.mpr hE
  have hleft : Eᵀ * (E⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul E hunit, Matrix.transpose_one]
  calc
    Eᵀ * metricFromBasis E * E =
        (Eᵀ * (E⁻¹)ᵀ) * pauliMinkowskiForm * (E⁻¹ * E) := by
      simp only [metricFromBasis]
      noncomm_ring
    _ = pauliMinkowskiForm := by
      rw [hleft, Matrix.nonsing_inv_mul E hunit, Matrix.one_mul, Matrix.mul_one]

theorem metricFromBasis_unique (E g : EventMatrix) (hE : E.det ≠ 0)
    (hg : Eᵀ * g * E = pauliMinkowskiForm) :
    g = metricFromBasis E := by
  have hunit : IsUnit E.det := isUnit_iff_ne_zero.mpr hE
  have hleft : (E⁻¹)ᵀ * Eᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv E hunit, Matrix.transpose_one]
  calc
    g = ((E⁻¹)ᵀ * Eᵀ) * g * (E * E⁻¹) := by
      rw [hleft, Matrix.mul_nonsing_inv E hunit, Matrix.one_mul, Matrix.mul_one]
    _ = (E⁻¹)ᵀ * (Eᵀ * g * E) * E⁻¹ := by noncomm_ring
    _ = metricFromBasis E := by rw [hg]; rfl

theorem metricFromBasis_lorentzian (E : EventMatrix) (hE : E.det ≠ 0) :
    ∃ B : EventMatrix, B.det ≠ 0 ∧ metricFromBasis E = Bᵀ * pauliMinkowskiForm * B := by
  refine ⟨E⁻¹, ?_, rfl⟩
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_nonsing_inv_det E
    (isUnit_iff_ne_zero.mpr hE))

/-- The signed quadratic form of the event metric is exactly the Pauli
determinant of the displacement expressed in the one-hop basis. -/
theorem metricFromBasis_interval (E : EventMatrix) (v : EventPoint) :
    ((dotProduct v (metricFromBasis E *ᵥ v) : ℝ) : ℂ) =
      Matrix.det (pauliEventCarrier (E⁻¹ *ᵥ v)) := by
  rw [pauliEventCarrier_det]
  have hp (w : EventPoint) :
      dotProduct w (pauliMinkowskiForm *ᵥ w) =
        (w 0)^2 - (w 1)^2 - (w 2)^2 - (w 3)^2 := by
    simp [pauliMinkowskiForm, Matrix.mulVec_diagonal, dotProduct,
      Fin.sum_univ_four, pow_two]
    ring
  have hquadratic :
      dotProduct v (metricFromBasis E *ᵥ v) =
        dotProduct (E⁻¹ *ᵥ v) (pauliMinkowskiForm *ᵥ (E⁻¹ *ᵥ v)) := by
    rw [metricFromBasis, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  exact congrArg (fun value : ℝ => (value : ℂ)) (hquadratic.trans (hp _))

def pathMetric (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k)
    (eta : Word depth) : EventMatrix :=
  metricFromBasis (basis k j depth eta)

def reducedPathMetric (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k)
    (state : FiniteFutureState (Word depth)) (p : EventPoint) : EventMatrix :=
  fun alpha beta => reducedCurvature state (pathPosition basis k j depth)
    (fun eta => pathMetric basis k depth j eta alpha beta) p

theorem reducedPathMetric_formula
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k)
    (state : FiniteFutureState (Word depth)) (p : EventPoint) (alpha beta : Fin 4) :
    reducedPathMetric basis k depth j state p alpha beta =
      (∑ eta ∈ eventFiber (pathPosition basis k j depth) p,
        state.weight eta * pathMetric basis k depth j eta alpha beta) /
      ∑ eta ∈ eventFiber (pathPosition basis k j depth) p, state.weight eta :=
  reducedCurvature_atomic_formula _ _ _ _

/-- This is an explicit conditional reduction lemma. Common event-fiber
metrics must still be derived for the actual frame construction. -/
theorem reducedPathMetric_eq_of_common_event_metric
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k)
    (state : FiniteFutureState (Word depth)) (p : EventPoint)
    (eta : Word depth)
    (hpositive : 0 < pointProbability state (pathPosition basis k j depth) p)
    (hcommon : ∀ xi ∈ eventFiber (pathPosition basis k j depth) p,
      pathMetric basis k depth j xi = pathMetric basis k depth j eta) :
    reducedPathMetric basis k depth j state p = pathMetric basis k depth j eta := by
  ext alpha beta
  rw [reducedPathMetric_formula]
  have hnum :
      (∑ xi ∈ eventFiber (pathPosition basis k j depth) p,
        state.weight xi * pathMetric basis k depth j xi alpha beta) =
      (∑ xi ∈ eventFiber (pathPosition basis k j depth) p, state.weight xi) *
        pathMetric basis k depth j eta alpha beta := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro xi hxi
    rw [hcommon xi hxi]
  rw [hnum]
  rw [pointProbability_eq_fiber_sum] at hpositive
  exact mul_div_cancel_left₀ _ (ne_of_gt hpositive)

theorem reducedPathMetric_lorentzian_of_common_event_metric
    (basis : RootedBasisFamily) (k depth : ℕ) (j : Word k)
    (state : FiniteFutureState (Word depth)) (p : EventPoint)
    (eta : Word depth)
    (hpositive : 0 < pointProbability state (pathPosition basis k j depth) p)
    (hcommon : ∀ xi ∈ eventFiber (pathPosition basis k j depth) p,
      pathMetric basis k depth j xi = pathMetric basis k depth j eta)
    (hE : (basis k j depth eta).det ≠ 0) :
    ∃ B : EventMatrix, B.det ≠ 0 ∧
      reducedPathMetric basis k depth j state p = Bᵀ * pauliMinkowskiForm * B := by
  rw [reducedPathMetric_eq_of_common_event_metric basis k depth j state p eta
    hpositive hcommon]
  exact metricFromBasis_lorentzian _ hE






















end
end BoundaryV2.MetricFromHistory
