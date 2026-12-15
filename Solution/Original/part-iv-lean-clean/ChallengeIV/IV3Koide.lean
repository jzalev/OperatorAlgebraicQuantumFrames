module
public import ChallengeIV.Spectral
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
def massAmplitude (level : ℝ) : ℝ :=
  Real.sqrt (Real.sqrt level)

/-- Rest mass in the one-hop frame is the nonnegative square root of its level. -/
def massFromQuadraticLevel (level : ℝ) : ℝ :=
  Real.sqrt level

/-- Equivalent amplitude form of the same mass assignment. -/
def massFromAmplitude (amplitude : ℝ) : ℝ :=
  amplitude ^ 2

theorem massAmplitude_nonneg (level : ℝ) :
    0 ≤ massAmplitude level := by
  exact Real.sqrt_nonneg _

theorem massAmplitude_sq (level : ℝ) :
    massAmplitude level ^ 2 = Real.sqrt level := by
  exact Real.sq_sqrt (Real.sqrt_nonneg level)

theorem massAmplitude_fourthPower {level : ℝ} (hlevel : 0 ≤ level) :
    massAmplitude level ^ 4 = level := by
  calc
    massAmplitude level ^ 4 = (massAmplitude level ^ 2) ^ 2 := by ring
    _ = (Real.sqrt level) ^ 2 := by rw [massAmplitude_sq]
    _ = level := Real.sq_sqrt hlevel

theorem massFromQuadraticLevel_eq_massFromAmplitude
    (level : ℝ) :
    massFromQuadraticLevel level = massFromAmplitude (massAmplitude level) := by
  rw [massFromQuadraticLevel, massFromAmplitude, massAmplitude_sq]

theorem massFromQuadraticLevel_sq
    (level : ℝ) (hlevel : 0 ≤ level) :
    massFromQuadraticLevel level ^ 2 = level :=
  Real.sq_sqrt hlevel

theorem massFromQuadraticLevel_ratio (levelA : ℝ) {levelB : ℝ}
    (hlevelB : 0 < levelB) :
    massFromQuadraticLevel levelA / massFromQuadraticLevel levelB =
      Real.sqrt (levelA / levelB) :=
  (Real.sqrt_div' levelA hlevelB.le).symm

/-! ## The complete generalized Koide datum -/

/-- Sum of a finite family of positive mass amplitudes. -/
def amplitudeTotal {ι : Type*} [Fintype ι] (r : ι → ℝ) : ℝ :=
  ∑ i, r i

/-- Amplitudes normalized only by their common family total.  For comparing
different particle types, the unnormalized totals must also be retained. -/
def normalizedAmplitude {ι : Type*} [Fintype ι]
    (r : ι → ℝ) (i : ι) : ℝ :=
  r i / amplitudeTotal r

/-- Diagonal representative of the complete normalized amplitude spectrum. -/
def generalizedKoideMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) : Operator ι :=
  Matrix.diagonal fun i => (normalizedAmplitude r i : ℂ)

/-- The full scale-free characteristic polynomial.  Its complete coefficient
list, rather than one trace quotient, is the generalized Koide datum. -/
def generalizedKoidePolynomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) : Polynomial ℂ :=
  (generalizedKoideMatrix r).charpoly

theorem generalizedKoidePolynomial_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) :
    generalizedKoidePolynomial r =
      ∏ i, (Polynomial.X - Polynomial.C (normalizedAmplitude r i : ℂ)) :=
  Matrix.charpoly_diagonal _

theorem generalizedKoidePolynomial_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ι → ℝ) :
    (generalizedKoidePolynomial r).roots =
      Multiset.map (fun i => (normalizedAmplitude r i : ℂ)) (Finset.univ : Finset ι).val := by
  rw [generalizedKoidePolynomial_eq_prod, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem amplitudeTotal_scale {ι : Type*} [Fintype ι]
    (c : ℝ) (r : ι → ℝ) :
    amplitudeTotal (fun i => c * r i) = c * amplitudeTotal r := by
  simp [amplitudeTotal, Finset.mul_sum]

theorem normalizedAmplitude_scale {ι : Type*} [Fintype ι]
    (c : ℝ) (r : ι → ℝ) (hc : c ≠ 0) :
    normalizedAmplitude (fun i => c * r i) = normalizedAmplitude r := by
  funext i
  rw [normalizedAmplitude, normalizedAmplitude, amplitudeTotal_scale]
  field_simp

theorem generalizedKoideMatrix_scale {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (c : ℝ) (r : ι → ℝ) (hc : c ≠ 0) :
    generalizedKoideMatrix (fun i => c * r i) =
      generalizedKoideMatrix r := by
  rw [generalizedKoideMatrix, generalizedKoideMatrix,
    normalizedAmplitude_scale c r hc]

/-- Rescaling every amplitude by the same nonzero factor leaves the polynomial invariant. -/
theorem generalizedKoidePolynomial_scale {ι : Type*}
    [Fintype ι] [DecidableEq ι]
    (c : ℝ) (r : ι → ℝ) (hc : c ≠ 0) :
    generalizedKoidePolynomial (fun i => c * r i) =
      generalizedKoidePolynomial r := by
  rw [generalizedKoidePolynomial, generalizedKoidePolynomial,
    generalizedKoideMatrix_scale c r hc]

/-- Apply the generalized construction directly to nonnegative quadratic
levels. -/
def generalizedKoidePolynomialOfLevels {ι : Type*}
    [Fintype ι] [DecidableEq ι] (level : ι → ℝ) : Polynomial ℂ :=
  generalizedKoidePolynomial (fun i => massAmplitude (level i))

theorem generalizedKoidePolynomial_rescale_masses {ι : Type*}
    [Fintype ι] [DecidableEq ι] (level : ι → ℝ) {factor : ℝ} (hfactor : 0 < factor) :
    generalizedKoidePolynomial (fun i => Real.sqrt (factor * massFromQuadraticLevel (level i))) =
      generalizedKoidePolynomialOfLevels level := by
  simp only [Real.sqrt_mul hfactor.le, massFromQuadraticLevel]
  exact generalizedKoidePolynomial_scale (Real.sqrt factor) (fun i => massAmplitude (level i))
    (Real.sqrt_pos.2 hfactor).ne'

/-! ## The ordinary three-generation relation is one coefficient -/

def tripleAmplitudeSum (r : Fin 3 → ℝ) : ℝ :=
  r 0 + r 1 + r 2

def tripleAmplitudeSquareSum (r : Fin 3 → ℝ) : ℝ :=
  r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2

def tripleAmplitudePairSum (r : Fin 3 → ℝ) : ℝ :=
  r 0 * r 1 + r 0 * r 2 + r 1 * r 2

def tripleAmplitudeProduct (r : Fin 3 → ℝ) : ℝ :=
  r 0 * r 1 * r 2

/-- Cross-multiplied ordinary Koide equation.  It has no division and remains
well formed for a zero spectrum. -/
def OrdinaryKoide (r : Fin 3 → ℝ) : Prop :=
  3 * tripleAmplitudeSquareSum r = 2 * tripleAmplitudeSum r ^ 2

theorem tripleAmplitudeSum_sq (r : Fin 3 → ℝ) :
    tripleAmplitudeSum r ^ 2 =
      tripleAmplitudeSquareSum r + 2 * tripleAmplitudePairSum r := by
  simp only [tripleAmplitudeSum, tripleAmplitudeSquareSum,
    tripleAmplitudePairSum]
  ring

/-- Ordinary Koide fixes the normalized quadratic elementary-symmetric
coefficient, and only that coefficient. -/
theorem ordinaryKoide_iff_pairCoefficient (r : Fin 3 → ℝ) :
    OrdinaryKoide r ↔
      6 * tripleAmplitudePairSum r = tripleAmplitudeSum r ^ 2 := by
  rw [OrdinaryKoide]
  have hsum := tripleAmplitudeSum_sq r
  constructor <;> intro h <;> nlinarith

def tripleSecondInvariant (r : Fin 3 → ℝ) : ℝ :=
  tripleAmplitudePairSum r / tripleAmplitudeSum r ^ 2

def tripleThirdInvariant (r : Fin 3 → ℝ) : ℝ :=
  tripleAmplitudeProduct r / tripleAmplitudeSum r ^ 3

def normalizedTripleAmplitude (r : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  r i / tripleAmplitudeSum r

theorem ordinaryKoide_iff_secondInvariant (r : Fin 3 → ℝ)
    (hsum : tripleAmplitudeSum r ≠ 0) :
    OrdinaryKoide r ↔ tripleSecondInvariant r = (1 : ℝ) / 6 := by
  rw [ordinaryKoide_iff_pairCoefficient]
  unfold tripleSecondInvariant
  have hsq : tripleAmplitudeSum r ^ 2 ≠ 0 := pow_ne_zero 2 hsum
  constructor
  · intro h
    apply (div_eq_iff hsq).2
    nlinarith
  · intro h
    have h' := (div_eq_iff hsq).1 h
    nlinarith

theorem normalizedTripleAmplitude_sum (r : Fin 3 → ℝ)
    (hsum : tripleAmplitudeSum r ≠ 0) :
    normalizedTripleAmplitude r 0 +
        normalizedTripleAmplitude r 1 +
        normalizedTripleAmplitude r 2 = 1 := by
  unfold normalizedTripleAmplitude
  rw [← add_div, ← add_div]
  exact div_self hsum

/-- The ordinary three-root quotient is the sum of the squared normalized
amplitudes. Its value is two thirds exactly when the pair sum is one sixth. -/
theorem threeRoot_mass_koide (level : Fin 3 → ℝ)
    (hsum : 0 < amplitudeTotal (fun g => massAmplitude (level g))) :
    let m := fun g => massFromQuadraticLevel (level g)
    let x := normalizedAmplitude (fun g => massAmplitude (level g))
    (∑ g, m g) / (∑ g, Real.sqrt (m g)) ^ 2 = tripleAmplitudeSquareSum x ∧
      tripleAmplitudeSquareSum x = 1 - 2 * tripleAmplitudePairSum x ∧
      ((∑ g, m g) / (∑ g, Real.sqrt (m g)) ^ 2 = (2 : ℝ) / 3 ↔
        tripleAmplitudePairSum x = (1 : ℝ) / 6) := by
  intro m x
  let r := fun g : Fin 3 => massAmplitude (level g)
  have hs : tripleAmplitudeSum r = amplitudeTotal r := by
    simp only [tripleAmplitudeSum, amplitudeTotal, Fin.sum_univ_three]
  have hTotal : tripleAmplitudeSum r ≠ 0 := hs ▸ hsum.ne'
  have hx : x = normalizedTripleAmplitude r := by
    funext g
    change r g / amplitudeTotal r = r g / tripleAmplitudeSum r
    rw [hs]
  have hquot : (∑ g, m g) / (∑ g, Real.sqrt (m g)) ^ 2 = tripleAmplitudeSquareSum x := by
    rw [hx]
    simp only [m, Fin.sum_univ_three, tripleAmplitudeSquareSum, normalizedTripleAmplitude,
      div_pow, ← add_div, tripleAmplitudeSum, r, massFromQuadraticLevel, massAmplitude,
      Real.sq_sqrt (Real.sqrt_nonneg _)]
  have hsumX : tripleAmplitudeSum x = 1 := by
    rw [hx]
    exact normalizedTripleAmplitude_sum r hTotal
  have hcoef : tripleAmplitudeSquareSum x = 1 - 2 * tripleAmplitudePairSum x := by
    have h := tripleAmplitudeSum_sq x
    rw [hsumX] at h
    linarith
  refine ⟨hquot, hcoef, ?_⟩
  rw [hquot, hcoef]
  constructor <;> intro h <;> linarith

/-- Each amplitude is a root of the cubic whose elementary-symmetric
coefficients are the complete three-generation spectral data. -/
theorem tripleAmplitude_cubic (r : Fin 3 → ℝ) (i : Fin 3) :
    r i ^ 3 - tripleAmplitudeSum r * r i ^ 2 +
        tripleAmplitudePairSum r * r i - tripleAmplitudeProduct r = 0 := by
  fin_cases i <;>
    norm_num [tripleAmplitudePairSum, tripleAmplitudeProduct,
      tripleAmplitudeSum] <;> ring

/-- Ordinary Koide specializes only the quadratic coefficient of the cubic.
The product coefficient remains to be fixed by the general construction. -/
theorem ordinaryKoide_amplitude_cubic (r : Fin 3 → ℝ)
    (hkoide : OrdinaryKoide r) (i : Fin 3) :
    r i ^ 3 - tripleAmplitudeSum r * r i ^ 2 +
        (tripleAmplitudeSum r ^ 2 / 6) * r i -
        tripleAmplitudeProduct r = 0 := by
  have hpair :
      tripleAmplitudePairSum r = tripleAmplitudeSum r ^ 2 / 6 := by
    have h := (ordinaryKoide_iff_pairCoefficient r).mp hkoide
    nlinarith
  rw [← hpair]
  exact tripleAmplitude_cubic r i

/-- The complete normalized three-root generalized Koide equation.  Both
scale-free coefficients are retained. -/
theorem normalizedTripleAmplitude_cubic (r : Fin 3 → ℝ)
    (hsum : tripleAmplitudeSum r ≠ 0) (i : Fin 3) :
    normalizedTripleAmplitude r i ^ 3 -
        normalizedTripleAmplitude r i ^ 2 +
        tripleSecondInvariant r * normalizedTripleAmplitude r i -
        tripleThirdInvariant r = 0 := by
  unfold normalizedTripleAmplitude tripleSecondInvariant tripleThirdInvariant
  field_simp
  nlinarith [tripleAmplitude_cubic r i]

/-- Ordinary Koide is the specialization of only the second normalized
coefficient.  The third invariant remains part of the generalized equation. -/
theorem ordinaryKoide_normalizedAmplitude_cubic (r : Fin 3 → ℝ)
    (hsum : tripleAmplitudeSum r ≠ 0)
    (hkoide : OrdinaryKoide r) (i : Fin 3) :
    normalizedTripleAmplitude r i ^ 3 -
        normalizedTripleAmplitude r i ^ 2 +
        ((1 : ℝ) / 6) * normalizedTripleAmplitude r i -
        tripleThirdInvariant r = 0 := by
  rw [← (ordinaryKoide_iff_secondInvariant r hsum).mp hkoide]
  exact normalizedTripleAmplitude_cubic r hsum i

/-! ## Spectra obtained from the already-derived positive defect operator -/

/-- The amplitude attached to each Hermitian eigenvalue of a positive
quadratic defect matrix.  This construction applies equally to simple and
composite carriers; their index type need not have dimension three. -/
def defectMassAmplitude {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → Operator ι) (i : ι) : ℝ :=
  massAmplitude ((quadraticDefectMatrix_posSemidef X).isHermitian.eigenvalues i)

theorem defectMassAmplitude_nonneg {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → Operator ι) (i : ι) :
    0 ≤ defectMassAmplitude X i := by
  exact massAmplitude_nonneg _

theorem defectMassAmplitude_fourthPower {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → Operator ι) (i : ι) :
    defectMassAmplitude X i ^ 4 =
      (quadraticDefectMatrix_posSemidef X).isHermitian.eigenvalues i := by
  apply massAmplitude_fourthPower
  exact (quadraticDefectMatrix_posSemidef X).eigenvalues_nonneg i

def defectGeneralizedKoidePolynomial {κ ι : Type*}
    [Fintype κ] [Fintype ι] [DecidableEq ι]
    (X : κ → Operator ι) : Polynomial ℂ :=
  generalizedKoidePolynomial (defectMassAmplitude X)


end
end ChallengeIV
