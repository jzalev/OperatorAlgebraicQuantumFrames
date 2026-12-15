module
public import PartIVNeutralV2
@[expose] public section

/-!
# Part IV · generalized mass spectra and the Koide specialization

This file separates three assertions which must not be conflated.

1. A positive quadratic defect operator has nonnegative spectral levels.
   Its square-root masses give the fourth-root amplitudes used in Koide's relation.
2. The complete normalized characteristic polynomial of those amplitudes is
   the generalized Koide datum.  The ordinary three-generation Koide equation
   fixes only its quadratic coefficient.
3. The physical input at a fixed parent is one `U(4)` window.  Its four Pauli
   branch components are derived inside that window; they are not four
   independently supplied `U(4)` matrices.  The earlier `OneWindowTuple`
   datatype is therefore retained only as an overparameterized ambient model.

-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

/-! ## Quadratic levels, masses, and amplitudes -/

/-- The nonnegative mass amplitude is the fourth root of the quadratic level. -/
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

/-! ## One `U(4)` window at the parent -/

/-- Corrected stationary input: one four-dimensional superoperator window for
each parent, before its four Pauli branches are resolved. -/
structure ParentWindowUnitaryFamily where
  value : (k : ℕ) → Word k → WindowOperator
  unitary : ∀ k w, IsMatrixUnitary (value k w)

/-- The four branch components are derived from the one parent window and the
already-proved Pauli branch operators. -/
def parentBranchComponent (U : WindowOperator) (μ : Fin 4) : WindowOperator :=
  U * windowBranch μ

theorem parentBranchComponent_unitary (U : WindowOperator)
    (hU : IsMatrixUnitary U) (μ : Fin 4) :
    IsMatrixUnitary (parentBranchComponent U μ) := by
  exact isMatrixUnitary_mul hU (windowBranch_unitary μ)

def parentBranchFamily (U : WindowOperator) : Fin 4 → WindowOperator :=
  fun μ => parentBranchComponent U μ

/-- The temporal Pauli label is the identity branch.  Hence the derived
four-branch family retains, rather than hides, its one parent `U(4)` input. -/
theorem parentBranchComponent_temporal (U : WindowOperator) :
    parentBranchComponent U 0 = U := by
  simp [parentBranchComponent, windowBranch, leftAction, twoSided, pauli]

/-- The map from one parent window to its four derived branch components is
injective.  In particular, the domain has one `U(4)` parameter, not four
independent `U(4)` parameters. -/
theorem parentBranchFamily_injective : Function.Injective parentBranchFamily := by
  intro U V h
  have h0 := congrFun h 0
  simpa [parentBranchFamily, parentBranchComponent_temporal] using h0

theorem parentBranchFamily_unitary (U : WindowOperator)
    (hU : IsMatrixUnitary U) :
    ∀ μ, IsMatrixUnitary (parentBranchFamily U μ) := by
  intro μ
  exact parentBranchComponent_unitary U hU μ

/-- The six parent-window non-closure maps are consequently functions of one
`U(4)` matrix. -/
def parentWindowDefect (U : WindowOperator) (p : Fin 4 × Fin 4) :
    Superoperator WindowIndex :=
  actionNonclosureMatrix
    (parentBranchComponent U p.1)
    (parentBranchComponent U p.2)

/-- Matrix-unit coordinates on the one parent `U(4)` carrier. -/
abbrev ParentWindowMatrixUnitIndex := WindowIndex × WindowIndex

/-- Six oriented parent plaquettes, each evaluated on every matrix unit of
the four-dimensional carrier. -/
abbrev ParentWindowDefectSampleIndex :=
  OrientedPlaquetteIndex × ParentWindowMatrixUnitIndex

def standardParentWindowMatrixUnit (a : ParentWindowMatrixUnitIndex) :
    WindowOperator :=
  Matrix.single a.1 a.2 1

/-- A defect sample derived from one parent window.  Both child labels in the
plaquette refer back to the same `U`; no child window is supplied separately. -/
def parentWindowDefectSampleInBasis
    (U : WindowOperator)
    (basis : ParentWindowMatrixUnitIndex → WindowOperator)
    (s : ParentWindowDefectSampleIndex) : WindowOperator :=
  windowNonclosure
    (parentBranchComponent U s.1.1.1)
    (parentBranchComponent U s.1.1.2)
    (basis s.2)

def parentWindowDefectSample (U : WindowOperator) :
    ParentWindowDefectSampleIndex → WindowOperator :=
  parentWindowDefectSampleInBasis U standardParentWindowMatrixUnit

/-- The complete positive quadratic defect operator belonging to one parent
`U(4)` window. -/
def parentWindowQuadratic (U : WindowOperator) : WindowOperator :=
  quadraticDefectMatrix (parentWindowDefectSample U)

theorem parentWindowQuadratic_posSemidef (U : WindowOperator) :
    (parentWindowQuadratic U).PosSemidef := by
  exact quadraticDefectMatrix_posSemidef (parentWindowDefectSample U)

theorem parentWindowQuadratic_roots (U : WindowOperator) :
    (parentWindowQuadratic U).charpoly.roots =
      Multiset.map
        (RCLike.ofReal ∘
          (parentWindowQuadratic_posSemidef U).isHermitian.eigenvalues)
        Finset.univ.val := by
  exact (parentWindowQuadratic_posSemidef U).isHermitian.roots_charpoly_eq_eigenvalues

/-- At every fixed parent orbit the complete boundary spectrum is a finite
multiset of four nonnegative roots, counted with multiplicity.  This does not
assert that different parent orbits have the same numerical roots. -/
theorem parentWindowQuadratic_root_count (U : WindowOperator) :
    (parentWindowQuadratic U).charpoly.roots.card = 4 := by
  rw [IsAlgClosed.card_roots_eq_natDegree]
  simp [parentWindowQuadratic]

def parentWindowMassAmplitude (U : WindowOperator) (i : WindowIndex) : ℝ :=
  massAmplitude ((parentWindowQuadratic_posSemidef U).isHermitian.eigenvalues i)

theorem parentWindowMassAmplitude_nonneg
    (U : WindowOperator) (i : WindowIndex) :
    0 ≤ parentWindowMassAmplitude U i := by
  exact massAmplitude_nonneg _

theorem parentWindowMassAmplitude_fourthPower
    (U : WindowOperator) (i : WindowIndex) :
    parentWindowMassAmplitude U i ^ 4 =
      (parentWindowQuadratic_posSemidef U).isHermitian.eigenvalues i := by
  apply massAmplitude_fourthPower
  exact (parentWindowQuadratic_posSemidef U).eigenvalues_nonneg i

def parentWindowGeneralizedKoidePolynomial (U : WindowOperator) :
    Polynomial ℂ :=
  generalizedKoidePolynomial (parentWindowMassAmplitude U)

/-! ### Forced three-dimensional compression -/

/-- Isometric Pauli-coordinate inclusion of the spatial carrier
span(σₓ,σᵧ,σ_z) into the four-dimensional operator window.  The factor
1/√2 is forced by Tr(σᵣ†σᵣ)=2; it does not normalize the involutions
themselves. -/
def spatialPauliEmbedding : Matrix WindowIndex (Fin 3) ℂ :=
  fun α g => ((Real.sqrt 2 : ℂ)⁻¹) * vec (spatialPauli g) α

theorem spatialPauliEmbedding_isometry :
    spatialPauliEmbeddingᴴ * spatialPauliEmbedding = 1 := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  ext g h
  fin_cases g <;> fin_cases h <;>
    norm_num [spatialPauliEmbedding, spatialPauli, pauli, vec,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Real.sq_sqrt] <;>
    field_simp <;>
    simp [hsqrt_sq] <;>
    norm_num

/-- Orthogonal compression of the one-parent quadratic operator to the
three-dimensional spatial Pauli carrier. -/
def parentSpatialQuadratic (U : WindowOperator) : Operator (Fin 3) :=
  spatialPauliEmbeddingᴴ * parentWindowQuadratic U * spatialPauliEmbedding

theorem parentSpatialQuadratic_posSemidef (U : WindowOperator) :
    (parentSpatialQuadratic U).PosSemidef := by
  exact (parentWindowQuadratic_posSemidef U).conjTranspose_mul_mul_same
    spatialPauliEmbedding

theorem parentSpatialQuadratic_roots (U : WindowOperator) :
    (parentSpatialQuadratic U).charpoly.roots =
      Multiset.map
        (RCLike.ofReal ∘
          (parentSpatialQuadratic_posSemidef U).isHermitian.eigenvalues)
        Finset.univ.val := by
  exact (parentSpatialQuadratic_posSemidef U).isHermitian.roots_charpoly_eq_eigenvalues

/-- The spatial compression supplies exactly three nonnegative roots counted
with multiplicity; no distinct-root premise is used. -/
theorem parentSpatialQuadratic_root_count (U : WindowOperator) :
    (parentSpatialQuadratic U).charpoly.roots.card = 3 := by
  exact three_dimensional_characteristic_root_count (parentSpatialQuadratic U)

def parentSpatialMassAmplitude (U : WindowOperator) (g : Fin 3) : ℝ :=
  massAmplitude ((parentSpatialQuadratic_posSemidef U).isHermitian.eigenvalues g)

def parentSpatialGeneralizedKoidePolynomial (U : WindowOperator) :
    Polynomial ℂ :=
  generalizedKoidePolynomial (parentSpatialMassAmplitude U)

theorem parentSpatialMassAmplitude_fourthPower
    (U : WindowOperator) (g : Fin 3) :
    parentSpatialMassAmplitude U g ^ 4 =
      (parentSpatialQuadratic_posSemidef U).isHermitian.eigenvalues g := by
  apply massAmplitude_fourthPower
  exact (parentSpatialQuadratic_posSemidef U).eigenvalues_nonneg g

/-! ### The same one-parent image in the Fin 4 coordinates of Part IV -/

/-- The fixed row-major identification
`(0,0),(0,1),(1,0),(1,1)` of the operator-window coordinates with `Fin 4`.
Writing this equivalence explicitly makes the basis convention part of the
formal statement instead of leaving it hidden inside a library equivalence. -/
def windowIndexEquiv : WindowIndex ≃ Fin 4 where
  toFun p := ![![0, 1], ![2, 3]] p.1 p.2
  invFun i := ![(0, 0), (0, 1), (1, 0), (1, 1)] i
  left_inv := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

/-- Reindexing of the operator-window coordinates by the stated row-major
equivalence. -/
def windowToBoundary : WindowOperator ≃ₐ[ℂ] BoundaryMatrix :=
  Matrix.reindexAlgEquiv ℂ ℂ windowIndexEquiv

def boundaryWindowBranch (μ : Fin 4) : BoundaryMatrix :=
  windowToBoundary (windowBranch μ)

theorem boundaryWindowBranch_unitary (μ : Fin 4) :
    IsMatrixUnitary (boundaryWindowBranch μ) := by
  constructor
  · simpa [boundaryWindowBranch, windowToBoundary,
      Matrix.conjTranspose_reindex] using
      congrArg windowToBoundary (windowBranch_unitary μ).1
  · simpa [boundaryWindowBranch, windowToBoundary,
      Matrix.conjTranspose_reindex] using
      congrArg windowToBoundary (windowBranch_unitary μ).2

theorem boundaryWindowBranch_temporal :
    boundaryWindowBranch 0 = 1 := by
  simp [boundaryWindowBranch, windowToBoundary, windowBranch,
    leftAction, twoSided, pauli]

/-- The Part-IV four-tuple notation restricted to the image of one parent. -/
def parentBoundaryBranchFamily (U : BoundaryMatrix) : OneWindowTuple :=
  fun μ => U * boundaryWindowBranch μ

theorem parentBoundaryBranchFamily_temporal (U : BoundaryMatrix) :
    parentBoundaryBranchFamily U 0 = U := by
  simp [parentBoundaryBranchFamily, boundaryWindowBranch_temporal]

theorem parentBoundaryBranchFamily_injective :
    Function.Injective parentBoundaryBranchFamily := by
  intro U V h
  have h0 := congrFun h 0
  simpa [parentBoundaryBranchFamily_temporal] using h0

theorem parentBoundaryBranchFamily_unitary
    (U : BoundaryMatrix) (hU : IsMatrixUnitary U) :
    IsUnitaryOneWindowTuple (parentBoundaryBranchFamily U) := by
  intro μ
  exact isMatrixUnitary_mul hU (boundaryWindowBranch_unitary μ)

/-- Predicate identifying exactly those old tuple values which arise from one
parent window.  This is the image restriction missing from the ambient
U(4)^4 datatype. -/
def IsOneParentBranchFamily (T : OneWindowTuple) : Prop :=
  ∃ U : BoundaryMatrix, T = parentBoundaryBranchFamily U

theorem matrixPlaquette_centralPhaseTwist
    (c d : ℂ) (hc : star c * c = 1) (hd : star d * d = 1)
    (A B : BoundaryMatrix) :
    matrixPlaquette
        (Matrix.scalar (Fin 4) c * A)
        (Matrix.scalar (Fin 4) d * B) =
      matrixPlaquette A B := by
  simp_rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  simp only [matrixPlaquette, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hcoeff : star d * (star c * (d * c)) = 1 := by
    calc
      star d * (star c * (d * c)) =
          (star c * c) * (star d * d) := by ring
      _ = 1 := by rw [hc, hd]; norm_num
  rw [hcoeff, one_smul]

theorem windowNonclosure_centralPhaseTwist
    (c d : ℂ) (hc : star c * c = 1) (hd : star d * d = 1)
    (A B X : BoundaryMatrix) :
    windowNonclosure
        (Matrix.scalar (Fin 4) c * A)
        (Matrix.scalar (Fin 4) d * B) X =
      windowNonclosure A B X := by
  rw [← actionNonclosure_apply, ← actionNonclosure_apply]
  simp only [actionNonclosureMatrix, actionPlaquetteMatrix,
    barredUnitary_centralPhase_mul c hc A,
    barredUnitary_centralPhase_mul d hd B]

theorem oneWindowDefectSample_centralPhase
    (phase : Fin 4 → ℂ)
    (hphase : ∀ μ, star (phase μ) * phase μ = 1)
    (T : OneWindowTuple) :
    oneWindowDefectSample (centralPhaseTwist phase T) =
      oneWindowDefectSample T := by
  funext s
  exact windowNonclosure_centralPhaseTwist
    (phase s.1.1.1) (phase s.1.1.2)
    (hphase s.1.1.1) (hphase s.1.1.2)
    (T s.1.1.1) (T s.1.1.2) (standardBoundaryMatrixUnit s.2)

theorem oneWindowQuadratic_centralPhase
    (phase : Fin 4 → ℂ)
    (hphase : ∀ μ, star (phase μ) * phase μ = 1)
    (T : OneWindowTuple) :
    oneWindowQuadratic (centralPhaseTwist phase T) =
      oneWindowQuadratic T := by
  change quadraticDefectMatrix
      (oneWindowDefectSample (centralPhaseTwist phase T)) =
    quadraticDefectMatrix (oneWindowDefectSample T)
  rw [oneWindowDefectSample_centralPhase phase hphase T]

/-- One summand of the closed quadratic formula. -/
def closedPlaquetteQuadraticTerm (W : BoundaryMatrix) : BoundaryMatrix :=
  (16 : ℂ) • (1 : BoundaryMatrix) -
    (2 : ℂ) • ((Matrix.trace Wᴴ) • W + (Matrix.trace W) • Wᴴ)

theorem closedPlaquetteQuadraticTerm_frameGauge
    (G W : BoundaryMatrix) (hG : IsMatrixUnitary G) :
    closedPlaquetteQuadraticTerm (adjointAction G W) =
      adjointAction G (closedPlaquetteQuadraticTerm W) := by
  have hadjoint :
      (adjointAction G W)ᴴ = adjointAction G Wᴴ := by
    simp only [adjointAction, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [closedPlaquetteQuadraticTerm, closedPlaquetteQuadraticTerm,
    hadjoint, trace_adjointAction hG.1, trace_adjointAction hG.1]
  simp only [adjointAction, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    mul_assoc]
  rw [one_mul, hG.2]

/-- The complete six-plaquette quadratic is covariant under one common change
of the four-dimensional parent frame.  Unlike the earlier basis-covariance
statement, this theorem keeps the standard matrix-unit basis fixed and uses
the closed plaquette formula to prove that its sum is basis independent. -/
theorem oneWindowQuadratic_simultaneousFrameGauge
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (T : OneWindowTuple) (hT : IsUnitaryOneWindowTuple T) :
    oneWindowQuadratic (simultaneousFrameGauge G T) =
      adjointAction G (oneWindowQuadratic T) := by
  have hGT :
      IsUnitaryOneWindowTuple (simultaneousFrameGauge G T) := by
    intro μ
    exact isMatrixUnitary_mul
      (isMatrixUnitary_mul hG (hT μ)) (isMatrixUnitary_adjoint hG)
  rw [oneWindowQuadratic_closedFormula _ hGT,
    oneWindowQuadratic_closedFormula _ hT]
  change
    (∑ p : OrientedPlaquetteIndex,
      closedPlaquetteQuadraticTerm
        (matrixPlaquette
          ((simultaneousFrameGauge G T) p.1.1)
          ((simultaneousFrameGauge G T) p.1.2))) =
      adjointAction G
        (∑ p : OrientedPlaquetteIndex,
          closedPlaquetteQuadraticTerm
            (matrixPlaquette (T p.1.1) (T p.1.2)))
  calc
    _ = ∑ p : OrientedPlaquetteIndex,
          adjointAction G
            (closedPlaquetteQuadraticTerm
              (matrixPlaquette (T p.1.1) (T p.1.2))) := by
      apply Finset.sum_congr rfl
      intro p _
      rw [show
          matrixPlaquette
              ((simultaneousFrameGauge G T) p.1.1)
              ((simultaneousFrameGauge G T) p.1.2) =
            adjointAction G (matrixPlaquette (T p.1.1) (T p.1.2)) by
          exact matrixPlaquette_simultaneousFrameGauge
            G (T p.1.1) (T p.1.2) hG]
      exact closedPlaquetteQuadraticTerm_frameGauge
        G (matrixPlaquette (T p.1.1) (T p.1.2)) hG
    _ = _ := by
      simp only [adjointAction, Finset.mul_sum, Finset.sum_mul]

theorem oneWindowQuadratic_simultaneousFrameGauge_charpoly
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (T : OneWindowTuple) (hT : IsUnitaryOneWindowTuple T) :
    (oneWindowQuadratic (simultaneousFrameGauge G T)).charpoly =
      (oneWindowQuadratic T).charpoly := by
  rw [oneWindowQuadratic_simultaneousFrameGauge G hG T hT,
    adjointAction, Matrix.charpoly_mul_comm]
  simp only [← mul_assoc, hG.1, one_mul]

theorem oneWindowQuadratic_simultaneousFrameGauge_roots
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (T : OneWindowTuple) (hT : IsUnitaryOneWindowTuple T) :
    (oneWindowQuadratic (simultaneousFrameGauge G T)).charpoly.roots =
      (oneWindowQuadratic T).charpoly.roots := by
  rw [oneWindowQuadratic_simultaneousFrameGauge_charpoly G hG T hT]

/-- Composition laws for the two gauge operations used in the parent orbit. -/
theorem centralPhaseTwist_comp
    (first second : Fin 4 → ℂ) (T : OneWindowTuple) :
    centralPhaseTwist second (centralPhaseTwist first T) =
      centralPhaseTwist (fun μ => second μ * first μ) T := by
  funext μ
  simp_rw [centralPhaseTwist, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul]
  rw [smul_smul]

theorem centralPhaseTwist_inverse
    (phase : Fin 4 → ℂ)
    (hphase : ∀ μ, star (phase μ) * phase μ = 1)
    (T : OneWindowTuple) :
    centralPhaseTwist (fun μ => star (phase μ))
        (centralPhaseTwist phase T) = T := by
  rw [centralPhaseTwist_comp]
  funext μ
  simp_rw [centralPhaseTwist, Matrix.scalar_apply]
  rw [show (fun _ : Fin 4 => star (phase μ) * phase μ) =
      fun _ : Fin 4 => 1 by
    funext _
    exact hphase μ]
  simp

theorem simultaneousFrameGauge_comp
    (second first : BoundaryMatrix) (T : OneWindowTuple) :
    simultaneousFrameGauge second (simultaneousFrameGauge first T) =
      simultaneousFrameGauge (second * first) T := by
  funext μ
  exact adjointAction_comp second first (T μ)

theorem simultaneousFrameGauge_inverse
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (T : OneWindowTuple) :
    simultaneousFrameGauge Gᴴ (simultaneousFrameGauge G T) = T := by
  funext μ
  change adjointAction Gᴴ (adjointAction G (T μ)) = T μ
  simpa only [Function.comp_apply, id_eq] using
    congrFun (adjointAction_adjoint_inverse hG).1 (T μ)

theorem simultaneousFrameGauge_centralPhaseTwist
    (G : BoundaryMatrix) (phase : Fin 4 → ℂ) (T : OneWindowTuple) :
    simultaneousFrameGauge G (centralPhaseTwist phase T) =
      centralPhaseTwist phase (simultaneousFrameGauge G T) := by
  funext μ
  simp_rw [simultaneousFrameGauge, centralPhaseTwist,
    Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  simp only [adjointAction, Matrix.mul_smul, Matrix.smul_mul,
    simultaneousFrameGauge]

/-- The actual domain of one parent is the unitary subtype, not four
independently supplied matrices. -/
abbrev UnitaryParentWindow := {U : BoundaryMatrix // IsMatrixUnitary U}

/-- Two unitary parents are in the same one-window orbit when their four
derived branch components differ only by one common frame conjugation and by
the four central phases killed by the adjoint action. -/
def ParentWindowOrbitRel (U V : UnitaryParentWindow) : Prop :=
  ∃ (G : BoundaryMatrix) (phase : Fin 4 → ℂ),
    IsMatrixUnitary G ∧
    (∀ μ, star (phase μ) * phase μ = 1) ∧
    parentBoundaryBranchFamily V.1 =
      centralPhaseTwist phase
        (simultaneousFrameGauge G (parentBoundaryBranchFamily U.1))

/-- The temporal component recovers the ordinary projective conjugacy form of
every parent orbit.  The three other branch equations subsequently restrict
which common conjugations are admissible. -/
theorem parentWindowOrbitRel_temporal_form
    {U V : UnitaryParentWindow} (hUV : ParentWindowOrbitRel U V) :
    ∃ (G : BoundaryMatrix) (c : ℂ),
      IsMatrixUnitary G ∧ star c * c = 1 ∧
      V.1 = Matrix.scalar (Fin 4) c * adjointAction G U.1 := by
  rcases hUV with ⟨G, phase, hG, hphase, hfamily⟩
  refine ⟨G, phase 0, hG, hphase 0, ?_⟩
  have h0 := congrFun hfamily 0
  simpa [parentBoundaryBranchFamily_temporal, centralPhaseTwist,
    simultaneousFrameGauge] using h0

theorem centralPhaseTwist_apply_smul
    (phase : Fin 4 → ℂ) (T : OneWindowTuple) (μ : Fin 4) :
    centralPhaseTwist phase T μ = phase μ • T μ := by
  simp_rw [centralPhaseTwist, Matrix.scalar_apply,
    ← Matrix.smul_eq_diagonal_mul]

theorem parentBoundaryBranchFamily_relative
    (U : BoundaryMatrix) (hU : IsMatrixUnitary U) (μ : Fin 4) :
    (parentBoundaryBranchFamily U 0)ᴴ *
        parentBoundaryBranchFamily U μ = boundaryWindowBranch μ := by
  simp only [parentBoundaryBranchFamily, boundaryWindowBranch_temporal,
    mul_one, ← mul_assoc, hU.1, one_mul]

theorem phasedAdjoint_relative
    (G A B : BoundaryMatrix) (c d : ℂ) (hG : IsMatrixUnitary G) :
    (c • adjointAction G A)ᴴ * (d • adjointAction G B) =
      (star c * d) • adjointAction G (Aᴴ * B) := by
  simp only [Matrix.conjTranspose_smul, adjointAction,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_assoc]
  rw [← mul_assoc Gᴴ G, hG.1, one_mul]
  module

theorem adjointAction_mul_of_unitary
    (G A B : BoundaryMatrix) (hG : IsMatrixUnitary G) :
    adjointAction G (A * B) =
      adjointAction G A * adjointAction G B := by
  simp only [adjointAction, mul_assoc]
  rw [← mul_assoc Gᴴ G, hG.1, one_mul]

theorem boundaryWindowBranch_selfadjoint (μ : Fin 4) :
    (boundaryWindowBranch μ)ᴴ = boundaryWindowBranch μ := by
  have hwindow : (windowBranch μ)ᴴ = windowBranch μ := by
    simp [windowBranch, leftAction, twoSided_adjoint, pauli_selfadjoint]
  simpa [boundaryWindowBranch, windowToBoundary,
    Matrix.conjTranspose_reindex] using congrArg windowToBoundary hwindow

theorem boundaryWindowBranch_square (μ : Fin 4) :
    boundaryWindowBranch μ * boundaryWindowBranch μ = 1 := by
  calc
    boundaryWindowBranch μ * boundaryWindowBranch μ =
        (boundaryWindowBranch μ)ᴴ * boundaryWindowBranch μ := by
          rw [boundaryWindowBranch_selfadjoint]
    _ = 1 := (boundaryWindowBranch_unitary μ).1

theorem branchLineCoefficient_sign
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (μ : Fin 4) (r : ℂ)
    (hline : adjointAction G (boundaryWindowBranch μ) =
      r • boundaryWindowBranch μ) :
    r = 1 ∨ r = -1 := by
  have hmatrix :
      (r ^ 2) • (1 : BoundaryMatrix) = 1 := by
    calc
      (r ^ 2) • (1 : BoundaryMatrix) =
          (r • boundaryWindowBranch μ) *
            (r • boundaryWindowBranch μ) := by
              simp [smul_smul, pow_two, boundaryWindowBranch_square]
      _ = adjointAction G (boundaryWindowBranch μ) *
            adjointAction G (boundaryWindowBranch μ) := by rw [hline]
      _ = adjointAction G
            (boundaryWindowBranch μ * boundaryWindowBranch μ) := by
              rw [adjointAction_mul_of_unitary G _ _ hG]
      _ = adjointAction G 1 := by rw [boundaryWindowBranch_square]
      _ = 1 := by simp [adjointAction, hG.2]
  have hentry := congrFun (congrFun hmatrix 0) 0
  have hsquare : r ^ 2 = 1 := by
    simpa [Matrix.one_apply] using hentry
  exact sq_eq_one_iff.mp hsquare

/-- The non-temporal branch equations force the common frame change to
preserve every ordered Pauli branch line.  This is the actual normalizer
condition hidden inside the original four component equations. -/
theorem parentWindowOrbitRel_branchLineNormalizer
    {U V : UnitaryParentWindow} (hUV : ParentWindowOrbitRel U V) :
    ∃ (G : BoundaryMatrix) (phase : Fin 4 → ℂ),
      IsMatrixUnitary G ∧
      (∀ μ, star (phase μ) * phase μ = 1) ∧
      V.1 = Matrix.scalar (Fin 4) (phase 0) * adjointAction G U.1 ∧
      ∀ μ,
        adjointAction G (boundaryWindowBranch μ) =
          (phase 0 * star (phase μ)) • boundaryWindowBranch μ := by
  rcases hUV with ⟨G, phase, hG, hphase, hfamily⟩
  have htemporal :
      V.1 = Matrix.scalar (Fin 4) (phase 0) * adjointAction G U.1 := by
    have h0 := congrFun hfamily 0
    simpa [parentBoundaryBranchFamily_temporal, centralPhaseTwist,
      simultaneousFrameGauge] using h0
  refine ⟨G, phase, hG, hphase, htemporal, ?_⟩
  intro μ
  have hrelativeV := parentBoundaryBranchFamily_relative V.1 V.2 μ
  rw [hfamily] at hrelativeV
  simp only [centralPhaseTwist_apply_smul,
    simultaneousFrameGauge] at hrelativeV
  rw [phasedAdjoint_relative G
      (parentBoundaryBranchFamily U.1 0)
      (parentBoundaryBranchFamily U.1 μ)
      (phase 0) (phase μ) hG,
    parentBoundaryBranchFamily_relative U.1 U.2 μ] at hrelativeV
  have hcoefficient :
      (phase 0 * star (phase μ)) *
          (star (phase 0) * phase μ) = 1 := by
    calc
      _ = (star (phase 0) * phase 0) *
          (star (phase μ) * phase μ) := by ring
      _ = 1 := by rw [hphase 0, hphase μ, one_mul]
  calc
    adjointAction G (boundaryWindowBranch μ) =
        (1 : ℂ) • adjointAction G (boundaryWindowBranch μ) := by
          rw [one_smul]
    _ = ((phase 0 * star (phase μ)) *
          (star (phase 0) * phase μ)) •
            adjointAction G (boundaryWindowBranch μ) := by
          rw [hcoefficient]
    _ = (phase 0 * star (phase μ)) •
          ((star (phase 0) * phase μ) •
            adjointAction G (boundaryWindowBranch μ)) := by
          rw [smul_smul]
    _ = (phase 0 * star (phase μ)) • boundaryWindowBranch μ := by
          rw [hrelativeV]

theorem parentWindowOrbitRel_four_signs
    {U V : UnitaryParentWindow} (hUV : ParentWindowOrbitRel U V) :
    ∃ (G : BoundaryMatrix) (phase : Fin 4 → ℂ),
      IsMatrixUnitary G ∧
      (∀ μ, star (phase μ) * phase μ = 1) ∧
      V.1 = Matrix.scalar (Fin 4) (phase 0) * adjointAction G U.1 ∧
      ∀ μ,
        let r := phase 0 * star (phase μ)
        adjointAction G (boundaryWindowBranch μ) =
            r • boundaryWindowBranch μ ∧
          (r = 1 ∨ r = -1) := by
  obtain ⟨G, phase, hG, hphase, htemporal, hline⟩ :=
    parentWindowOrbitRel_branchLineNormalizer hUV
  refine ⟨G, phase, hG, hphase, htemporal, ?_⟩
  intro μ
  dsimp
  exact ⟨hline μ,
    branchLineCoefficient_sign G hG μ
      (phase 0 * star (phase μ)) (hline μ)⟩

/-- Squared magnitude of the parent trace, written without introducing a
square root.  It is insensitive to both unitary conjugation and a common
central phase. -/
def projectiveTraceNormSq (U : BoundaryMatrix) : ℂ :=
  star (Matrix.trace U) * Matrix.trace U

theorem trace_centralFrameAction
    (G U : BoundaryMatrix) (c : ℂ) (hG : IsMatrixUnitary G) :
    Matrix.trace (Matrix.scalar (Fin 4) c * adjointAction G U) =
      c * Matrix.trace U := by
  simp_rw [Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul]
  rw [Matrix.trace_smul, trace_adjointAction hG.1]
  simp [smul_eq_mul]

theorem projectiveTraceNormSq_orbit_invariant
    {U V : UnitaryParentWindow} (hUV : ParentWindowOrbitRel U V) :
    projectiveTraceNormSq V.1 = projectiveTraceNormSq U.1 := by
  obtain ⟨G, c, hG, hc, hV⟩ := parentWindowOrbitRel_temporal_form hUV
  rw [projectiveTraceNormSq, projectiveTraceNormSq, hV,
    trace_centralFrameAction G U.1 c hG, star_mul]
  calc
    star (Matrix.trace U.1) * star c * (c * Matrix.trace U.1) =
        (star c * c) *
          (star (Matrix.trace U.1) * Matrix.trace U.1) := by ring
    _ = star (Matrix.trace U.1) * Matrix.trace U.1 := by rw [hc, one_mul]

theorem parentWindowOrbitRel_refl (U : UnitaryParentWindow) :
    ParentWindowOrbitRel U U := by
  refine ⟨1, fun _ => 1, isMatrixUnitary_one, ?_, ?_⟩
  · intro μ
    norm_num
  · funext μ
    simp [parentBoundaryBranchFamily, centralPhaseTwist,
      simultaneousFrameGauge, adjointAction]

theorem parentWindowOrbitRel_symm
    {U V : UnitaryParentWindow} (hUV : ParentWindowOrbitRel U V) :
    ParentWindowOrbitRel V U := by
  rcases hUV with ⟨G, phase, hG, hphase, hfamily⟩
  refine ⟨Gᴴ, fun μ => star (phase μ), isMatrixUnitary_adjoint hG, ?_, ?_⟩
  · intro μ
    simpa only [star_star, mul_comm] using hphase μ
  · have hinverseFamily :
        simultaneousFrameGauge Gᴴ (parentBoundaryBranchFamily V.1) =
          centralPhaseTwist phase (parentBoundaryBranchFamily U.1) := by
      calc
        _ = simultaneousFrameGauge Gᴴ
              (centralPhaseTwist phase
                (simultaneousFrameGauge G
                  (parentBoundaryBranchFamily U.1))) := by rw [hfamily]
        _ = centralPhaseTwist phase
              (simultaneousFrameGauge Gᴴ
                (simultaneousFrameGauge G
                  (parentBoundaryBranchFamily U.1))) := by
              rw [simultaneousFrameGauge_centralPhaseTwist]
        _ = centralPhaseTwist phase
              (parentBoundaryBranchFamily U.1) := by
              rw [simultaneousFrameGauge_inverse G hG]
    calc
      parentBoundaryBranchFamily U.1 =
          centralPhaseTwist (fun μ => star (phase μ))
            (centralPhaseTwist phase
              (parentBoundaryBranchFamily U.1)) :=
        (centralPhaseTwist_inverse phase hphase
          (parentBoundaryBranchFamily U.1)).symm
      _ = centralPhaseTwist (fun μ => star (phase μ))
            (simultaneousFrameGauge Gᴴ
              (parentBoundaryBranchFamily V.1)) := by rw [hinverseFamily]

theorem parentWindowOrbitRel_trans
    {U V W : UnitaryParentWindow}
    (hUV : ParentWindowOrbitRel U V)
    (hVW : ParentWindowOrbitRel V W) :
    ParentWindowOrbitRel U W := by
  rcases hUV with ⟨G, phase, hG, hphase, hfamilyUV⟩
  rcases hVW with ⟨H, phase', hH, hphase', hfamilyVW⟩
  refine ⟨H * G, fun μ => phase' μ * phase μ,
    isMatrixUnitary_mul hH hG, ?_, ?_⟩
  · intro μ
    calc
      star (phase' μ * phase μ) * (phase' μ * phase μ) =
          (star (phase' μ) * phase' μ) *
            (star (phase μ) * phase μ) := by
              rw [star_mul]
              ring
      _ = 1 := by rw [hphase' μ, hphase μ, one_mul]
  · calc
      parentBoundaryBranchFamily W.1 =
          centralPhaseTwist phase'
            (simultaneousFrameGauge H
              (parentBoundaryBranchFamily V.1)) := hfamilyVW
      _ = centralPhaseTwist phase'
            (simultaneousFrameGauge H
              (centralPhaseTwist phase
                (simultaneousFrameGauge G
                  (parentBoundaryBranchFamily U.1)))) := by rw [hfamilyUV]
      _ = centralPhaseTwist phase'
            (centralPhaseTwist phase
              (simultaneousFrameGauge H
                (simultaneousFrameGauge G
                  (parentBoundaryBranchFamily U.1)))) := by
              rw [simultaneousFrameGauge_centralPhaseTwist]
      _ = centralPhaseTwist phase'
            (centralPhaseTwist phase
              (simultaneousFrameGauge (H * G)
                (parentBoundaryBranchFamily U.1))) := by
              rw [simultaneousFrameGauge_comp]
      _ = centralPhaseTwist (fun μ => phase' μ * phase μ)
            (simultaneousFrameGauge (H * G)
              (parentBoundaryBranchFamily U.1)) := by
              rw [centralPhaseTwist_comp]

theorem parentWindowOrbitRel_equivalence :
    Equivalence ParentWindowOrbitRel :=
  ⟨parentWindowOrbitRel_refl, parentWindowOrbitRel_symm,
    parentWindowOrbitRel_trans⟩

def parentBoundaryDefect (U : BoundaryMatrix) :
    (Fin 4 × Fin 4) → BoundaryDefect :=
  oneWindowDefect (parentBoundaryBranchFamily U)

def parentBoundaryQuadratic (U : BoundaryMatrix) : BoundaryMatrix :=
  oneWindowQuadratic (parentBoundaryBranchFamily U)

theorem parentBoundaryQuadratic_orbit_roots
    {U V : UnitaryParentWindow} (hOrbit : ParentWindowOrbitRel U V) :
    (parentBoundaryQuadratic V.1).charpoly.roots =
      (parentBoundaryQuadratic U.1).charpoly.roots := by
  rcases hOrbit with ⟨G, phase, hG, hphase, hfamily⟩
  simp only [parentBoundaryQuadratic, hfamily]
  rw [oneWindowQuadratic_centralPhase phase hphase]
  exact oneWindowQuadratic_simultaneousFrameGauge_roots
    G hG (parentBoundaryBranchFamily U.1)
      (parentBoundaryBranchFamily_unitary U.1 U.2)

theorem parentBoundaryQuadratic_posSemidef (U : BoundaryMatrix) :
    (parentBoundaryQuadratic U).PosSemidef := by
  exact quadraticDefectMatrix_posSemidef
    (oneWindowDefectSample (parentBoundaryBranchFamily U))

theorem parentBoundaryQuadratic_root_count (U : BoundaryMatrix) :
    (parentBoundaryQuadratic U).charpoly.roots.card = 4 := by
  exact oneWindowQuadratic_root_count (parentBoundaryBranchFamily U)

theorem parentBoundaryQuadratic_closedFormula
    (U : BoundaryMatrix) (hU : IsMatrixUnitary U) :
    parentBoundaryQuadratic U =
      ∑ p : OrientedPlaquetteIndex,
        let W := matrixPlaquette
          (parentBoundaryBranchFamily U p.1.1)
          (parentBoundaryBranchFamily U p.1.2)
        (16 : ℂ) • (1 : BoundaryMatrix) -
          (2 : ℂ) • ((Matrix.trace Wᴴ) • W + (Matrix.trace W) • Wᴴ) := by
  exact oneWindowQuadratic_closedFormula
    (parentBoundaryBranchFamily U)
    (parentBoundaryBranchFamily_unitary U hU)

/-- Every theorem proved for the former ambient tuple model applies to the
corrected domain only after this one-parent image substitution. -/
theorem parentBoundaryQuadratic_eq_restrictedAmbient
    (U : BoundaryMatrix) :
    parentBoundaryQuadratic U =
      oneWindowQuadratic (parentBoundaryBranchFamily U) := rfl

/-! ### A one-parent spectral audit -/

/-- A concrete nontrivial parent used to audit whether the numerical roots
are universal across all parent orbits. -/
def phaseParentI : BoundaryMatrix :=
  !![1, 0, 0, 0;
     0, Complex.I, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem phaseParentI_unitary : IsMatrixUnitary phaseParentI := by
  constructor <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [phaseParentI, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Matrix.one_apply]

def phaseParentIQuadratic : BoundaryMatrix :=
  !![32, 0, 0, 0;
     0, 64, 0, 0;
     0, 0, 32, 0;
     0, 0, 0, 64]

def boundaryWindowBranchExplicit : Fin 4 → BoundaryMatrix :=
  ![
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, 1],
    !![0, 0, 1, 0;
       0, 0, 0, 1;
       1, 0, 0, 0;
       0, 1, 0, 0],
    !![0, 0, -Complex.I, 0;
       0, 0, 0, -Complex.I;
       Complex.I, 0, 0, 0;
       0, Complex.I, 0, 0],
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, -1, 0;
       0, 0, 0, -1]
  ]

theorem boundaryWindowBranch_eq_explicit (μ : Fin 4) :
    boundaryWindowBranch μ = boundaryWindowBranchExplicit μ := by
  fin_cases μ <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [boundaryWindowBranch, boundaryWindowBranchExplicit,
      windowToBoundary, windowBranch, leftAction, twoSided, pauli,
      Matrix.kroneckerMap_apply, Matrix.transpose_apply, windowIndexEquiv] <;>
    simp [Matrix.one_apply]

def orientedPlaquetteOfFin : Fin 6 → OrientedPlaquetteIndex :=
  ![
    ⟨(0, 1), by decide⟩,
    ⟨(0, 2), by decide⟩,
    ⟨(0, 3), by decide⟩,
    ⟨(1, 2), by decide⟩,
    ⟨(1, 3), by decide⟩,
    ⟨(2, 3), by decide⟩
  ]

theorem orientedPlaquetteOfFin_bijective :
    Function.Bijective orientedPlaquetteOfFin := by
  decide

def orientedPlaquetteEquiv : Fin 6 ≃ OrientedPlaquetteIndex :=
  Equiv.ofBijective orientedPlaquetteOfFin orientedPlaquetteOfFin_bijective

theorem sum_orientedPlaquettes {A : Type*} [AddCommMonoid A]
    (f : OrientedPlaquetteIndex → A) :
    (∑ p, f p) = ∑ n : Fin 6, f (orientedPlaquetteEquiv n) := by
  exact (Fintype.sum_equiv orientedPlaquetteEquiv
    (fun n => f (orientedPlaquetteEquiv n)) f (fun _ => rfl)).symm

/-- The six plaquettes produced by the single parent `phaseParentI`.  These
are consequences of that one parent and the fixed Pauli branches; they are
not six additional inputs. -/
def phaseParentPlaquetteExplicit : Fin 6 → BoundaryMatrix :=
  ![
    !![1, 0, 0, 0;
       0, Complex.I, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, -Complex.I],
    !![1, 0, 0, 0;
       0, Complex.I, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, -Complex.I],
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, 1],
    !![-1, 0, 0, 0;
       0, -1, 0, 0;
       0, 0, -1, 0;
       0, 0, 0, -1],
    !![-1, 0, 0, 0;
       0, Complex.I, 0, 0;
       0, 0, -1, 0;
       0, 0, 0, -Complex.I],
    !![-1, 0, 0, 0;
       0, Complex.I, 0, 0;
       0, 0, -1, 0;
       0, 0, 0, -Complex.I]
  ]

set_option maxHeartbeats 1000000 in
theorem phaseParentPlaquette_eq_explicit (n : Fin 6) :
    matrixPlaquette
        (parentBoundaryBranchFamily phaseParentI
          (orientedPlaquetteEquiv n).1.1)
        (parentBoundaryBranchFamily phaseParentI
          (orientedPlaquetteEquiv n).1.2) =
      phaseParentPlaquetteExplicit n := by
  fin_cases n <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [parentBoundaryBranchFamily, boundaryWindowBranch_eq_explicit,
      boundaryWindowBranchExplicit, orientedPlaquetteEquiv,
      orientedPlaquetteOfFin, phaseParentI, phaseParentPlaquetteExplicit,
      matrixPlaquette, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.vecMul_apply_eq_sum, Fin.sum_univ_four]

theorem parentBoundaryQuadratic_phaseParentI :
    parentBoundaryQuadratic phaseParentI = phaseParentIQuadratic := by
  rw [parentBoundaryQuadratic_closedFormula phaseParentI phaseParentI_unitary]
  rw [sum_orientedPlaquettes]
  simp_rw [phaseParentPlaquette_eq_explicit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseParentPlaquetteExplicit, phaseParentIQuadratic,
      Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, Fin.sum_univ_six] <;>
    ring

def phaseParentISpectralLevels : Fin 4 → ℂ :=
  ![32, 64, 32, 64]

theorem phaseParentIQuadratic_eq_diagonal :
    phaseParentIQuadratic = Matrix.diagonal phaseParentISpectralLevels := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [phaseParentIQuadratic, phaseParentISpectralLevels,
      Matrix.diagonal]

/-- The characteristic polynomial of the audit parent has exactly the two
levels 32 and 64, each with algebraic multiplicity two. -/
theorem parentBoundaryQuadratic_phaseParentI_charpoly :
    (parentBoundaryQuadratic phaseParentI).charpoly =
      (Polynomial.X - Polynomial.C (32 : ℂ)) ^ 2 *
        (Polynomial.X - Polynomial.C (64 : ℂ)) ^ 2 := by
  rw [parentBoundaryQuadratic_phaseParentI,
    phaseParentIQuadratic_eq_diagonal, Matrix.charpoly_diagonal,
    Fin.prod_univ_four]
  simp [phaseParentISpectralLevels]
  ring

theorem parentBoundaryQuadratic_phaseParentI_roots :
    (parentBoundaryQuadratic phaseParentI).charpoly.roots =
      2 • {(32 : ℂ)} + 2 • {(64 : ℂ)} := by
  rw [parentBoundaryQuadratic_phaseParentI_charpoly]
  have h32 :
      (Polynomial.X - Polynomial.C (32 : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 32)
  have h64 :
      (Polynomial.X - Polynomial.C (64 : ℂ)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero 64)
  rw [Polynomial.roots_mul (mul_ne_zero h32 h64),
    Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

/-! ### The full one-parent phase family -/

/-- One parent `U(4)` window with an arbitrary unit-modulus phase in its
second matrix-unit coordinate. -/
def unitPhaseParent (z : ℂ) : BoundaryMatrix :=
  !![1, 0, 0, 0;
     0, z, 0, 0;
     0, 0, 1, 0;
     0, 0, 0, 1]

theorem trace_unitPhaseParent (z : ℂ) :
    Matrix.trace (unitPhaseParent z) = 3 + z := by
  norm_num [unitPhaseParent, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
  ring

/-- The algebraic cosine coordinate of a phase.  For `z = exp(iθ)` this is
`cos θ`; the definition itself does not assume a trigonometric
parameterization. -/
def phaseCosineCoordinate (z : ℂ) : ℂ :=
  (z + star z) / 2

def unitPhaseLowLevel (z : ℂ) : ℂ :=
  32 * (1 - phaseCosineCoordinate z)

def unitPhaseHighLevel (z : ℂ) : ℂ :=
  32 * (1 - phaseCosineCoordinate z) * (2 + phaseCosineCoordinate z)

def unitPhaseSpectralLevels (z : ℂ) : Fin 4 → ℂ :=
  ![unitPhaseLowLevel z, unitPhaseHighLevel z,
    unitPhaseLowLevel z, unitPhaseHighLevel z]

def unitPhaseExpectedQuadratic (z : ℂ) : BoundaryMatrix :=
  Matrix.diagonal (unitPhaseSpectralLevels z)

theorem unitPhaseParent_unitary (z : ℂ) (hz : star z * z = 1) :
    IsMatrixUnitary (unitPhaseParent z) := by
  have hz' : z * star z = 1 := by
    simpa [mul_comm] using hz
  constructor <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [unitPhaseParent, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four,
      Matrix.one_apply, hz, hz'] <;>
    assumption

def unitPhaseParentWindow (z : ℂ) (hz : star z * z = 1) :
    UnitaryParentWindow :=
  ⟨unitPhaseParent z, unitPhaseParent_unitary z hz⟩

theorem projectiveTraceNormSq_unitPhaseParent
    (z : ℂ) (hz : star z * z = 1) :
    projectiveTraceNormSq (unitPhaseParent z) =
      10 + 6 * phaseCosineCoordinate z := by
  rw [projectiveTraceNormSq, trace_unitPhaseParent]
  simp only [star_add, star_ofNat]
  rw [phaseCosineCoordinate]
  field_simp
  ring_nf
  rw [hz]
  ring

/-- On the phase slice, the cosine coordinate is genuine orbit data, not a
choice of representative.  Parents with different cosine coordinates cannot
belong to the same orbit. -/
theorem unitPhaseParent_orbit_cosine_eq
    (z w : ℂ) (hz : star z * z = 1) (hw : star w * w = 1)
    (hOrbit : ParentWindowOrbitRel
      (unitPhaseParentWindow z hz) (unitPhaseParentWindow w hw)) :
    phaseCosineCoordinate z = phaseCosineCoordinate w := by
  have hinvariant := projectiveTraceNormSq_orbit_invariant hOrbit
  change projectiveTraceNormSq (unitPhaseParent w) =
    projectiveTraceNormSq (unitPhaseParent z) at hinvariant
  rw [projectiveTraceNormSq_unitPhaseParent w hw,
    projectiveTraceNormSq_unitPhaseParent z hz] at hinvariant
  calc
    phaseCosineCoordinate z =
        ((10 + 6 * phaseCosineCoordinate z) - 10) / 6 := by ring
    _ = ((10 + 6 * phaseCosineCoordinate w) - 10) / 6 := by
      rw [← hinvariant]
    _ = phaseCosineCoordinate w := by ring

/-- The six plaquettes derived from the one parent `unitPhaseParent z`. -/
def unitPhaseParentPlaquetteExplicit (z : ℂ) : Fin 6 → BoundaryMatrix :=
  ![
    !![1, 0, 0, 0;
       0, z, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, star z],
    !![1, 0, 0, 0;
       0, z, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, star z],
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, 1, 0;
       0, 0, 0, 1],
    !![-1, 0, 0, 0;
       0, -1, 0, 0;
       0, 0, -1, 0;
       0, 0, 0, -1],
    !![-1, 0, 0, 0;
       0, -star z, 0, 0;
       0, 0, -1, 0;
       0, 0, 0, -z],
    !![-1, 0, 0, 0;
       0, -star z, 0, 0;
       0, 0, -1, 0;
       0, 0, 0, -z]
  ]

set_option maxHeartbeats 1000000 in
theorem unitPhaseParentPlaquette_eq_explicit
    (z : ℂ) (hz : star z * z = 1) (n : Fin 6) :
    matrixPlaquette
        (parentBoundaryBranchFamily (unitPhaseParent z)
          (orientedPlaquetteEquiv n).1.1)
        (parentBoundaryBranchFamily (unitPhaseParent z)
          (orientedPlaquetteEquiv n).1.2) =
      unitPhaseParentPlaquetteExplicit z n := by
  have hz' : z * star z = 1 := by
    simpa [mul_comm] using hz
  have hzzstar : z * z * star z = z := by
    calc
      z * z * star z = z * (z * star z) := by ring
      _ = z := by rw [hz']; simp
  have hzzstarSq : z * z * (star z * star z) = 1 := by
    calc
      z * z * (star z * star z) = (z * star z) * (z * star z) := by ring
      _ = 1 := by rw [hz']; norm_num
  have hzstarSq : z * (star z * star z) = star z := by
    calc
      z * (star z * star z) = (z * star z) * star z := by ring
      _ = star z := by rw [hz']; simp
  fin_cases n <;>
    ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [parentBoundaryBranchFamily, boundaryWindowBranch_eq_explicit,
      boundaryWindowBranchExplicit, orientedPlaquetteEquiv,
      orientedPlaquetteOfFin, unitPhaseParent,
      unitPhaseParentPlaquetteExplicit, matrixPlaquette, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_four, hz, hz'] <;>
    ring_nf <;>
    norm_num [pow_two, Complex.I_mul_I] <;>
    assumption

/-- Complete algebraic evaluation of the one-parent phase family. -/
theorem parentBoundaryQuadratic_unitPhaseParent
    (z : ℂ) (hz : star z * z = 1) :
    parentBoundaryQuadratic (unitPhaseParent z) =
      unitPhaseExpectedQuadratic z := by
  rw [parentBoundaryQuadratic_closedFormula
    (unitPhaseParent z) (unitPhaseParent_unitary z hz)]
  rw [sum_orientedPlaquettes]
  simp_rw [unitPhaseParentPlaquette_eq_explicit z hz]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [unitPhaseParentPlaquetteExplicit,
      unitPhaseExpectedQuadratic, unitPhaseSpectralLevels,
      unitPhaseLowLevel, unitPhaseHighLevel, phaseCosineCoordinate,
      Matrix.trace, Matrix.diag, Matrix.diagonal, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, Fin.sum_univ_six] <;>
    ring

theorem parentBoundaryQuadratic_unitPhaseParent_charpoly
    (z : ℂ) (hz : star z * z = 1) :
    (parentBoundaryQuadratic (unitPhaseParent z)).charpoly =
      (Polynomial.X - Polynomial.C (unitPhaseLowLevel z)) ^ 2 *
        (Polynomial.X - Polynomial.C (unitPhaseHighLevel z)) ^ 2 := by
  rw [parentBoundaryQuadratic_unitPhaseParent z hz,
    unitPhaseExpectedQuadratic, Matrix.charpoly_diagonal,
    Fin.prod_univ_four]
  simp [unitPhaseSpectralLevels]
  ring

theorem parentBoundaryQuadratic_unitPhaseParent_roots
    (z : ℂ) (hz : star z * z = 1) :
    (parentBoundaryQuadratic (unitPhaseParent z)).charpoly.roots =
      2 • {unitPhaseLowLevel z} + 2 • {unitPhaseHighLevel z} := by
  rw [parentBoundaryQuadratic_unitPhaseParent_charpoly z hz]
  have hLow :
      (Polynomial.X - Polynomial.C (unitPhaseLowLevel z)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  have hHigh :
      (Polynomial.X - Polynomial.C (unitPhaseHighLevel z)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Polynomial.X_sub_C_ne_zero _)
  rw [Polynomial.roots_mul (mul_ne_zero hLow hHigh),
    Polynomial.roots_pow, Polynomial.roots_pow,
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]

/-- Real coordinates on the unit circle, embedded as one complex parent
phase. -/
def circlePhase (c s : ℝ) : ℂ :=
  ⟨c, s⟩

theorem circlePhase_star_mul (c s : ℝ)
    (hcircle : c ^ 2 + s ^ 2 = 1) :
    star (circlePhase c s) * circlePhase c s = 1 := by
  have hcircleComplex : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by
    exact_mod_cast hcircle
  rw [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self]
  simp [circlePhase, Complex.normSq_apply]
  simpa [pow_two] using hcircleComplex

theorem phaseCosineCoordinate_circlePhase (c s : ℝ) :
    phaseCosineCoordinate (circlePhase c s) = (c : ℂ) := by
  apply Complex.ext <;>
    simp [phaseCosineCoordinate, circlePhase]

/-- The real two-level formula stated in the challenge. -/
theorem parentBoundaryQuadratic_circlePhase_roots
    (c s : ℝ) (hcircle : c ^ 2 + s ^ 2 = 1) :
    (parentBoundaryQuadratic
      (unitPhaseParent (circlePhase c s))).charpoly.roots =
      2 • {((32 * (1 - c) : ℝ) : ℂ)} +
        2 • {((32 * (1 - c) * (2 + c) : ℝ) : ℂ)} := by
  rw [parentBoundaryQuadratic_unitPhaseParent_roots
    (circlePhase c s) (circlePhase_star_mul c s hcircle)]
  rw [unitPhaseLowLevel, unitPhaseHighLevel,
    phaseCosineCoordinate_circlePhase]
  norm_num

theorem unitPhaseRealLevel_relation (c : ℝ) :
    32 * (1 - c) * (2 + c) = (32 * (1 - c)) * (2 + c) := by
  ring

theorem unitPhaseLowLevel_nonneg (c : ℝ) (hc : c ≤ 1) :
    0 ≤ 32 * (1 - c) := by
  positivity

theorem unitPhaseHighLevel_nonneg (c : ℝ)
    (hcLower : -1 ≤ c) (hcUpper : c ≤ 1) :
    0 ≤ 32 * (1 - c) * (2 + c) := by
  have hfirst : 0 ≤ 1 - c := sub_nonneg.mpr hcUpper
  have hsecond : 0 ≤ 2 + c := by linarith
  positivity

theorem unitPhaseLowLevelReal_injective :
    Function.Injective (fun c : ℝ => 32 * (1 - c)) := by
  intro c d h
  linarith

theorem unitPhaseLowLevelReal_eq_zero_iff (c : ℝ) :
    32 * (1 - c) = 0 ↔ c = 1 := by
  constructor <;> intro h
  · linarith
  · rw [h]
    norm_num

/-- The parent phase fixes the relation between these squared masses. -/
theorem unitPhase_massSquared_relation
    (c : ℝ) (hcLower : -1 ≤ c) (hcUpper : c ≤ 1) :
    massFromQuadraticLevel (32 * (1 - c) * (2 + c)) ^ 2 =
      (2 + c) * massFromQuadraticLevel (32 * (1 - c)) ^ 2 := by
  rw [massFromQuadraticLevel_sq _
      (unitPhaseHighLevel_nonneg c hcLower hcUpper),
    massFromQuadraticLevel_sq _
      (unitPhaseLowLevel_nonneg c hcUpper)]
  ring

/-- Every value in the interval `[0,64]` occurs as the lower level of a
unit-modulus one-parent phase. -/
theorem exists_circlePhase_with_lowLevel
    (level : ℝ) (hlevelLower : 0 ≤ level) (hlevelUpper : level ≤ 64) :
    ∃ c s : ℝ,
      -1 ≤ c ∧ c ≤ 1 ∧
      c ^ 2 + s ^ 2 = 1 ∧
      32 * (1 - c) = level := by
  let c : ℝ := 1 - level / 32
  have hcLower : -1 ≤ c := by
    dsimp [c]
    linarith
  have hcUpper : c ≤ 1 := by
    dsimp [c]
    linarith
  have hcircleNonneg : 0 ≤ 1 - c ^ 2 := by
    have hleft : 0 ≤ 1 - c := sub_nonneg.mpr hcUpper
    have hright : 0 ≤ 1 + c := by linarith
    have hproduct := mul_nonneg hleft hright
    nlinarith
  refine ⟨c, Real.sqrt (1 - c ^ 2), hcLower, hcUpper, ?_, ?_⟩
  · rw [Real.sq_sqrt hcircleNonneg]
    ring
  · dsimp [c]
    ring

theorem every_interval_level_occurs_in_parent_spectrum
    (level : ℝ) (hlevelLower : 0 ≤ level) (hlevelUpper : level ≤ 64) :
    ∃ c s : ℝ,
      c ^ 2 + s ^ 2 = 1 ∧
      (level : ℂ) ∈
        (parentBoundaryQuadratic
          (unitPhaseParent (circlePhase c s))).charpoly.roots := by
  obtain ⟨c, s, _, _, hcircle, hlevel⟩ :=
    exists_circlePhase_with_lowLevel level hlevelLower hlevelUpper
  refine ⟨c, s, hcircle, ?_⟩
  rw [parentBoundaryQuadratic_circlePhase_roots c s hcircle]
  simp [hlevel]

/-- Trigonometric form of the same one-parent phase. -/
def trigonometricParentPhase (θ : ℝ) : ℂ :=
  circlePhase (Real.cos θ) (Real.sin θ)

theorem trigonometricParentPhase_star_mul (θ : ℝ) :
    star (trigonometricParentPhase θ) *
        trigonometricParentPhase θ = 1 := by
  apply circlePhase_star_mul
  exact Real.cos_sq_add_sin_sq θ

theorem parentBoundaryQuadratic_trigonometricParentPhase_roots (θ : ℝ) :
    (parentBoundaryQuadratic
      (unitPhaseParent (trigonometricParentPhase θ))).charpoly.roots =
      2 • {((32 * (1 - Real.cos θ) : ℝ) : ℂ)} +
        2 • {((32 * (1 - Real.cos θ) *
          (2 + Real.cos θ) : ℝ) : ℂ)} := by
  exact parentBoundaryQuadratic_circlePhase_roots
    (Real.cos θ) (Real.sin θ) (Real.cos_sq_add_sin_sq θ)

/-- The parent-domain statement is a single-argument factorization, not an
independent `U(4)^4` quantification. -/
theorem parentWindowDefect_determinedByParent
    (U V : WindowOperator) (h : U = V) :
    parentWindowDefect U = parentWindowDefect V := by
  rw [h]

end
end BoundaryV2








































