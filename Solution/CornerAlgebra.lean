module
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Algebra.Star.StarAlgHom
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
@[expose] public section

/-!
# A finite algebra of equivalent scalar corners

Start in a complex unital star algebra. No Hilbert space, prior matrix
representation, dimension, spanning condition or preferred order is used.
The input consists of a nonzero scalar corner and a finite orthogonal
resolution of the unit by its unitary translates. The scalar-corner and
resolution hypotheses are explicit. The matrix units, their spanning
property, unique coefficients and algebra structure are conclusions.
-/

namespace PalomarChallenge.CornerAlgebra
noncomputable section
set_option autoImplicit false

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]
variable {P : A} {ι : Type*} [Fintype ι]

/-- The corner is scalar in the algebraic sense. Its support is nonzero. -/
structure Resolution (P : A) (ι : Type*) [Fintype ι] where
  nonzero : P ≠ 0
  selfadjoint : star P = P
  idempotent : P * P = P
  scalar : ∀ x : A, ∃ z : ℂ, P * x * P = z • P
  u : ι → unitary A
  disjoint : ∀ i j : ι, i ≠ j →
    ((u i : A) * P * star (u i : A)) * ((u j : A) * P * star (u j : A)) = 0
  total : ∑ i, (u i : A) * P * star (u i : A) = 1

namespace Resolution
variable (d : Resolution P ι)

/-- The partial isometry from P to the i-th translate. -/
def v (i : ι) : A := (d.u i : A) * P

def E (i j : ι) : A := (d.u i : A) * P * star (d.u j : A)

theorem v_P (i : ι) : d.v i * P = d.v i := by
  rw [v, mul_assoc, d.idempotent]

theorem star_v (i : ι) : star (d.v i) = P * star (d.u i : A) := by
  rw [v, star_mul, d.selfadjoint]

theorem E_eq (i j : ι) : d.E i j = d.v i * star (d.v j) := by
  rw [d.star_v, ← mul_assoc, d.v_P]
  rfl

theorem E_star (i j : ι) : star (d.E i j) = d.E j i := by
  rw [d.E_eq, star_mul, star_star, d.E_eq]

theorem E_sum : ∑ i, d.E i i = 1 := d.total

theorem star_v_mul_self (i : ι) : star (d.v i) * d.v i = P := by
  rw [d.star_v, v, mul_assoc, ← mul_assoc (star (d.u i : A)), (d.u i).property.1,
      one_mul, d.idempotent]

theorem star_v_mul_of_ne {i j : ι} (hne : i ≠ j) : star (d.v i) * d.v j = 0 := by
  have h : d.E i i * d.E j j = 0 := d.disjoint i j hne
  have hi : star (d.v i) * d.E i i = star (d.v i) := by
    rw [d.E_eq, ← mul_assoc, d.star_v_mul_self, d.star_v, ← mul_assoc, d.idempotent]
  have hj : d.E j j * d.v j = d.v j := by
    rw [d.E_eq, mul_assoc, d.star_v_mul_self, d.v_P]
  exact calc
    _ = (star (d.v i) * d.E i i) * (d.E j j * d.v j) := by rw [hi,hj]
    _ = 0 := by rw [mul_assoc, ← mul_assoc (d.E i i), h, zero_mul, mul_zero]

theorem E_mul [DecidableEq ι] (i j k l : ι) :
    d.E i j * d.E k l = if j = k then d.E i l else 0 := by
  rw [d.E_eq, d.E_eq k, mul_assoc, ← mul_assoc (star (d.v j))]
  by_cases h : j = k
  · subst k
    rw [ite_eq_left rfl, d.star_v_mul_self, ← mul_assoc, d.v_P, d.E_eq]
  · rw [ite_eq_right h, d.star_v_mul_of_ne h, zero_mul, mul_zero]

/-- Matrix coefficients obtained by restriction to the original scalar corner. -/
def coefficients (x : A) : Matrix ι ι ℂ :=
  Matrix.of fun i j => Classical.choose (d.scalar (star (d.u i : A) * x * (d.u j : A)))

theorem coeff_spec (x : A) (i j : ι) :
    star (d.v i) * x * d.v j = d.coefficients x i j • P := by
  have h := Classical.choose_spec (d.scalar (star (d.u i : A) * x * (d.u j : A)))
  rw [d.star_v, v, coefficients, Matrix.of_apply, ← h]
  simp only [mul_assoc]

theorem coeff_unique (x : A) (i j : ι) (z : ℂ)
    (h : star (d.v i) * x * d.v j = z • P) : d.coefficients x i j = z :=
  smul_left_injective ℂ d.nonzero ((d.coeff_spec x i j).symm.trans h)

theorem coeff_add (x y : A) :
    d.coefficients (x + y) = d.coefficients x + d.coefficients y := by
  ext i j
  apply d.coeff_unique
  rw [mul_add, add_mul, d.coeff_spec, d.coeff_spec, Matrix.add_apply, add_smul]

theorem coeff_smul (z : ℂ) (x : A) :
    d.coefficients (z • x) = z • d.coefficients x := by
  ext i j
  apply d.coeff_unique
  rw [mul_smul_comm, smul_mul_assoc, d.coeff_spec, Matrix.smul_apply, smul_assoc]

theorem coeff_star [StarModule ℂ A] (x : A) : d.coefficients (star x) = star (d.coefficients x) := by
  ext i j
  apply d.coeff_unique
  have h := congrArg star (d.coeff_spec x j i)
  simpa only [star_mul, star_star, mul_assoc, star_smul, d.selfadjoint, Matrix.star_apply] using h

theorem coeff_mul (x y : A) :
    d.coefficients (x * y) = d.coefficients x * d.coefficients y := by
  ext i j
  apply d.coeff_unique
  rw [Matrix.mul_apply, Finset.sum_smul]
  calc
    _ = star (d.v i) * x * (∑ k, d.E k k) * (y * d.v j) := by
      rw [d.E_sum, mul_one]
      simp only [mul_assoc]
    _ = _ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      rw [d.E_eq, ← mul_assoc _ (d.v k) (star (d.v k)), mul_assoc (star (d.v i) * x * d.v k),
        ← mul_assoc (star (d.v k)), d.coeff_spec, d.coeff_spec, smul_mul_assoc,
        mul_smul_comm, d.idempotent, smul_smul]

/-- Rebuild an algebra element from a finite array of complex numbers. -/
def expand (M : Matrix ι ι ℂ) : A := ∑ i, ∑ j, M i j • d.E i j

/-- Spanning follows by inserting the resolution on each side of x. -/
theorem expand_coeff (x : A) : d.expand (d.coefficients x) = x := by
  calc
    _ = (∑ i, d.E i i) * x * (∑ j, d.E j j) := by
      rw [expand, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [d.E_eq, d.E_eq i i, d.E_eq j j]
      rw [mul_assoc (d.v i) (star (d.v i)), ← mul_assoc _ (d.v j),
        mul_assoc (d.v i) _ (d.v j), d.coeff_spec, mul_smul_comm, d.v_P, smul_mul_assoc]
    _ = x := by rw [d.E_sum, one_mul, mul_one]

theorem coeff_expand (M : Matrix ι ι ℂ) : d.coefficients (d.expand M) = M := by
  classical
  ext i j
  apply d.coeff_unique
  rw [expand, Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_eq_single j]
    · rw [d.E_eq, mul_smul_comm, smul_mul_assoc, ← mul_assoc,
        d.star_v_mul_self, mul_assoc, d.star_v_mul_self, d.idempotent]
    · intro k _ hne
      rw [mul_smul_comm, smul_mul_assoc, mul_assoc, d.E_eq, mul_assoc,
        d.star_v_mul_of_ne hne, mul_zero, mul_zero, smul_zero]
    · simp
  · intro k _ hne
    rw [Finset.mul_sum]
    have h : ∀ l, star (d.v i) * (M k l • d.E k l) = 0 := by
      intro l
      rw [mul_smul_comm, d.E_eq, ← mul_assoc, d.star_v_mul_of_ne hne.symm, zero_mul, smul_zero]
    simp [h]
  · simp

theorem unique_expansion (x : A) : ∃! M : Matrix ι ι ℂ, d.expand M = x := by
  refine ⟨d.coefficients x, d.expand_coeff x, ?_⟩
  rintro M rfl
  exact (d.coeff_expand M).symm

/-- The original algebra is a full matrix star algebra. -/
def coordinates [StarModule ℂ A] : A ≃⋆ₐ[ℂ] Matrix ι ι ℂ where
  toFun := d.coefficients
  invFun := d.expand
  left_inv := d.expand_coeff
  right_inv := d.coeff_expand
  map_mul' := d.coeff_mul
  map_add' := d.coeff_add
  map_star' := d.coeff_star
  map_smul' := d.coeff_smul

theorem coordinates_E [StarModule ℂ A] [DecidableEq ι] (i j : ι) :
    d.coordinates (d.E i j) = Matrix.single i j 1 := by
  apply (show Function.Injective d.coordinates.symm from d.coordinates.symm.injective)
  rw [StarAlgEquiv.symm_apply_apply]
  change d.E i j = d.expand (Matrix.single i j 1)
  rw [expand, Finset.sum_eq_single i]
  · simp [Matrix.single_apply]
  · intro k _ hne
    simp [Ne.symm hne]
  · simp

include d in
/-- The square dimension comes from the corner resolution. -/
theorem dimension [StarModule ℂ A] :
    Module.finrank ℂ A = Fintype.card ι * Fintype.card ι := by
  classical
  rw [d.coordinates.toAlgEquiv.toLinearEquiv.finrank_eq]
  simp [Module.finrank_matrix]

variable {κ : Type*} [Fintype κ]

include d in
/-- The cardinality is independent even of the scalar corner chosen. -/
theorem card_eq [StarModule ℂ A] {Q : A} (e : Resolution Q κ) :
    Fintype.card ι = Fintype.card κ := by
  have h := d.dimension.symm.trans e.dimension
  exact Nat.mul_self_inj.mp h

/-! ## Change of resolution

Fix the original corner P and match the finite labels. The two choices of
partial isometries determine a unitary intertwiner. Uniqueness refers to
the full partial isometries, including their phases.
-/
variable (e : Resolution P κ) (f : ι ≃ κ)

def changeOfFrame : A := ∑ i : ι, e.v (f i) * star (d.v i)

theorem change_v (i : ι) : d.changeOfFrame e f * d.v i = e.v (f i) := by
  rw [changeOfFrame, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [mul_assoc, d.star_v_mul_self, e.v_P]
  · intro k _ hki
    rw [mul_assoc, d.star_v_mul_of_ne hki, mul_zero]
  · simp

theorem change_star :
    star (d.changeOfFrame e f) = e.changeOfFrame d f.symm := by
  rw [changeOfFrame, star_sum, changeOfFrame, ← f.sum_comp]
  simp only [star_mul, star_star, Equiv.symm_apply_apply]

/-- Equality on all partial isometries separates arbitrary algebra elements. -/
theorem ext_on_v {x y : A} (h : ∀ i, x * d.v i = y * d.v i) : x = y := by
  calc
    x = x * (∑ i, d.E i i) := by rw [d.E_sum, mul_one]
    _ = y * (∑ i, d.E i i) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [d.E_eq, ← mul_assoc, h, mul_assoc]
    _ = y := by rw [d.E_sum, mul_one]

theorem change_unitary : d.changeOfFrame e f ∈ unitary A := by
  constructor
  · apply d.ext_on_v
    intro i
    rw [mul_assoc, d.change_v, d.change_star, e.change_v, Equiv.symm_apply_apply, one_mul]
  · apply e.ext_on_v
    intro i
    rw [mul_assoc, d.change_star, e.change_v, d.change_v, Equiv.apply_symm_apply, one_mul]

theorem change_unique :
    ∃! w : A, w ∈ unitary A ∧ ∀ i, w * d.v i = e.v (f i) := by
  refine ⟨d.changeOfFrame e f, ⟨d.change_unitary e f, d.change_v e f⟩, ?_⟩
  rintro w ⟨_,hw⟩
  exact d.ext_on_v fun i => (hw i).trans (d.change_v e f i).symm

theorem change_E (i j : ι) :
    d.changeOfFrame e f * d.E i j * star (d.changeOfFrame e f) =
      e.E (f i) (f j) := by
  rw [d.E_eq, e.E_eq, ← mul_assoc, d.change_v, mul_assoc, ← star_mul, d.change_v]

theorem change_coefficients (x : A) (i j : ι) :
    e.coefficients (d.changeOfFrame e f * x * star (d.changeOfFrame e f)) (f i) (f j) =
      d.coefficients x i j := by
  apply e.coeff_unique
  rw [← d.change_v e f i, ← d.change_v e f j, star_mul]
  have hu : star (d.changeOfFrame e f) * d.changeOfFrame e f = 1 :=
    (d.change_unitary e f).1
  simp only [mul_assoc]
  rw [← mul_assoc (star (d.changeOfFrame e f)) (d.changeOfFrame e f), hu, one_mul,
      ← mul_assoc (star (d.changeOfFrame e f)) (d.changeOfFrame e f), hu, one_mul,
      ← mul_assoc, d.coeff_spec]

end Resolution
end
end PalomarChallenge.CornerAlgebra
