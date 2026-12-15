module
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.InnerProductSpace.PiL2
@[expose] public section

/-!
# Setup and §2(iii) · finite operator and superoperator coordinates
All matrices here are coordinates on a finite support. The two indices of a
Liouville matrix each range over a *pair* of Hilbert-space indices. Entries of an
operator are vectorized in (row, column) order. The pairing is the unscaled trace.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

abbrev Operator (ι : Type*) := Matrix ι ι ℂ
abbrev Superoperator (ι : Type*) := Matrix (ι × ι) (ι × ι) ℂ

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def E (a b : ι) : Operator ι := Matrix.single a b 1
def T (α β : ι × ι) : Superoperator ι := Matrix.single α β 1
def vec (X : Operator ι) (α : ι × ι) : ℂ := X α.1 α.2
def act (S : Superoperator ι) (X : Operator ι) : Operator ι :=
  fun a b => (S *ᵥ vec X) (a, b)

/-- Liouville matrix of X ↦ A X B, with row index first in each pair. -/
def twoSided (A B : Operator ι) : Superoperator ι := A ⊗ₖ Bᵀ
def barP (P : Operator ι) : Superoperator ι := twoSided P P
def leftAction (V : Operator ι) : Superoperator ι := twoSided V 1
def rawOuter (A B : Operator ι) : Superoperator ι :=
  Matrix.vecMulVec (vec A) (star (vec B))

omit [Fintype ι] in
theorem T_twoSided (a b i j : ι) :
    T (a,b) (i,j) = twoSided (E a i) (E j b) := by
  simp [twoSided, T, E, Matrix.single_kronecker_single]

omit [DecidableEq ι] in
theorem act_twoSided (A B X : Operator ι) : act (twoSided A B) X = A * X * B := by
  apply Matrix.ext
  intro a b
  simp only [act, twoSided, vec, Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  ring

theorem T_act (a b i j : ι) (X : Operator ι) :
    act (T (a,b) (i,j)) X = X i j • E a b := by
  rw [T_twoSided, act_twoSided]
  simp [E]

theorem T_mul (α β γ δ : ι × ι) :
    T α β * T γ δ = if β = γ then T α δ else 0 := by
  by_cases h : β = γ
  · subst γ; simp [T]
  · simp [T, h, Matrix.single_mul_single_of_ne]

omit [Fintype ι] in
theorem T_adjoint (α β : ι × ι) : (T α β)ᴴ = T β α := by
  ext p q
  simp [T, Matrix.single_apply, Matrix.conjTranspose_apply, and_comm]

theorem T_sum_diagonal : (∑ α : ι × ι, T α α) = (1 : Superoperator ι) :=
  Matrix.sum_single_one

theorem expand_superoperator (S : Superoperator ι) :
    S = ∑ α, ∑ β, S α β • T α β := by
  simpa [T] using Matrix.matrix_eq_sum_single S

omit [DecidableEq ι] in
theorem twoSided_mul (A B C D : Operator ι) :
    twoSided A B * twoSided C D = twoSided (A * C) (D * B) := by
  simp only [twoSided, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem twoSided_adjoint (A B : Operator ι) :
    (twoSided A B)ᴴ = twoSided Aᴴ Bᴴ := by
  rw [twoSided, Matrix.conjTranspose_kronecker]
  rfl

omit [DecidableEq ι] in
theorem barP_projection (P : Operator ι) (hP : P * P = P) (hstar : Pᴴ = P) :
    barP P * barP P = barP P ∧ (barP P)ᴴ = barP P := by
  constructor <;> simp only [barP, twoSided_mul, twoSided_adjoint, hP, hstar]

theorem lift_left_unitary (V : Operator ι) (hl : Vᴴ * V = 1) (hr : V * Vᴴ = 1) :
    (leftAction V)ᴴ * leftAction V = 1 ∧ leftAction V * (leftAction V)ᴴ = 1 := by
  have hone : twoSided (1 : Operator ι) 1 = 1 := by
    simp [twoSided]
  constructor <;> simp only [leftAction, twoSided_adjoint, twoSided_mul, Matrix.conjTranspose_one,
    one_mul, hl, hr, hone]

/-- The output on every supported old operator is (1-P) V P X. -/
theorem outside_left (P V X : Operator ι) (hleft : P * X = X) (hright : X * P = X) :
    V * X - act (barP P) (V * X) = ((1 - P) * V * P) * X := by
  rw [barP, act_twoSided]
  simp only [sub_mul, one_mul, mul_assoc, hleft, hright]

omit [DecidableEq ι] in
theorem vec_act (S : Superoperator ι) (X : Operator ι) :
    vec (act S X) = S *ᵥ vec X := rfl

omit [DecidableEq ι] in
theorem outer_left (S : Superoperator ι) (A B : Operator ι) :
    S * rawOuter A B = rawOuter (act S A) B := by
  simp only [rawOuter, Matrix.mul_vecMulVec, vec_act]

omit [Fintype ι] [DecidableEq ι] in
theorem outer_adjoint (A B : Operator ι) : (rawOuter A B)ᴴ = rawOuter B A := by
  ext p q
  simp [rawOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]

omit [DecidableEq ι] in
theorem outer_right (S : Superoperator ι) (A B : Operator ι) :
    rawOuter A B * Sᴴ = rawOuter A (act S B) := by
  have h := congrArg Matrix.conjTranspose (outer_left S B A)
  simpa only [Matrix.conjTranspose_mul, outer_adjoint] using h

omit [DecidableEq ι] in
theorem barP_outer (P A B : Operator ι) (hP : Pᴴ = P) :
    barP P * rawOuter A B * barP P = rawOuter (P * A * P) (P * B * P) := by
  have hs : (barP P)ᴴ = barP P := by simp only [barP, twoSided_adjoint, hP]
  have right := outer_right (barP P) (act (barP P) A) B
  rw [hs] at right
  rw [outer_left, right]
  simp only [barP, act_twoSided]

omit [Fintype ι] in
theorem rawOuter_E (a b i j : ι) : rawOuter (E a b) (E i j) = T (a,b) (i,j) := by
  ext ⟨r,s⟩ ⟨u,v⟩
  simp only [rawOuter, vec, E, T, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.single_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

theorem innovation_on_T (P V : Operator ι) (a b i j : ι)
    (hl : P * E a b = E a b) (hr : E a b * P = E a b) :
    (1 - barP P) * leftAction V * T (a,b) (i,j) =
      rawOuter (((1 - P) * V * P) * E a b) (E i j) := by
  rw [← rawOuter_E, mul_assoc, outer_left, outer_left]
  congr 1
  apply Matrix.ext
  intro r s
  have hv : act (leftAction V) (E a b) = V * E a b := by simp [leftAction, act_twoSided]
  rw [hv, ← outside_left P V _ hl hr]
  simp [act, vec, Matrix.sub_mulVec]

omit [DecidableEq ι] in
/-- Trace pairing equals the product-coordinate dot product for matrix entries. -/
theorem trace_pair (A B : Operator ι) :
    star (vec A) ⬝ᵥ vec B = Matrix.trace (Aᴴ * B) := by
  simp only [vec, dotProduct, Pi.star_apply, Fintype.sum_prod_type, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

omit [DecidableEq ι] in
theorem outer_mul (A B C D : Operator ι) :
    rawOuter A B * rawOuter C D = Matrix.trace (Bᴴ * C) • rawOuter A D := by
  rw [rawOuter, rawOuter, Matrix.vecMulVec_mul_vecMulVec, trace_pair]
  ext p q
  simp only [rawOuter, Matrix.vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem raw_corner_scale (Q : Operator ι) (hQ : Qᴴ * Q = 1) :
    rawOuter Q Q * rawOuter Q Q = (Fintype.card ι : ℂ) • rawOuter Q Q := by
  rw [outer_mul, hQ, Matrix.trace_one]

omit [DecidableEq ι] in
theorem coordinate_record (P X : Operator ι) : act (barP P) X = P * X * P :=
  act_twoSided _ _ _

/-- The record/remainder identities hold at either operator level. -/
def compatible {R : Type*} [Ring R] (P U U' : R) : Prop := P * (U' - U) * P = 0

theorem compatible_iff {R : Type*} [Ring R] (P U U' : R) :
    compatible P U U' ↔ P * U' * P = P * U * P := by
  simp only [compatible, mul_sub, sub_mul, sub_eq_zero]

theorem record_transfer {R : Type*} [Ring R] (P P' U : R)
    (h₁ : P' * P = P) (h₂ : P * P' = P) :
    P' * U * P' = P * U * P + P' * (U - P * U * P) * P' := by
  have h : P' * (P * U * P) * P' = P * U * P := by
    calc
      _ = (P' * P) * U * (P * P') := by simp only [mul_assoc]
      _ = _ := by rw [h₁, h₂]
  rw [mul_sub, sub_mul, h]; abel

theorem cross_trace_insertion (P U V : Operator ι)
    (hP : P * P = P) (hstar : Pᴴ = P) (hV : Vᴴ * V = 1) :
    Matrix.trace ((P * U * P)ᴴ * (Vᴴ * V) * (U - P * U * P)) = 0 := by
  have h : P * (U - P * U * P) * P = 0 := by
    have hp : P * (P * U * P) * P = P * U * P := by
      calc
        _ = (P * P) * U * (P * P) := by simp only [mul_assoc]
        _ = _ := by rw [hP]
    rw [mul_sub, sub_mul, hp, sub_self]
  rw [hV, mul_one]
  calc
    _ = Matrix.trace (Uᴴ * (P * (U - P * U * P) * P)) := by
      simp only [Matrix.conjTranspose_mul, hstar, mul_assoc]
      rw [Matrix.trace_mul_comm P]
      simp only [mul_assoc]
    _ = 0 := by rw [h, mul_zero, Matrix.trace_zero]

end
end BoundaryV2
