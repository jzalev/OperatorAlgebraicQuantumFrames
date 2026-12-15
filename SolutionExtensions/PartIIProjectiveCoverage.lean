module
public import ChallengeIV.Core
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
@[expose] public section

/-! II.4(iii): determinant one of the unitary adjoint action, and the
scalar ambiguity of its implementing unitary/generator. The logarithm-branch
and record-class assertion is not silently inferred from determinant one. -/
namespace PartIIProjectiveCoverage
open BoundaryV2
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
variable {i : Type*} [Fintype i] [DecidableEq i]

theorem barredUnitary_det_one (U : Operator i) (hU : IsMatrixUnitary U) :
    (barredUnitary U).det=1 := by
  have hd : U.det*star U.det=1 := by
    have h := congrArg Matrix.det hU.2
    simpa only [Matrix.det_mul,Matrix.det_conjTranspose,Matrix.det_one] using h
  simp only [barredUnitary,twoSided,Matrix.det_kronecker,Matrix.det_transpose,Matrix.det_conjTranspose]
  rw [← mul_pow,hd,one_pow]

theorem scalar_generator_ambiguity (H X : Operator i) (z : ℂ) :
    (H+z • (1:Operator i))*X-X*(H+z • (1:Operator i))=H*X-X*H := by
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one]
  abel

theorem adjoint_generator_trace_zero (H : Operator i) :
    (twoSided H 1-twoSided 1 H).trace=0 := by
  simp only [twoSided,Matrix.trace_sub,Matrix.trace_kronecker,Matrix.trace_transpose]
  ring

theorem implementing_unitary_mod_scalar [Nonempty i] (U : Operator i)
    (hU : IsMatrixUnitary U) :
    barredUnitary U=1 ↔ ∃ z : ℂ,U=Matrix.scalar i z ∧ star z*z=1 :=
  barredUnitary_eq_one_iff_scalar_phase hU

end
end PartIIProjectiveCoverage
