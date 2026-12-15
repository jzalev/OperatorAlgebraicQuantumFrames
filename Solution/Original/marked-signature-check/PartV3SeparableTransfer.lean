module
public import PartV3ClosedEntanglement
@[expose] public section

/-! V.3(iii),(v): separability and the unselected partner marginal for the
actual receiving-step column, with an arbitrary finite retained algebra.
All branch cross terms remain present. -/
namespace PartV3SeparableTransfer
open BoundaryV2 ChallengeIV PartVPositiveTensor PartVLocalRecord
open PartV3ClosedEntanglement
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

variable {ι κ η ν : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] [Fintype ν] [DecidableEq ν]

theorem separable_congruence (P : Matrix η ι ℂ) (Q : Matrix ν κ ℂ)
    {X : Operator (ι × κ)} (hX : Separable X) :
    Separable ((P ⊗ₖ Q)*X*(P ⊗ₖ Q)ᴴ) := by
  obtain ⟨n,A,B,h,rfl⟩ := hX
  refine ⟨n,(fun i => P*A i*Pᴴ),(fun i => Q*B i*Qᴴ),?_,?_⟩
  · intro i
    constructor
    · simpa only [Matrix.conjTranspose_conjTranspose] using
        (h i).1.conjTranspose_mul_mul_same Pᴴ
    · simpa only [Matrix.conjTranspose_conjTranspose] using
        (h i).2.conjTranspose_mul_mul_same Qᴴ
  · simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul]

theorem separable_isometric_iff (P : Matrix η ι ℂ) (Q : Matrix ν κ ℂ)
    (hP : Pᴴ*P=1) (hQ : Qᴴ*Q=1) (X : Operator (ι × κ)) :
    Separable ((P ⊗ₖ Q)*X*(P ⊗ₖ Q)ᴴ) ↔ Separable X := by
  constructor
  · intro h
    have hr := separable_congruence Pᴴ Qᴴ h
    have he : (Pᴴ ⊗ₖ Qᴴ)*((P ⊗ₖ Q)*X*(P ⊗ₖ Q)ᴴ)*(Pᴴ ⊗ₖ Qᴴ)ᴴ=X := by
      calc
        _ = ((Pᴴ*P) ⊗ₖ (Qᴴ*Q))*X*(((Pᴴ*P) ⊗ₖ (Qᴴ*Q))ᴴ) := by
          simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_mul,
            Matrix.conjTranspose_conjTranspose,Matrix.mul_kronecker_mul,Matrix.mul_assoc]
        _ = X := by rw [hP,hQ,Matrix.one_kronecker_one]; simp
    rwa [he] at hr
  · exact separable_congruence P Q

theorem complete_eq_insert (V : U4) (X : Operator (Fin 4 × κ)) :
    complete V X = ((1:M4) ⊗ₖ insertTemporal)*aligned V X*
      ((1:M4) ⊗ₖ insertTemporal)ᴴ := by
  simp only [complete,column_eq,aligned,adjointAction,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

theorem complete_separable_iff (V : U4) (X : Operator (Fin 4 × κ)) :
    Separable (complete V X) ↔ Separable (aligned V X) := by
  rw [complete_eq_insert]
  exact separable_isometric_iff (1:M4) (insertTemporal (κ:=κ))
    (by simp) insertTemporal_gram (aligned V X)

theorem marginal_local_unitary (U : Operator ι) (hU : Uᴴ*U=1)
    (X : Operator (ι × κ)) :
    marginal ((U ⊗ₖ (1:Operator κ))*X*(U ⊗ₖ (1:Operator κ))ᴴ)=marginal X := by
  apply Matrix.ext_iff_trace_mul_right.mpr
  intro A
  rw [marginal_expectation,marginal_expectation]
  have he : (U ⊗ₖ (1:Operator κ))ᴴ*((1:Operator ι) ⊗ₖ A)*
      (U ⊗ₖ (1:Operator κ))=(1:Operator ι) ⊗ₖ A := by
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,mul_one,one_mul,mul_one,hU]
  calc
    _ = Matrix.trace ((U ⊗ₖ (1:Operator κ)) *
        (X*((U ⊗ₖ (1:Operator κ))ᴴ*((1:Operator ι) ⊗ₖ A)))) := by
      simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((X*((U ⊗ₖ (1:Operator κ))ᴴ*
        ((1:Operator ι) ⊗ₖ A)))*(U ⊗ₖ (1:Operator κ))) :=
      Matrix.trace_mul_comm _ _
    _ = Matrix.trace (X*((U ⊗ₖ (1:Operator κ))ᴴ*
        ((1:Operator ι) ⊗ₖ A)*(U ⊗ₖ (1:Operator κ)))) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [he]

theorem four_branch_partner (V : U4) (X : Operator (Fin 4 × κ)) :
    (∑ μ : Fin 4, block (aligned V X) μ μ)=marginal X := by
  change marginal (aligned V X)=marginal X
  exact marginal_local_unitary (pauliDirection V) (pauliDirection_unitary V).1 X




end
end PartV3SeparableTransfer
