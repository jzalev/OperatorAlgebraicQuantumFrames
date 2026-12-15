module
public import PartVConditionalCarriers
@[expose] public section

/-! General pure source classification. The coefficient operator is
arbitrary: no paired-source form is imposed. Invertible local congruences
are used only inside the algebraic proof of the separability criterion;
they are not additional physical refinement operations. -/
namespace PartVPureSource
open BoundaryV2 PartVPositiveTensor PartVEntangledCarriers
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem separable_local (P Q : Operator Label) {ρ : Operator (Label × Label)}
    (hρ : Separable ρ) : Separable (adjointAction (P ⊗ₖ Q) ρ) := by
  obtain ⟨n,A,B,h,rfl⟩ := hρ
  refine ⟨n,(fun i => adjointAction P (A i)),(fun i => adjointAction Q (B i)),?_,?_⟩
  · intro i
    constructor
    · simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
        (h i).1.conjTranspose_mul_mul_same Pᴴ
    · simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
        (h i).2.conjTranspose_mul_mul_same Qᴴ
  · simp only [adjointAction,Matrix.mul_sum,Matrix.sum_mul,Matrix.conjTranspose_kronecker,
      Matrix.mul_kronecker_mul]

theorem outer_twoSided (P Q A : Operator Label) :
    adjointAction (twoSided P Q) (rawOuter A A)=rawOuter (P*A*Q) (P*A*Q) := by
  rw [adjointAction,outer_left,outer_right,act_twoSided]

theorem separable_twoSided (P Q : (Operator Label)ˣ) (A : Operator Label) :
    Separable (rawOuter ((P:Operator Label)*A*(Q:Operator Label))
      ((P:Operator Label)*A*(Q:Operator Label))) ↔ Separable (rawOuter A A) := by
  constructor
  · intro h
    have ht := separable_local ((↑(P⁻¹)):Operator Label) ((↑(Q⁻¹)):Operator Label)ᵀ h
    change Separable (adjointAction (twoSided (↑(P⁻¹)) (↑(Q⁻¹)))
      (rawOuter ((P:Operator Label)*A*(Q:Operator Label))
        ((P:Operator Label)*A*(Q:Operator Label)))) at ht
    rw [outer_twoSided] at ht
    have hi : ((↑(P⁻¹)):Operator Label)*((P:Operator Label)*A*(Q:Operator Label))*
        ((↑(Q⁻¹)):Operator Label)=A := by
      calc
        _ = (((↑(P⁻¹)):Operator Label)*(P:Operator Label))*A*
          ((Q:Operator Label)*((↑(Q⁻¹)):Operator Label)) := by
            simp only [Matrix.mul_assoc]
        _ = A := by rw [Units.inv_mul,Units.mul_inv,one_mul,mul_one]
    rw [hi] at ht
    exact ht
  · intro h
    have ht := separable_local (P:Operator Label) (Q:Operator Label)ᵀ h
    change Separable (adjointAction (twoSided (P:Operator Label) (Q:Operator Label))
      (rawOuter A A)) at ht
    rwa [outer_twoSided] at ht

theorem identity_coefficient (a : Label → ℂ) :
    coefficient (Equiv.refl Label) a=Matrix.diagonal a := by
  ext i j
  by_cases h : i=j
  · subst j; simp [coefficient]
  · simp [coefficient,h,Ne.symm h]

theorem diagonal_separable (a : Label → ℂ) :
    Separable (rawOuter (Matrix.diagonal a) (Matrix.diagonal a)) ↔
      (Matrix.diagonal a).rank≤1 := by
  rw [← identity_coefficient,← paired,paired_separable_iff,identity_coefficient,
    Matrix.rank_diagonal,Fintype.card_le_one_iff]
  constructor
  · intro h ⟨i,hi⟩ ⟨j,hj⟩
    exact Subtype.ext (h i j hi hj)
  · intro h i j hi hj
    exact congrArg Subtype.val (h ⟨i,hi⟩ ⟨j,hj⟩)

theorem pure_separable_iff (A : Operator Label) :
    Separable (rawOuter A A) ↔ A.rank≤1 := by
  obtain ⟨V,U,e,hV,hU,h⟩ := Matrix.exists_rank_normal_form A
  obtain ⟨V,rfl⟩ := hV
  obtain ⟨U,rfl⟩ := hU
  let a : Label → ℂ := fun i => Sum.elim (fun _ => 1) (fun _ => 0) (e i)
  have hn : (V:Operator Label)*A*(U:Operator Label)=Matrix.diagonal a := by
    rw [h,← Matrix.diagonal_one,← Matrix.diagonal_zero,Matrix.fromBlocks_diagonal,
      Matrix.submatrix_diagonal_equiv]
    rfl
  have hr : ((V:Operator Label)*A*(U:Operator Label)).rank=A.rank := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _
      ((Matrix.isUnit_iff_isUnit_det _).mp U.isUnit),
      Matrix.rank_mul_eq_right_of_isUnit_det _ _
        ((Matrix.isUnit_iff_isUnit_det _).mp V.isUnit)]
  calc
    Separable (rawOuter A A) ↔
      Separable (rawOuter ((V:Operator Label)*A*(U:Operator Label))
        ((V:Operator Label)*A*(U:Operator Label))) := (separable_twoSided V U A).symm
    _ ↔ ((V:Operator Label)*A*(U:Operator Label)).rank≤1 := by
      rw [hn]; exact diagonal_separable a
    _ ↔ A.rank≤1 := by rw [hr]

theorem left_marginal (A : Operator Label) :
    leftMarginal (rawOuter A A)=A*Aᴴ := by
  ext i j
  simp only [leftMarginal,rawOuter,Matrix.vecMulVec_apply,vec,
    Matrix.mul_apply,Matrix.conjTranspose_apply,Pi.star_apply]

theorem marginal_rank (A : Operator Label) :
    (leftMarginal (rawOuter A A)).rank=A.rank := by
  rw [left_marginal,Matrix.rank_self_mul_conjTranspose]



end
end PartVPureSource
