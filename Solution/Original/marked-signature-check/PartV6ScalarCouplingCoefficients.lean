module
public import PartV6RectangularWindowCoupling
@[expose] public section

/-!
Evaluate the prescribed scalar projections on the three extracted terms.
Reference generator scales are inputs fixed before extraction, as required
by IV.5(vi); they are not normalized using the term being tested.

These are exact coefficient formulas. A coefficient is an exact scalar
coupling only when the already stated residual vanishes. A common coupling
must in addition agree across all prescribed directions of that factor.
-/
namespace PartV6ScalarCouplingCoefficients
open BoundaryV2 ChallengeIV PartV6CouplingExtraction PartV6RectangularWindowCoupling
open PartV6CouplingEvaluationCases PartV6DerivedCouplingTensors
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section TensorCoefficients
variable {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β]

omit [DecidableEq α] [Nonempty α] in
theorem coefficient_left_identity (H B : Operator α) :
    coefficient (H ⊗ₖ (1:Operator β)) (B ⊗ₖ (1:Operator β))=coefficient H B := by
  have hn : (Fintype.card β:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [coefficient,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.trace_kronecker,Matrix.trace_one]
  exact mul_div_mul_right _ _ hn

omit [DecidableEq β] [Nonempty β] in
theorem coefficient_right_identity (H B : Operator β) :
    coefficient (-((1:Operator α) ⊗ₖ Hᵀ)) (-((1:Operator α) ⊗ₖ Bᵀ))=
      coefficient H B := by
  have hn : (Fintype.card α:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [coefficient,neg_mul_neg,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.trace_kronecker,Matrix.trace_one,← Matrix.transpose_mul,Matrix.trace_transpose]
  rw [Matrix.trace_mul_comm B H]
  exact mul_div_mul_left _ _ hn

omit [Nonempty α] in
theorem coefficient_centered (H B : Operator α) (htrace : H.trace=0) :
    coefficient H (centered B)=coefficient H B := by
  simp only [coefficient,centered,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,htrace,mul_zero,sub_zero]

theorem coefficient_scalar_identity (q b : ℂ) (hq : q≠0) :
    coefficient (q • (1:Operator α)) (b • (1:Operator α))=b/q := by
  have hn : (Fintype.card α:ℂ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [coefficient,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,
    smul_smul,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul]
  field_simp

end TensorCoefficients

section ActualCoefficients
variable {α β : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
  [Fintype β] [DecidableEq β] [Nonempty β]

theorem actual_left_coefficient (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1)
    (H3 : Operator α) (htrace : H3.trace=0) :
    coefficient (H3 ⊗ₖ (1:Operator β)) (extractLeft (actualRectangle V T JL JR))=
      coefficient H3 (JLᴴ*T*JL) := by
  rw [(actual_rectangle_three_parts V T hT JL JR hL hR).1]
  change coefficient (H3 ⊗ₖ (1:Operator β))
    (centered (JLᴴ*T*JL) ⊗ₖ (1:Operator β))= _
  rw [coefficient_left_identity,coefficient_centered _ _ htrace]

theorem actual_right_coefficient (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1)
    (H2 : Operator β) (htrace : H2.trace=0) :
    coefficient (-((1:Operator α) ⊗ₖ H2ᵀ)) (extractRight (actualRectangle V T JL JR))=
      coefficient H2 (JRᴴ*T*JR) := by
  rw [(actual_rectangle_three_parts V T hT JL JR hL hR).2.1]
  change coefficient (-((1:Operator α) ⊗ₖ H2ᵀ))
    (-((1:Operator α) ⊗ₖ (centered (JRᴴ*T*JR))ᵀ))= _
  rw [coefficient_right_identity,coefficient_centered _ _ htrace]

theorem actual_relative_coefficient (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) (q : ℂ) (hq : q≠0) :
    coefficient (q • (1:Operator (α × β))) (extractRelative (actualRectangle V T JL JR))=
      (matrixTraceMean (JLᴴ*T*JL)-matrixTraceMean (JRᴴ*T*JR))/q := by
  rw [(actual_rectangle_three_parts V T hT JL JR hL hR).2.2]
  exact coefficient_scalar_identity q _ hq

omit [Fintype α] [DecidableEq α] [Nonempty α] in
theorem compression_hermitian (T : M) (hT : T.IsHermitian) (J : Matrix Index α ℂ) :
    (Jᴴ*T*J).IsHermitian := by
  change (Jᴴ*T*J)ᴴ=Jᴴ*T*J
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hT.eq,
    Matrix.mul_assoc]

omit [DecidableEq α] [Nonempty α] in
theorem mean_hermitian_real (A : Operator α) (hA : A.IsHermitian) :
    star (matrixTraceMean A)=matrixTraceMean A := by
  change (starRingEnd ℂ) (A.trace/(Fintype.card α:ℂ))= _
  rw [map_div₀]
  change star A.trace/star (Fintype.card α:ℂ)= _
  rw [← Matrix.trace_conjTranspose,hA.eq]
  change A.trace/star (Fintype.card α:ℂ)=A.trace/(Fintype.card α:ℂ)
  simp

theorem actual_left_coefficient_real (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1)
    (H3 : Operator α) (hH3 : H3.IsHermitian) (htrace : H3.trace=0) :
    star (coefficient (H3 ⊗ₖ (1:Operator β)) (extractLeft (actualRectangle V T JL JR)))=
      coefficient (H3 ⊗ₖ (1:Operator β)) (extractLeft (actualRectangle V T JL JR)) := by
  rw [actual_left_coefficient V T hT JL JR hL hR H3 htrace]
  exact coefficient_real H3 _ hH3 (compression_hermitian T hT JL)

theorem actual_right_coefficient_real (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1)
    (H2 : Operator β) (hH2 : H2.IsHermitian) (htrace : H2.trace=0) :
    star (coefficient (-((1:Operator α) ⊗ₖ H2ᵀ)) (extractRight (actualRectangle V T JL JR)))=
      coefficient (-((1:Operator α) ⊗ₖ H2ᵀ)) (extractRight (actualRectangle V T JL JR)) := by
  rw [actual_right_coefficient V T hT JL JR hL hR H2 htrace]
  exact coefficient_real H2 _ hH2 (compression_hermitian T hT JR)

theorem actual_relative_coefficient_real (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) (q : ℝ) (hq : q≠0) :
    star (coefficient ((q:ℂ) • (1:Operator (α × β)))
      (extractRelative (actualRectangle V T JL JR)))=
      coefficient ((q:ℂ) • (1:Operator (α × β)))
        (extractRelative (actualRectangle V T JL JR)) := by
  have hn : (q:ℂ)≠0 := by exact_mod_cast hq
  rw [actual_relative_coefficient V T hT JL JR hL hR (q:ℂ) hn]
  change (starRingEnd ℂ) ((_ - _)/(q:ℂ))= _
  rw [map_div₀,map_sub]
  change (star (matrixTraceMean (JLᴴ*T*JL))-
      star (matrixTraceMean (JRᴴ*T*JR)))/star (q:ℂ)= _
  rw [mean_hermitian_real _ (compression_hermitian T hT JL),
    mean_hermitian_real _ (compression_hermitian T hT JR)]
  simp only [Complex.star_def,Complex.conj_ofReal]

omit [Fintype α] [DecidableEq α] [Nonempty α] [Fintype β] in
theorem left_tensor_eq_iff (A B : Operator α) :
    A ⊗ₖ (1:Operator β)=B ⊗ₖ (1:Operator β) ↔ A=B := by
  constructor
  · intro he
    let b0 : β := Classical.choice inferInstance
    ext a b
    have hh := congrArg (fun X : Operator (α × β) => X (a,b0) (b,b0)) he
    simpa only [Matrix.kroneckerMap_apply,Matrix.one_apply,ite_true,mul_one] using hh
  · intro he
    rw [he]

omit [Fintype α] [Fintype β] [DecidableEq β] [Nonempty β] in
theorem right_tensor_eq_iff (A B : Operator β) :
    (1:Operator α) ⊗ₖ Aᵀ=(1:Operator α) ⊗ₖ Bᵀ ↔ A=B := by
  constructor
  · intro he
    let a0 : α := Classical.choice inferInstance
    ext a b
    have hh := congrArg (fun X : Operator (α × β) => X (a0,b) (a0,a)) he
    simpa only [Matrix.kroneckerMap_apply,Matrix.one_apply,ite_true,one_mul,
      Matrix.transpose_apply] using hh
  · intro he
    rw [he]

theorem actual_left_factorization_iff (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) (H3 : Operator α) (g : ℂ) :
    extractLeft (actualRectangle V T JL JR)=g • (H3 ⊗ₖ (1:Operator β)) ↔
      centered (JLᴴ*T*JL)=g • H3 := by
  rw [(actual_rectangle_three_parts V T hT JL JR hL hR).1]
  change centered (JLᴴ*T*JL) ⊗ₖ (1:Operator β)=g • (H3 ⊗ₖ (1:Operator β)) ↔ _
  rw [← Matrix.smul_kronecker,left_tensor_eq_iff]

theorem actual_right_factorization_iff (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) (H2 : Operator β) (g : ℂ) :
    extractRight (actualRectangle V T JL JR)=g • (-((1:Operator α) ⊗ₖ H2ᵀ)) ↔
      centered (JRᴴ*T*JR)=g • H2 := by
  rw [(actual_rectangle_three_parts V T hT JL JR hL hR).2.1]
  change -((1:Operator α) ⊗ₖ (centered (JRᴴ*T*JR))ᵀ)=
      g • (-((1:Operator α) ⊗ₖ H2ᵀ)) ↔ _
  rw [smul_neg,neg_inj,← Matrix.kronecker_smul,← Matrix.transpose_smul,
    right_tensor_eq_iff]

theorem actual_relative_factorization (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) (q : ℂ) (hq : q≠0) :
    extractRelative (actualRectangle V T JL JR)=
      coefficient (q • (1:Operator (α × β)))
        (extractRelative (actualRectangle V T JL JR)) •
          (q • (1:Operator (α × β))) := by
  rw [actual_relative_coefficient V T hT JL JR hL hR q hq,
    (actual_rectangle_three_parts V T hT JL JR hL hR).2.2,
    smul_smul,div_mul_cancel₀ _ hq]

omit [Fintype α] in
theorem scalar_identity_eq_zero_iff (z : ℂ) : z • (1:Operator α)=0 ↔ z=0 := by
  constructor
  · intro he
    let a0 : α := Classical.choice inferInstance
    have hh := congrArg (fun X : Operator α => X a0 a0) he
    simpa only [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,ite_true,mul_one,
      Matrix.zero_apply] using hh
  · intro he
    rw [he,zero_smul]

theorem actual_relative_zero_reference (V : U4) (T : M) (hT : T.IsHermitian)
    (JL : Matrix Index α ℂ) (JR : Matrix Index β ℂ)
    (hL : JLᴴ*JL=1) (hR : JRᴴ*JR=1) :
    (∃ g : ℂ,extractRelative (actualRectangle V T JL JR)=g • (0:Operator (α × β))) ↔
      matrixTraceMean (JLᴴ*T*JL)=matrixTraceMean (JRᴴ*T*JR) := by
  simp only [smul_zero,exists_const]
  rw [(actual_rectangle_three_parts V T hT JL JR hL hR).2.2,
    scalar_identity_eq_zero_iff,sub_eq_zero]

end ActualCoefficients















end
end PartV6ScalarCouplingCoefficients
