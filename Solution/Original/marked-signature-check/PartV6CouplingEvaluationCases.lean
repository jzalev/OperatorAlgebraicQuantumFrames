module
public import PartV6WindowCouplingResponse
@[expose] public section

/-!
Approved V.6(iv)(e): explicit rectangular dimensional cases and the
zero-residual scalar-factor criterion. The candidate coefficient is proved
real for Hermitian inputs, rather than made real by definition. No theorem
here assumes or asserts that the actual window residual vanishes.
-/
namespace PartV6CouplingEvaluationCases
open BoundaryV2 ChallengeIV PartV6DerivedCouplingTensors
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def centered {κ : Type*} [Fintype κ] [DecidableEq κ] (H : Operator κ) : Operator κ :=
  H-matrixTraceMean H • 1

omit [DecidableEq α] [DecidableEq β] in
theorem leftTensor_trace (K : Operator (α × β)) : (leftTensor K).trace=K.trace := by
  simp only [leftTensor,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]

omit [DecidableEq α] [DecidableEq β] in
theorem rightTensor_trace (K : Operator (α × β)) : (rightTensor K).trace=K.trace := by
  simp only [rightTensor,Matrix.trace,Matrix.diag,Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem centered_rectangular_trace (HL : Operator α) (HR : Operator β)
    (K : Operator (α × β)) :
    (rectangularGenerator HL HR*K).trace=
      (centered HL*leftTensor K).trace-(centered HR*rightTensor K).trace+
        (matrixTraceMean HL-matrixTraceMean HR)*K.trace := by
  rw [rectangular_trace]
  simp only [centered,Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,leftTensor_trace,rightTensor_trace]
  ring

theorem entrywise_rectangular_trace (HL : Operator α) (HR : Operator β)
    (K : Operator (α × β)) :
    (rectangularGenerator HL HR*K).trace=
      (∑ a : α,∑ b : α,HL a b*∑ n : β,K (b,n) (a,n))-
        ∑ m : β,∑ n : β,HR m n*∑ a : α,K (a,m) (a,n) := by
  rw [rectangular_trace]
  rfl

theorem centered_one (H : Operator (Fin 1)) : centered H=0 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [centered,matrixTraceMean,Matrix.trace,Matrix.diag]

theorem left_one_case (HL : Operator (Fin 1)) (HR : Operator β)
    (K : Operator (Fin 1 × β)) :
    (rectangularGenerator HL HR*K).trace=
      -(centered HR*rightTensor K).trace+
        (matrixTraceMean HL-matrixTraceMean HR)*K.trace := by
  rw [centered_rectangular_trace,centered_one]
  simp only [Matrix.zero_mul,Matrix.trace_zero,zero_sub]

theorem right_one_case (HL : Operator α) (HR : Operator (Fin 1))
    (K : Operator (α × Fin 1)) :
    (rectangularGenerator HL HR*K).trace=
      (centered HL*leftTensor K).trace+
        (matrixTraceMean HL-matrixTraceMean HR)*K.trace := by
  rw [centered_rectangular_trace,centered_one]
  simp only [Matrix.zero_mul,Matrix.trace_zero,sub_zero]

theorem both_one_case (HL HR : Operator (Fin 1)) (K : Operator (Fin 1 × Fin 1)) :
    (rectangularGenerator HL HR*K).trace=
      (matrixTraceMean HL-matrixTraceMean HR)*K.trace := by
  rw [left_one_case,centered_one]
  simp only [Matrix.zero_mul,Matrix.trace_zero,neg_zero,zero_add]

omit [DecidableEq ι] in
theorem isolated_commutator_trace (S O : Operator ι) :
    (Complex.I • (S*O-O*S)).trace=0 := by
  rw [Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_mul_comm S O]
  simp

def coefficient (H B : Operator ι) : ℂ := (H*B).trace/(H*H).trace

def residual (H B : Operator ι) : Operator ι := B-coefficient H B • H

def residualSquare (H B : Operator ι) : ℂ :=
  ((residual H B)ᴴ*residual H B).trace

omit [DecidableEq ι] in
theorem denominator_nonzero (H : Operator ι) (hH : H.IsHermitian) (hn : H≠0) :
    (H*H).trace≠0 := by
  have hz := Matrix.trace_conjTranspose_mul_self_eq_zero_iff (A:=H)
  rw [hH.eq] at hz
  exact fun h => hn (hz.mp h)

omit [DecidableEq ι] in
theorem hermitian_trace_real (H B : Operator ι)
    (hH : H.IsHermitian) (hB : B.IsHermitian) :
    star (H*B).trace=(H*B).trace := by
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hH.eq,hB.eq]
  exact Matrix.trace_mul_comm _ _

omit [DecidableEq ι] in
theorem coefficient_real (H B : Operator ι)
    (hH : H.IsHermitian) (hB : B.IsHermitian) :
    star (coefficient H B)=coefficient H B := by
  change (starRingEnd ℂ) ((H*B).trace/(H*H).trace)=_
  rw [map_div₀]
  change star ((H*B).trace)/star ((H*H).trace)=_
  rw [hermitian_trace_real H B hH hB,
    hermitian_trace_real H H hH hH]
  rfl

omit [DecidableEq ι] in
theorem coefficient_of_factorization (H B : Operator ι) (hH : H.IsHermitian)
    (hn : H≠0) (g : ℂ) (he : B=g • H) : coefficient H B=g := by
  rw [coefficient,he,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  exact mul_div_cancel_right₀ g (denominator_nonzero H hH hn)

omit [DecidableEq ι] in
theorem residual_zero_iff (H B : Operator ι) :
    residualSquare H B=0 ↔ B=coefficient H B • H := by
  rw [residualSquare,Matrix.trace_conjTranspose_mul_self_eq_zero_iff,residual,sub_eq_zero]

omit [DecidableEq ι] in
theorem residual_nonnegative (H B : Operator ι) : 0≤residualSquare H B :=
  (Matrix.posSemidef_conjTranspose_mul_self (residual H B)).trace_nonneg

omit [DecidableEq ι] in
/-- The exact real scalar exists iff the computed residual is zero.
The equality is a criterion, not a supplied conservation or coupling law. -/
theorem real_scalar_factorization_iff (H B : Operator ι)
    (hH : H.IsHermitian) (hB : B.IsHermitian) :
    (∃ g : ℝ,B=(g:ℂ) • H) ↔ residualSquare H B=0 := by
  constructor
  · rintro ⟨g,hg⟩
    by_cases hn : H=0
    · subst H
      have hb : B=0 := by simpa only [smul_zero] using hg
      subst B
      simp [residualSquare,residual]
    · rw [residual_zero_iff,coefficient_of_factorization H B hH hn (g:ℂ) hg]
      exact hg
  · intro hr
    have hc := coefficient_real H B hH hB
    have him : (coefficient H B).im=0 := by
      have hi := congrArg Complex.im hc
      simp only [Complex.star_def,Complex.conj_im] at hi
      linarith
    refine ⟨(coefficient H B).re,?_⟩
    have he : ((coefficient H B).re:ℂ)=coefficient H B := by
      apply Complex.ext <;> simp [him]
    rw [he]
    exact (residual_zero_iff H B).mp hr

omit [Fintype ι] [DecidableEq ι] in
theorem zero_direction_case (B : Operator ι) :
    (∃ g : ℝ,B=(g:ℂ) • (0:Operator ι)) ↔ B=0 := by simp














end
end PartV6CouplingEvaluationCases
