module
public import PartVEntangledCarriers
public import PartVPauliCarrierDilation
@[expose] public section

/-! Arbitrary local measurement directions on a two-carrier operator.
The projection is the diagonal block of the EXISTING closed Pauli
dilation in its fixed Pauli coordinates. It is not a new measurement rule.
The conditional partner is derived for every coefficient operator A. -/
namespace PartVConditionalCarriers
open BoundaryV2 ChallengeIV PartVLocalRecord PartVEntangledCarriers PartVPauliCarrierDilation
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000

def partner (A : Operator Label) (μ : Label) : Operator Label :=
  fun ν ξ => A μ ν * star (A μ ξ)

theorem partner_positive (A : Operator Label) (μ : Label) :
    (partner A μ).PosSemidef := Matrix.posSemidef_vecMulVec_self_star _

theorem conditional_block (A : Operator Label) (μ : Label) :
    closedPauliBoundaryBlock (rawOuter A A) μ μ =
      Matrix.single μ μ (1:ℂ) ⊗ₖ partner A μ := by
  rw [closedPauliBoundaryBlock_eq]
  have he : boundaryMatrixUnit μ μ = Matrix.single μ μ (1:ℂ) := rfl
  rw [he,← prefix_eq,corner_formula]
  congr 1

theorem arbitrary_direction (F A : Operator Label) (μ : Label) :
    closedPauliBoundaryBlock
      (adjointAction (F ⊗ₖ (1:Operator Label)) (rawOuter A A)) μ μ =
        Matrix.single μ μ (1:ℂ) ⊗ₖ partner (F*A) μ := by
  have hf : F ⊗ₖ (1:Operator Label) = leftAction F := by simp [leftAction,twoSided]
  rw [hf,adjointAction,outer_left,outer_right]
  simp only [leftAction,act_twoSided,mul_one]
  exact conditional_block (F*A) μ

/-- Normalization, when used for likelihoods, divides by the actual
selected operator's own nonzero trace. -/
theorem conditional_trace (A : Operator Label) (μ : Label) :
    (closedPauliBoundaryBlock (rawOuter A A) μ μ).trace=(partner A μ).trace := by
  rw [conditional_block,Matrix.trace_kronecker]
  simp

theorem conditional_nonzero (A : Operator Label) (μ : Label) :
    partner A μ≠0 ↔ (partner A μ).trace≠0 :=
  not_congr (partner_positive A μ).trace_eq_zero_iff.symm

theorem partner_pairing (π : Equiv.Perm Label) (a : Label → ℂ) (μ : Label) :
    partner (coefficient π a) μ = Matrix.single (π μ) (π μ) (a μ*star (a μ)) := by
  ext ν ξ
  by_cases hν : ν=π μ <;> by_cases hξ : ξ=π μ <;>
    simp [partner,coefficient,Matrix.single_apply,hν,hξ] <;> aesop

theorem conditional_partner_weight (π : Equiv.Perm Label) (a : Label → ℂ)
    (μ ν : Label) :
    Matrix.trace (partner (coefficient π a) μ * Matrix.single ν ν (1:ℂ)) =
      if ν=π μ then a μ*star (a μ) else 0 := by
  rw [partner_pairing]
  by_cases h : ν=π μ
  · subst ν; simp
  · simp [h,Ne.symm h]

theorem conditional_partner_certainty (π : Equiv.Perm Label) (a : Label → ℂ)
    (μ ν : Label) (hμ : a μ≠0) :
    Matrix.trace (partner (coefficient π a) μ * Matrix.single ν ν (1:ℂ)) /
      (partner (coefficient π a) μ).trace = if ν=π μ then 1 else 0 := by
  rw [conditional_partner_weight,partner_pairing]
  have ht : (Matrix.single (π μ) (π μ) (a μ*star (a μ)) : Operator Label).trace =
      a μ*star (a μ) := by simp
  rw [ht]
  split_ifs
  · exact div_self (mul_ne_zero hμ (star_ne_zero.mpr hμ))
  · exact zero_div _

/-- Summing the four actual outcomes recovers the other factor's marginal.
Conditioning on one outcome is a different operation. -/
theorem partner_sum (A : Operator Label) :
    (∑ μ : Label, partner A μ)=(Aᴴ*A)ᵀ := by
  ext ν ξ
  simp only [Matrix.sum_apply,partner,Matrix.transpose_apply,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem unselected_partner (F : Matrix.unitaryGroup Label ℂ) (A : Operator Label) :
    (∑ μ : Label, partner ((F:Operator Label)*A) μ)=∑ μ : Label,partner A μ := by
  rw [partner_sum,partner_sum,Matrix.conjTranspose_mul]
  have hF : (F:Operator Label)ᴴ*(F:Operator Label)=1 :=
    (Unitary.mem_iff.mp F.property).1
  congr 1
  calc
    _ = Aᴴ*((F:Operator Label)ᴴ*(F:Operator Label))*A := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hF,mul_one]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem transported_compression (U : Matrix.unitaryGroup ι ℂ)
    (P X : Operator ι) :
    adjointAction (U:Operator ι) (P*X*P) =
      adjointAction (U:Operator ι) P * adjointAction (U:Operator ι) X *
        adjointAction (U:Operator ι) P := by
  have hU : (U:Operator ι)ᴴ*(U:Operator ι)=1 := (Unitary.mem_iff.mp U.property).1
  simp only [adjointAction,Matrix.mul_assoc,
    ← Matrix.mul_assoc (U:Operator ι)ᴴ (U:Operator ι),hU,one_mul]

theorem transported_support (U : Matrix.unitaryGroup ι ℂ) (P X : Operator ι)
    (hX : P*X*P=X) :
    adjointAction (U:Operator ι) P * adjointAction (U:Operator ι) X *
      adjointAction (U:Operator ι) P = adjointAction (U:Operator ι) X := by
  rw [← transported_compression,hX]






end
end PartVConditionalCarriers
