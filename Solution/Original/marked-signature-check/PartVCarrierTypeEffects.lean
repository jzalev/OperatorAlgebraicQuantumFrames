module
public import PartVForcedIncomingRestriction
@[expose] public section

/-! The four effects of the existing receiving dilation, with any finite
retained occurrence space. Compression by a type projection is a POVM on
that type space; commutation with the Pauli lines is not a premise. -/
namespace PartVCarrierTypeEffects
open BoundaryV2 ChallengeIV PartVLocalRecord PartV3ClosedEntanglement
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def inputEffect (V : U4) (μ : Fin 4) : Operator (Fin 4 × κ) :=
  adjointAction (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ (prefixSupport μ)

theorem inputEffect_star (V : U4) (μ : Fin 4) :
    (inputEffect (κ:=κ) V μ)ᴴ=inputEffect V μ := by
  simp only [inputEffect,adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,prefix_star,Matrix.mul_assoc]

theorem inputEffect_idem (V : U4) (μ : Fin 4) :
    inputEffect (κ:=κ) V μ*inputEffect V μ=inputEffect V μ := by
  have hu := (PartVCarrierDilationMatch.window_unitary (κ:=κ) V).2
  unfold inputEffect adjointAction
  rw [Matrix.conjTranspose_conjTranspose]
  calc
    _ = (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ *
        (prefixSupport μ*((pauliDirection V ⊗ₖ (1:Operator κ))*
          (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ)*prefixSupport μ)*
        (pauliDirection V ⊗ₖ (1:Operator κ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hu,Matrix.mul_one,prefix_idem]

theorem prefix_sum : (∑ μ : Fin 4,prefixSupport (β:=κ) μ)=1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp [prefixSupport,Matrix.diagonal_apply,Matrix.sum_apply,Matrix.one_apply]

theorem inputEffect_sum (V : U4) : (∑ μ : Fin 4,inputEffect (κ:=κ) V μ)=1 := by
  simp only [inputEffect,adjointAction,← Matrix.sum_mul,← Matrix.mul_sum,
    prefix_sum,Matrix.mul_one,Matrix.conjTranspose_conjTranspose]
  exact (PartVCarrierDilationMatch.window_unitary V).1

theorem inputEffect_positive (V : U4) (μ : Fin 4) :
    (inputEffect (κ:=κ) V μ).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (inputEffect (κ:=κ) V μ)
  rwa [inputEffect_star,inputEffect_idem] at h

def compressed (V : U4) (P : Operator (Fin 4 × κ)) (μ : Fin 4) :=
  P*inputEffect V μ*P

theorem type_povm (V : U4) (P : Operator (Fin 4 × κ))
    (hs : Pᴴ=P) (hp : P*P=P) :
    (∑ μ : Fin 4,compressed V P μ)=P ∧
    ∀ μ : Fin 4,(compressed V P μ).PosSemidef ∧
      (P-compressed V P μ).PosSemidef := by
  constructor
  · simp only [compressed,← Matrix.sum_mul,← Matrix.mul_sum,inputEffect_sum,
      Matrix.mul_one,hp]
  · intro μ
    constructor
    · simpa only [compressed,hs] using
        (inputEffect_positive (κ:=κ) V μ).conjTranspose_mul_mul_same P
    · have hc := (ChallengeIV.complement_positive (inputEffect (κ:=κ) V μ)
        (inputEffect_idem V μ) (inputEffect_star V μ)).conjTranspose_mul_mul_same P
      have he : P-compressed V P μ=P*(1-inputEffect V μ)*P := by
        rw [compressed,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hp]
      rw [he]
      simpa only [hs] using hc

theorem branch_weight (V : U4) (R : Operator (Fin 4 × κ)) (μ : Fin 4) :
    (block (aligned V R) μ μ).trace=(R*inputEffect V μ).trace := by
  have h := suffix_expectation (aligned V R) μ (1:Operator κ)
  simp only [Matrix.mul_one] at h
  change (suffix (aligned V R) μ).trace=_
  rw [h]
  rw [← prefix_eq]
  let K : Operator (Fin 4 × κ) := pauliDirection V ⊗ₖ (1:Operator κ)
  change (K*R*Kᴴ*prefixSupport μ).trace=_
  calc
    _ = (R*(Kᴴ*prefixSupport μ*K)).trace := by
      simpa only [PartVRepresentedSource.restriction,
        Matrix.conjTranspose_conjTranspose] using
        PartVRepresentedSource.restriction_trace Kᴴ R (prefixSupport μ)
    _ = _ := by
      change (R*(Kᴴ*prefixSupport μ*K)).trace=
        (R*(Kᴴ*prefixSupport μ*(Kᴴ)ᴴ)).trace
      rw [Matrix.conjTranspose_conjTranspose]

theorem compressed_weights (V : U4) (P R : Operator (Fin 4 × κ))
    (hp : P*P=P) :
    (∑ μ : Fin 4,(R*compressed V P μ).trace)=(R*P).trace := by
  rw [← Matrix.trace_sum,← Matrix.mul_sum]
  have he : (∑ μ : Fin 4,compressed V P μ)=P := by
    simp only [compressed,← Matrix.sum_mul,← Matrix.mul_sum,inputEffect_sum,
      Matrix.mul_one,hp]
  rw [he]




end
end PartVCarrierTypeEffects
