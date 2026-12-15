module
public import PartVCarrierTypeEffects
public import PartV3TypeEffects
public import PartVHistoryConsistency
@[expose] public section

/-! Approved V.3(vii): the actual four boundary components form a POVM.
All normalization below is of a positive contribution already obtained
from the dilation. No distribution or collapse map is supplied. -/
namespace PartVMeasurementPOVM
open BoundaryV2 ChallengeIV RotatedRecordBaskets
open PartVPropagation PartVReceivingFrame PartV3ClosedEntanglement
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def FinitePOVM (E : Fin 4 → Operator κ) : Prop :=
  (∀ μ, (E μ).PosSemidef) ∧ (∑ μ : Fin 4, E μ)=1

theorem actual_kraus_effect (V : U4) (μ : Fin 4) :
    (branchStep V μ)ᴴ*branchStep V μ=ball V μ := by
  rw [branchStep_gram,input_effect]

theorem actual_boundary_povm (V : U4) : FinitePOVM (ball V) := by
  refine ⟨?_,ball_sum V⟩
  intro μ
  rw [← actual_kraus_effect]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem actual_boundary_projective (V : U4) (μ ν : Fin 4) :
    ball V μ*ball V ν=if μ=ν then ball V μ else 0 := ball_product V μ ν

theorem actual_boundary_complete (V : U4) :
    (∑ μ : Fin 4,(branchStep V μ)ᴴ*branchStep V μ)=1 := one_step_complete V

def kraus (V : U4) (μ : Fin 4) : Operator (Fin 4 × κ) :=
  pauliBranch V μ ⊗ₖ (1:Operator κ)

theorem retained_kraus_effect (V : U4) (μ : Fin 4) :
    (kraus (κ:=κ) V μ)ᴴ*kraus V μ=PartVCarrierTypeEffects.inputEffect V μ := by
  have hs : (Matrix.single (0:Fin 4) μ (1:ℂ))ᴴ *
      Matrix.single (0:Fin 4) μ (1:ℂ)=Matrix.single μ μ (1:ℂ) := by
    rw [Matrix.conjTranspose_single]
    simp only [star_one,Matrix.single_mul_single_same,one_mul]
  simp only [kraus,pauliBranch_eq,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,
    Matrix.conjTranspose_mul]
  have he : (pauliDirection V)ᴴ *
      (Matrix.single (0:Fin 4) μ (1:ℂ))ᴴ *
      (Matrix.single (0:Fin 4) μ (1:ℂ) * pauliDirection V)=
      (pauliDirection V)ᴴ * Matrix.single μ μ (1:ℂ) * pauliDirection V := by
    calc
      _ = (pauliDirection V)ᴴ *
          ((Matrix.single (0:Fin 4) μ (1:ℂ))ᴴ * Matrix.single 0 μ (1:ℂ)) *
          pauliDirection V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs]
  rw [he]
  simp only [PartVCarrierTypeEffects.inputEffect,adjointAction,
    Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,PartVLocalRecord.prefix_eq,← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

theorem retained_kraus_complete (V : U4) :
    (∑ μ : Fin 4,(kraus (κ:=κ) V μ)ᴴ*kraus V μ)=1 := by
  simp_rw [retained_kraus_effect]
  exact PartVCarrierTypeEffects.inputEffect_sum V

theorem retained_effect_compression (V : U4) (P : Operator (Fin 4 × κ)) (μ : Fin 4)
    (hs : Pᴴ=P) :
    (kraus V μ*P)ᴴ*(kraus V μ*P)=PartVCarrierTypeEffects.compressed V P μ := by
  simp only [Matrix.conjTranspose_mul,hs,Matrix.mul_assoc,
    ← Matrix.mul_assoc (kraus V μ)ᴴ,retained_kraus_effect,
    PartVCarrierTypeEffects.compressed]

def normalize (R : Operator κ) : Operator κ := R.trace⁻¹ • R

theorem normalize_positive (R : Operator κ) (hR : R.PosSemidef) :
    (normalize R).PosSemidef := hR.smul (inv_nonneg.mpr hR.trace_nonneg)

theorem normalize_trace (R : Operator κ) (hR : R≠0) (hp : R.PosSemidef) :
    (normalize R).trace=1 := by
  have ht : R.trace≠0 := fun h => hR (hp.trace_eq_zero_iff.mp h)
  simp only [normalize,Matrix.trace_smul,smul_eq_mul,inv_mul_cancel₀ ht]

theorem weighted_normalize (R : Operator κ) (hR : R.PosSemidef) :
    R=R.trace • normalize R := by
  by_cases h : R.trace=0
  · have hz := hR.trace_eq_zero_iff.mp h
    simp [hz,normalize]
  · simp only [normalize,smul_smul,mul_inv_cancel₀ h,one_smul]

def contribution (V : U4) (R : Operator (Fin 4 × κ)) (μ : Fin 4) :=
  kraus V μ*R*(kraus V μ)ᴴ

theorem contribution_positive (V : U4) (R : Operator (Fin 4 × κ))
    (hR : R.PosSemidef) (μ : Fin 4) : (contribution V R μ).PosSemidef := by
  simpa only [contribution,Matrix.conjTranspose_conjTranspose] using
    hR.conjTranspose_mul_mul_same (kraus V μ)ᴴ

theorem probability_effect (V : U4) (R : Operator (Fin 4 × κ)) (μ : Fin 4) :
    (contribution V R μ).trace=(R*PartVCarrierTypeEffects.inputEffect V μ).trace := by
  rw [contribution,Matrix.trace_mul_comm,← Matrix.mul_assoc,
    retained_kraus_effect,Matrix.trace_mul_comm]

theorem probabilities_sum (V : U4) (R : Operator (Fin 4 × κ)) :
    (∑ μ : Fin 4,(contribution V R μ).trace)=R.trace := by
  simp_rw [probability_effect]
  rw [← Matrix.trace_sum,← Matrix.mul_sum,
    PartVCarrierTypeEffects.inputEffect_sum,Matrix.mul_one]

theorem probability_real_nonnegative (V : U4) (R : Operator (Fin 4 × κ))
    (hR : R.PosSemidef) (μ : Fin 4) :
    0≤(contribution V R μ).trace ∧ (contribution V R μ).trace.im=0 := by
  have h := (contribution_positive V R hR μ).trace_nonneg
  exact ⟨h,(Complex.nonneg_iff.mp h).2.symm⟩

theorem compression_trace (P R F : Operator κ) :
    (P*R*P*F).trace=(R*(P*F*P)).trace := by
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm P (R*P*F)

theorem conditional_probability_ratio (V : U4) (P R : Operator (Fin 4 × κ))
    (μ : Fin 4) :
    (contribution V (normalize (P*R*P)) μ).trace=
      (P*R*P).trace⁻¹*(R*PartVCarrierTypeEffects.compressed V P μ).trace := by
  rw [probability_effect,normalize,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    compression_trace]
  rfl

theorem normalized_probabilities_sum (V : U4) (R : Operator (Fin 4 × κ))
    (hR : R.PosSemidef) (hn : R≠0) :
    (∑ μ : Fin 4,(contribution V (normalize R) μ).trace)=1 := by
  rw [probabilities_sum,normalize_trace R hn hR]

theorem receiving_kraus (V : U4) (μ : Fin 4) :
    PartVLocalRecord.prefixSupport (β:=κ) 0*kraus V μ=kraus V μ := by
  rw [PartVLocalRecord.prefix_eq,kraus,pauliBranch_eq,← Matrix.mul_kronecker_mul]
  simp only [← Matrix.mul_assoc,Matrix.single_mul_single_same,one_mul]

theorem receiving_contribution (V : U4) (R : Operator (Fin 4 × κ)) (μ : Fin 4) :
    PartVLocalRecord.prefixSupport 0*contribution V R μ*
      PartVLocalRecord.prefixSupport 0=contribution V R μ := by
  have hr : (kraus V μ)ᴴ*PartVLocalRecord.prefixSupport (β:=κ) (0:Fin 4)=
      (kraus V μ)ᴴ := by
    have he := congrArg Matrix.conjTranspose (receiving_kraus (κ:=κ) V μ)
    simpa only [Matrix.conjTranspose_mul,PartVLocalRecord.prefix_star] using he
  simp only [contribution,← Matrix.mul_assoc,receiving_kraus]
  rw [Matrix.mul_assoc,hr]

theorem receiving_normalized (V : U4) (R : Operator (Fin 4 × κ)) (μ : Fin 4) :
    PartVLocalRecord.prefixSupport 0*normalize (contribution V R μ)*
      PartVLocalRecord.prefixSupport 0=normalize (contribution V R μ) := by
  simp only [normalize,Matrix.mul_smul,Matrix.smul_mul,receiving_contribution]

theorem zero_weight_zero_contribution (V : U4) (R : Operator (Fin 4 × κ))
    (hR : R.PosSemidef) (μ : Fin 4) :
    (contribution V R μ).trace=0 ↔ contribution V R μ=0 :=
  (contribution_positive V R hR μ).trace_eq_zero_iff

theorem normalized_branch (V : U4) (R : Operator (Fin 4 × κ))
    (hR : R.PosSemidef) (μ : Fin 4) (hn : contribution V R μ≠0) :
    (normalize (contribution V R μ)).PosSemidef ∧
      (normalize (contribution V R μ)).trace=1 ∧
      contribution V R μ=(contribution V R μ).trace • normalize (contribution V R μ) := by
  have hp := contribution_positive V R hR μ
  exact ⟨normalize_positive _ hp,normalize_trace _ hn hp,weighted_normalize _ hp⟩

theorem full_output_trace_rank (V : U4) (R : Operator (Fin 4 × κ)) :
    (complete V R).trace=R.trace ∧ (complete V R).rank=R.rank :=
  ⟨complete_trace V R,complete_rank V R⟩

theorem word_weight_is_record_diagonal (W : WindowUnitaryFamily) (n : ℕ)
    (η : Word n) :
    (path W n η*pauliLine 0*(path W n η)ᴴ).trace=
      PartVReceivingFrame.historyDensity W n (pauliLine 0) η η := rfl

theorem all_suffix_weights (W : WindowUnitaryFamily) (k n : ℕ)
    (j : Word k) (R : M) :
    (∑ η : Word n,
      (path W (k+n) (PartVHistoryConsistency.append k n j η)*R*
        (path W (k+n) (PartVHistoryConsistency.append k n j η))ᴴ).trace)=
      (historyBlock W k R j j).trace := by
  simp_rw [show ∀ η : Word n,
      path W (k+n) (PartVHistoryConsistency.append k n j η)*R*
        (path W (k+n) (PartVHistoryConsistency.append k n j η))ᴴ=
      historyBlock (PartVHistoryConsistency.rooted W k j) n
        (historyBlock W k R j j) η η from
      fun η => PartVHistoryConsistency.conditional_suffix_block W k n j η η R]
  change (PartVReceivingFrame.historyDensity (PartVHistoryConsistency.rooted W k j) n
    (historyBlock W k R j j)).trace=_
  cases n with
  | zero => simp [PartVReceivingFrame.historyDensity,historyBlock,path,word_card,
      Matrix.trace,Matrix.diag]
  | succ n => exact history_trace _ _ _

end
end PartVMeasurementPOVM
