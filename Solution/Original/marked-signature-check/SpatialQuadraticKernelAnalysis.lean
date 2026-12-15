module
public import ChallengeIV.IV3Quadratic
public import NeutralResponse
@[expose] public section

/-! Analysis of the CURRENT spatial quadratic, not a new mass postulate. -/
namespace SpatialQuadraticKernelAnalysis
open ChallengeIV BoundaryV2 MarkedSignatures
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem temporal_tracefree_zero (X : M)
    (hl : (1-pauliLine 0)*X=0) (hr : X*(1-pauliLine 0)=0) (ht : X.trace=0) : X=0 := by
  have hL : pauliLine 0 * X = X := by
    rw [Matrix.sub_mul,Matrix.one_mul] at hl
    exact (sub_eq_zero.mp hl).symm
  have hR : X * pauliLine 0 = X := by
    rw [Matrix.mul_sub,Matrix.mul_one] at hr
    exact (sub_eq_zero.mp hr).symm
  have h := line_compression 0 X
  rw [hL,hR,ht,zero_smul] at h
  exact h

theorem embedding_support : spatialPauliEmbedding * spatialPauliEmbeddingᴴ = 1-pauliLine 0 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hs2 : (Real.sqrt 2 : ℂ)^2=2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [spatialPauliEmbedding,spatialPauli,pauli,vec,pauliLine,rawOuter,
      Matrix.vecMulVec_apply,Matrix.conjTranspose_apply,Matrix.mul_apply,
      Fin.sum_univ_three,Matrix.one_apply] <;>
    field_simp <;> simp [hs2] <;> norm_num

theorem compressed_trace {κ : Type*} [Fintype κ] (S : κ → M) :
    (spatialPauliEmbeddingᴴ * quadraticDefectMatrix S * spatialPauliEmbedding).trace =
      ∑ s, (((S s * spatialPauliEmbedding)ᴴ * (S s * spatialPauliEmbedding)).trace +
        (((S s)ᴴ * spatialPauliEmbedding)ᴴ * ((S s)ᴴ * spatialPauliEmbedding)).trace) := by
  simp only [quadraticDefectMatrix,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_add,
    Matrix.add_mul,Matrix.trace_sum,Matrix.trace_add,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem compressed_zero_forces_samples {κ : Type*} [Fintype κ] (S : κ → M)
    (ht : ∀ s, (S s).trace=0)
    (hzero : spatialPauliEmbeddingᴴ * quadraticDefectMatrix S * spatialPauliEmbedding=0) :
    ∀ s, S s=0 := by
  have hsum : (∑ s, (((S s * spatialPauliEmbedding)ᴴ * (S s * spatialPauliEmbedding)).trace +
      (((S s)ᴴ * spatialPauliEmbedding)ᴴ * ((S s)ᴴ * spatialPauliEmbedding)).trace)) = 0 := by
    rw [← compressed_trace,hzero,Matrix.trace_zero]
  have hnonneg (s : κ) : 0 ≤
      (((S s * spatialPauliEmbedding)ᴴ * (S s * spatialPauliEmbedding)).trace +
        (((S s)ᴴ * spatialPauliEmbedding)ᴴ * ((S s)ᴴ * spatialPauliEmbedding)).trace) :=
    add_nonneg (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
      (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have he := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hnonneg s)).mp hsum
  intro s
  have hz := he s (Finset.mem_univ s)
  have hn1 := (Matrix.posSemidef_conjTranspose_mul_self (S s * spatialPauliEmbedding)).trace_nonneg
  have hn2 := (Matrix.posSemidef_conjTranspose_mul_self ((S s)ᴴ * spatialPauliEmbedding)).trace_nonneg
  have h1 : S s * spatialPauliEmbedding = 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg hn1 hn2).mp hz).1
  have h2 : (S s)ᴴ * spatialPauliEmbedding = 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg hn1 hn2).mp hz).2
  have hr : S s * (1-pauliLine 0)=0 := by
    rw [← embedding_support,← Matrix.mul_assoc,h1,Matrix.zero_mul]
  have hl : (1-pauliLine 0)*S s=0 := by
    have h := congrArg Matrix.conjTranspose h2
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at h
    rw [← embedding_support,Matrix.mul_assoc,h,Matrix.mul_zero]
  exact temporal_tracefree_zero (S s) hl hr (ht s)

theorem act_comp (A B : EndM) (X : M) : act (A*B) X = act A (act B X) := by
  ext i j
  simp only [act,vec_act,Matrix.mulVec_mulVec]

theorem selected_trace_zero (V : U4) (P : EndM)
    (hP : ∀ μ ν : Fin 4, Commute P (defect V μ ν)) (s : SampleIndex) :
    (selectedSamples V P s).trace=0 := by
  unfold selectedSamples
  rw [← act_comp,(hP s.1.val.1 s.1.val.2).eq,act_comp,defect_apply,
    Matrix.trace_sub,trace_adjointAction (plaquette_unitary V s.1.val.1 s.1.val.2).1,
    sub_self]

theorem actual_zero_iff (V : U4) (P : EndM)
    (hP : ∀ μ ν : Fin 4, Commute P (defect V μ ν)) :
    spatialQuadratic V P = 0 ↔ ∀ s : SampleIndex, selectedSamples V P s=0 := by
  constructor
  · exact compressed_zero_forces_samples _ (selected_trace_zero V P hP)
  · intro h
    simp [spatialQuadratic,quadraticDefectMatrix,h]



end
end SpatialQuadraticKernelAnalysis
