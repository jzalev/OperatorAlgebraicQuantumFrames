module
public import ChallengeIV.IV3Quadratic
@[expose] public section

/-! IV.3(ii): the actual linking quadratic is independent of the entire
Hilbert--Schmidt orthonormal input basis, and its trace is the full
superoperator trace norm sum. No selected parent or numerical table is used. -/
namespace PartIVQuadraticBasisCoverage
open BoundaryV2 ChallengeIV
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 180000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem matrixUnit_action_entry (S : EndM) (q : Index × Index) (i j : Index) :
    act S (E q.1 q.2) i j=S (i,j) q := by
  have he : vec (E q.1 q.2)=Pi.single q (1:ℂ) := by
    funext p
    rcases q with ⟨a,b⟩
    rcases p with ⟨c,d⟩
    simp only [vec,E,Matrix.single_apply,Pi.single_apply,Prod.mk.injEq]
    by_cases hac : a=c
    · subst c
      by_cases hbd : b=d
      · subst d; rfl
      · simp [hbd,Ne.symm hbd]
    · simp [hac,Ne.symm hac]
  simp [act,he,Matrix.mulVec_single]

theorem matrixUnit_leftGram_eq (S : EndM) (i j : Index) :
    (∑ q : Index × Index,act S (E q.1 q.2)*(act S (E q.1 q.2))ᴴ) i j=
      ∑ b : Index,(S*Sᴴ) (i,b) (j,b) := by
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,matrixUnit_action_entry]
  exact Finset.sum_comm

theorem matrixUnit_rightGram_eq (S : EndM) (i j : Index) :
    (∑ q : Index × Index,(act S (E q.1 q.2))ᴴ*act S (E q.1 q.2)) i j=
      ∑ b : Index,(S*Sᴴ) (b,j) (b,i) := by
  simp only [Matrix.sum_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,matrixUnit_action_entry]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro q _
  exact mul_comm _ _

def samplesInBasis (V : U4) (P U : EndM) (s : SampleIndex) : M :=
  act (P*defect V s.1.val.1 s.1.val.2*U) (E s.2.1 s.2.2)

def linkingInBasis (V : U4) (P U : EndM) : Operator (Index ⊕ Index) :=
  ∑ s, selfAdjointSample (samplesInBasis V P U s)*selfAdjointSample (samplesInBasis V P U s)

theorem samples_original (V : U4) (P : EndM) (s : SampleIndex) :
    samplesInBasis V P 1 s=selectedSamples V P s := by
  simp only [samplesInBasis,Matrix.mul_one,selectedSamples]
  ext i j
  simp only [act,vec_act,Matrix.mulVec_mulVec]

theorem leftGram_input_unitary (S U : EndM) (hU : IsMatrixUnitary U) :
    (∑ q : Index × Index,act (S*U) (E q.1 q.2)*(act (S*U) (E q.1 q.2))ᴴ)=
      ∑ q : Index × Index,act S (E q.1 q.2)*(act S (E q.1 q.2))ᴴ := by
  have hc : (S*U)*(S*U)ᴴ=S*Sᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ Sᴴ,hU.2,Matrix.one_mul]
  ext i j
  rw [matrixUnit_leftGram_eq,matrixUnit_leftGram_eq,hc]

theorem rightGram_input_unitary (S U : EndM) (hU : IsMatrixUnitary U) :
    (∑ q : Index × Index,(act (S*U) (E q.1 q.2))ᴴ*act (S*U) (E q.1 q.2))=
      ∑ q : Index × Index,(act S (E q.1 q.2))ᴴ*act S (E q.1 q.2) := by
  have hc : (S*U)*(S*U)ᴴ=S*Sᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ Sᴴ,hU.2,Matrix.one_mul]
  ext i j
  rw [matrixUnit_rightGram_eq,matrixUnit_rightGram_eq,hc]

theorem linkingInBasis_blocks (V : U4) (P U : EndM) :
    linkingInBasis V P U=Matrix.fromBlocks
      (∑ s, samplesInBasis V P U s*(samplesInBasis V P U s)ᴴ) 0 0
      (∑ s, (samplesInBasis V P U s)ᴴ*samplesInBasis V P U s) := by
  simp only [linkingInBasis,sample_square]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp

theorem linkingInBasis_invariant (V : U4) (P U : EndM) (hU : IsMatrixUnitary U) :
    linkingInBasis V P U=linkingQuadratic V P := by
  have h1 : linkingInBasis V P 1=linkingQuadratic V P := by
    simp only [linkingInBasis,linkingQuadratic,samples_original]
  trans linkingInBasis V P 1
  swap
  · exact h1
  rw [linkingInBasis_blocks,linkingInBasis_blocks]
  apply congrArg₂ (fun (A B : M) => Matrix.fromBlocks A 0 0 B)
  · conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro f _
    simpa only [samplesInBasis,Matrix.mul_one] using
      leftGram_input_unitary (P*defect V f.val.1 f.val.2) U hU
  · conv_lhs => rw [Fintype.sum_prod_type]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro f _
    simpa only [samplesInBasis,Matrix.mul_one] using
      rightGram_input_unitary (P*defect V f.val.1 f.val.2) U hU

/-- Every orthonormal basis has a unitary coefficient matrix in the
matrix-unit coordinates. This covers arbitrary HS bases, not just changes
implemented by conjugating the underlying four-dimensional window. -/
def basisCoefficient (B : (Index × Index) → M) : EndM :=
  fun p q => B q p.1 p.2

theorem basisCoefficient_unitary (B : (Index × Index) → M)
    (hB : ∀ q r,((B q)ᴴ*B r).trace=if q=r then 1 else 0) :
    IsMatrixUnitary (basisCoefficient B) := by
  let U : EndM := fun p q => B q p.1 p.2
  have hg : Uᴴ*U=1 := by
    ext q r
    change (∑ p : Index × Index,star (B q p.1 p.2)*B r p.1 p.2)=_
    have h := hB q r
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply] at h
    rw [Fintype.sum_prod_type,Finset.sum_comm]
    simpa only [Matrix.one_apply] using h
  exact ⟨hg,mul_eq_one_comm.mp hg⟩

theorem coefficientBasis_action (B : (Index × Index) → M) (S : EndM) (q : Index × Index) :
    act (S*basisCoefficient B) (E q.1 q.2)=act S (B q) := by
  have he : act (basisCoefficient B) (E q.1 q.2)=B q := by
    ext i j
    exact matrixUnit_action_entry _ _ _ _
  have hm (T : EndM) (X : M) : act (S*T) X=act S (act T X) := by
    ext i j
    simp only [act,vec_act,Matrix.mulVec_mulVec]
  rw [hm,he]

theorem arbitrary_HS_basis_invariant (V : U4) (P : EndM) (B : (Index × Index) → M)
    (hB : ∀ q r,((B q)ᴴ*B r).trace=if q=r then 1 else 0) :
    (∑ s : SampleIndex,
      selfAdjointSample (act (P*defect V s.1.val.1 s.1.val.2) (B s.2))*
        selfAdjointSample (act (P*defect V s.1.val.1 s.1.val.2) (B s.2)))=
      linkingQuadratic V P := by
  have h := linkingInBasis_invariant V P (basisCoefficient B) (basisCoefficient_unitary B hB)
  simpa only [linkingInBasis,samplesInBasis,coefficientBasis_action] using h

theorem rightGram_trace (S : EndM) :
    (∑ q : Index × Index,(act S (E q.1 q.2))ᴴ*act S (E q.1 q.2)).trace=
      (Sᴴ*S).trace := by
  conv_rhs => rw [Matrix.trace_mul_comm Sᴴ S]
  simp only [Matrix.trace,Matrix.diag,matrixUnit_rightGram_eq]
  conv_rhs => rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem sample_square_trace (X : M) :
    (selfAdjointSample X*selfAdjointSample X).trace=2*(Xᴴ*X).trace := by
  rw [sample_square]
  change (∑ p : Index ⊕ Index,_)=_
  rw [Fintype.sum_sum_type]
  change (X*Xᴴ).trace+(Xᴴ*X).trace=_
  rw [Matrix.trace_mul_comm X Xᴴ]
  ring

theorem linking_trace (V : U4) (P : EndM) :
    (linkingQuadratic V P).trace=
      2*∑ f : Face,((P*defect V f.val.1 f.val.2)ᴴ*(P*defect V f.val.1 f.val.2)).trace := by
  have hs : ∀ s : SampleIndex,
      selectedSamples V P s=act (P*defect V s.1.val.1 s.1.val.2) (E s.2.1 s.2.2) := by
    intro s
    exact (samples_original V P s).symm.trans (by simp only [samplesInBasis,Matrix.mul_one])
  simp only [linkingQuadratic,Matrix.trace_sum,sample_square_trace]
  rw [← Finset.mul_sum]
  apply congrArg (fun z : ℂ => 2*z)
  conv_lhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro f _
  simp_rw [hs]
  rw [← Matrix.trace_sum]
  exact rightGram_trace _

theorem half_linking_trace (V : U4) (P : EndM) :
    (linkingQuadratic V P).trace/2=
      ∑ f : Face,((P*defect V f.val.1 f.val.2)ᴴ*(P*defect V f.val.1 f.val.2)).trace := by
  rw [linking_trace]
  ring

end
end PartIVQuadraticBasisCoverage
