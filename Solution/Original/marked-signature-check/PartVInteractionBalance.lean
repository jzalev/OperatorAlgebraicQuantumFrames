module
public import PartVCompleteTypeResolution
@[expose] public section

/-! Algebraic balance of the actual unitary's sector components. The helper
lemmas expose completeness and unitarity as premises. The application module
discharges these with the derived complete type resolution and child step.
No diagonalization of the density operator or classical transition law is used. -/
namespace PartVInteractionBalance
open BoundaryV2 ChallengeIV
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def block (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) (a : α) : Operator ι := Q.proj b*U*P.proj a

def diagonalTerm (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) (a : α) : Operator ι :=
  (block P Q U b a)ᴴ*block P Q U b a

def coherence (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) : Operator ι :=
  ∑ a,∑ a',if a=a' then 0 else (block P Q U b a)ᴴ*block P Q U b a'

theorem block_row_sum (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (U : Operator ι) (b : β) :
    (∑ a,block P Q U b a)=Q.proj b*U := by
  unfold block
  rw [← Matrix.mul_sum,P.sum_eq,hP,Matrix.mul_one]

theorem density_block (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (U R : Operator ι) (b b' : β) :
    Q.proj b*adjointAction U R*Q.proj b'=
      ∑ a,∑ a',block P Q U b a*R*(block P Q U b' a')ᴴ := by
  have he : (∑ a,block P Q U b a)*R*(∑ a',block P Q U b' a')ᴴ=
      ∑ a,∑ a',block P Q U b a*R*(block P Q U b' a')ᴴ := by
    simp only [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum]
    exact Finset.sum_comm
  rw [← he,block_row_sum P Q hP,block_row_sum P Q hP]
  simp only [adjointAction,Matrix.conjTranspose_mul,Q.selfadjoint,Matrix.mul_assoc]

theorem block_cross (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) (a a' : α) :
    (block P Q U b a)ᴴ*block P Q U b a'=
      P.proj a*adjointAction Uᴴ (Q.proj b)*P.proj a' := by
  have h := Q.orthogonal b b
  simp only [ite_true] at h
  simp only [block,adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,P.selfadjoint,Q.selfadjoint]
  calc
    _ = P.proj a*Uᴴ*(Q.proj b*Q.proj b)*U*P.proj a' := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [h]; simp only [Matrix.mul_assoc]

theorem diagonal_positive (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) (a : α) :
    (diagonalTerm P Q U b a).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

theorem full_cross_sum (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (U : Operator ι) (b : β) :
    (∑ a,∑ a',(block P Q U b a)ᴴ*block P Q U b a')=
      adjointAction Uᴴ (Q.proj b) := by
  simp_rw [block_cross]
  simp_rw [← Matrix.mul_sum]
  rw [P.sum_eq,hP]
  simp only [Matrix.mul_one,← Matrix.sum_mul,P.sum_eq,hP,Matrix.one_mul]

theorem cross_decomposition (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) :
    (∑ a,∑ a',(block P Q U b a)ᴴ*block P Q U b a')=
      (∑ a,diagonalTerm P Q U b a)+coherence P Q U b := by
  classical
  unfold coherence diagonalTerm
  have hs : (∑ a,∑ a',if a=a' then
      (block P Q U b a)ᴴ*block P Q U b a' else 0)=
      ∑ a,(block P Q U b a)ᴴ*block P Q U b a := by simp
  rw [← hs,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a' _
  split_ifs <;> simp

theorem output_projection_decomposition
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (U : Operator ι) (b : β) :
    adjointAction Uᴴ (Q.proj b)=
      (∑ a,diagonalTerm P Q U b a)+coherence P Q U b := by
  rw [← full_cross_sum P Q hP U b,cross_decomposition]

theorem cross_sum_output (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ) (a a' : α) :
    (∑ b,(block P Q (U:Operator ι) b a)ᴴ*block P Q (U:Operator ι) b a')=
      if a=a' then P.proj a else 0 := by
  have hU : IsMatrixUnitary (U:Operator ι) := Unitary.mem_iff.mp U.property
  simp_rw [block_cross]
  simp only [adjointAction,Matrix.conjTranspose_conjTranspose]
  simp only [← Matrix.sum_mul,← Matrix.mul_sum]
  rw [Q.sum_eq,hQ,Matrix.mul_one]
  calc
    _ = P.proj a*((U:Operator ι)ᴴ*(U:Operator ι))*P.proj a' := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU.1,Matrix.mul_one,P.orthogonal]

theorem diagonal_sum_output (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ) (a : α) :
    (∑ b,diagonalTerm P Q (U:Operator ι) b a)=P.proj a := by
  simpa only [diagonalTerm,ite_true] using cross_sum_output P Q hQ U a a

theorem coherence_sum_zero (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ) :
    (∑ b,coherence P Q (U:Operator ι) b)=0 := by
  classical
  unfold coherence
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro a' _
  by_cases h : a=a'
  · simp [h]
  · simp only [h,ite_false]
    rw [cross_sum_output P Q hQ U a a',ite_eq_right h]

def weighted (P : ProjectionResolution α ι) (n : α → ℂ) : Operator ι :=
  ∑ a,n a • P.proj a

theorem weighted_balance (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (nMinus : α → ℂ) (nPlus : β → ℂ) :
    adjointAction (U:Operator ι)ᴴ (weighted Q nPlus)-weighted P nMinus=
      (∑ b,∑ a,(nPlus b-nMinus a) • diagonalTerm P Q (U:Operator ι) b a)+
        ∑ b,nPlus b • coherence P Q (U:Operator ι) b := by
  have hp : adjointAction (U:Operator ι)ᴴ (weighted Q nPlus)=
      (∑ b,∑ a,nPlus b • diagonalTerm P Q (U:Operator ι) b a)+
        ∑ b,nPlus b • coherence P Q (U:Operator ι) b := by
    unfold weighted adjointAction
    rw [Matrix.mul_sum,Matrix.sum_mul]
    simp only [Matrix.mul_smul,Matrix.smul_mul]
    change (∑ b,nPlus b • adjointAction (U:Operator ι)ᴴ (Q.proj b))= _
    simp_rw [output_projection_decomposition P Q hP,smul_add,Finset.smul_sum]
    exact Finset.sum_add_distrib
  have hm : weighted P nMinus=
      ∑ b,∑ a,nMinus a • diagonalTerm P Q (U:Operator ι) b a := by
    unfold weighted
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum,diagonal_sum_output P Q hQ]
  rw [hp,hm]
  simp only [sub_smul,Finset.sum_sub_distrib]
  abel

theorem density_weighted_balance
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (R : Operator ι) (nMinus : α → ℂ) (nPlus : β → ℂ) :
    (adjointAction (U:Operator ι) R*weighted Q nPlus).trace-
      (R*weighted P nMinus).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q (U:Operator ι) b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q (U:Operator ι) b).trace := by
  rw [PartVRegionalResponse.observable_change,weighted_balance P Q hP hQ]
  simp only [Matrix.mul_add,Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_add,
    Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]

theorem diagonal_pairing_nonnegative
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U R : Operator ι) (hR : R.PosSemidef) (b : β) (a : α) :
    0 ≤ (R*diagonalTerm P Q U b a).trace :=
  PartVRegionalCount.positive_pairing _ _ hR (diagonal_positive P Q U b a)

theorem coherence_selfadjoint (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (U : Operator ι) (b : β) :
    (coherence P Q U b)ᴴ=coherence P Q U b := by
  have hc : coherence P Q U b=
      adjointAction Uᴴ (Q.proj b)-(∑ a,diagonalTerm P Q U b a) := by
    have h := output_projection_decomposition P Q hP U b
    rw [h]
    abel
  rw [hc,Matrix.conjTranspose_sub,Matrix.conjTranspose_sum]
  simp only [adjointAction,diagonalTerm,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Q.selfadjoint,Matrix.mul_assoc]

theorem hermitian_pairing_star (R A : Operator ι) (hR : Rᴴ=R) (hA : Aᴴ=A) :
    star ((R*A).trace)=(R*A).trace := by
  rw [← Matrix.trace_conjTranspose,Matrix.conjTranspose_mul,hR,hA]
  exact Matrix.trace_mul_comm _ _

theorem coherence_pairing_im_zero
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (U R : Operator ι) (hR : Rᴴ=R) (b : β) :
    (R*coherence P Q U b).trace.im=0 := by
  have h := congrArg Complex.im
    (hermitian_pairing_star R _ hR (coherence_selfadjoint P Q hP U b))
  simp only [Complex.star_def,Complex.conj_im] at h
  linarith

theorem projection_weighted (P : ProjectionResolution α ι) (n : α → ℂ) (a : α) :
    P.proj a*weighted P n=n a • P.proj a := by
  unfold weighted
  rw [Matrix.mul_sum]
  simp only [Matrix.mul_smul,P.orthogonal]
  simp

theorem weighted_projection (P : ProjectionResolution α ι) (n : α → ℂ) (a : α) :
    weighted P n*P.proj a=n a • P.proj a := by
  unfold weighted
  rw [Matrix.sum_mul]
  simp only [Matrix.smul_mul,P.orthogonal]
  simp

theorem weighted_defect_block
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (nMinus : α → ℂ) (nPlus : β → ℂ) (b : β) (a : α) :
    Q.proj b*(weighted Q nPlus*U-U*weighted P nMinus)*P.proj a=
      (nPlus b-nMinus a) • block P Q U b a := by
  calc
    _ = (Q.proj b*weighted Q nPlus)*U*P.proj a-
        Q.proj b*U*(weighted P nMinus*P.proj a) := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [projection_weighted,weighted_projection,Matrix.smul_mul,Matrix.smul_mul,
        Matrix.mul_smul]
      exact (sub_smul _ _ _).symm

theorem reconstruct_operator (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (X : Operator ι) :
    (∑ b,∑ a,Q.proj b*X*P.proj a)=X := by
  simp_rw [← Matrix.mul_sum]
  rw [P.sum_eq,hP]
  simp only [Matrix.mul_one,← Matrix.sum_mul,Q.sum_eq,hQ,Matrix.one_mul]

theorem conserved_iff_block_selection
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (nMinus : α → ℂ) (nPlus : β → ℂ) :
    adjointAction (U:Operator ι)ᴴ (weighted Q nPlus)=weighted P nMinus ↔
      ∀ b a,(nPlus b-nMinus a) • block P Q (U:Operator ι) b a=0 := by
  have hU : IsMatrixUnitary (U:Operator ι) := Unitary.mem_iff.mp U.property
  have hi : adjointAction (U:Operator ι)ᴴ (weighted Q nPlus)=weighted P nMinus ↔
      weighted Q nPlus*(U:Operator ι)=(U:Operator ι)*weighted P nMinus := by
    constructor
    · intro h
      have he := congrArg (fun X => (U:Operator ι)*X) h
      simpa only [adjointAction,Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc,hU.2,Matrix.one_mul] using he
    · intro h
      have he := congrArg (fun X => (U:Operator ι)ᴴ*X) h
      simpa only [adjointAction,Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_assoc,hU.1,Matrix.one_mul] using he
  rw [hi]
  constructor
  · intro h b a
    rw [← weighted_defect_block,h,sub_self,Matrix.mul_zero,Matrix.zero_mul]
  · intro h
    have hz : weighted Q nPlus*(U:Operator ι)-(U:Operator ι)*weighted P nMinus=0 := by
      rw [← reconstruct_operator P Q hP hQ
        (weighted Q nPlus*(U:Operator ι)-(U:Operator ι)*weighted P nMinus)]
      simp_rw [weighted_defect_block,h]
      simp
    exact sub_eq_zero.mp hz

/-- Conditional helper: IV.6 supplies commutation with the type
projectors for its neutral action. This lemma does not assert that an
arbitrary physical step is such a neutral action. -/
theorem neutral_weighted_commutes (P : ProjectionResolution α ι) (H : Operator ι)
    (h : ∀ a,Commute H (P.proj a)) (n : α → ℂ) :
    Commute H (weighted P n) := by
  change H*weighted P n=weighted P n*H
  simp only [weighted,Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  simp_rw [(h _).eq]

theorem neutral_weighted_preserved (P : ProjectionResolution α ι)
    (U : Matrix.unitaryGroup ι ℂ)
    (h : ∀ a,Commute (U:Operator ι) (P.proj a)) (n : α → ℂ) :
    adjointAction (U:Operator ι)ᴴ (weighted P n)=weighted P n := by
  have hU : IsMatrixUnitary (U:Operator ι) := Unitary.mem_iff.mp U.property
  have hc := (neutral_weighted_commutes P (U:Operator ι) h n).eq
  simp only [adjointAction,Matrix.conjTranspose_conjTranspose]
  rw [Matrix.mul_assoc,← hc,← Matrix.mul_assoc,hU.1,Matrix.one_mul]









end
end PartVInteractionBalance
