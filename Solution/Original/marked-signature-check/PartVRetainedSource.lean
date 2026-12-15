module
public import PartVSourcePauliFrame
@[expose] public section

/-! Restrict the concrete inclusion to the sectors on which an actual
projected defect is nonzero, as required by IV.4(i). The statement is
uniform over the source algebra A: no particular algebra or particle
decomposition is selected to obtain the conclusion. -/
namespace PartVRetainedSource
open BoundaryV2 ChallengeIV PartVSourceInclusion PartVOccurrenceProducts
open PartVSourcePauliFrame
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

def sectors (A : StarSubalgebra ℂ EndM) : Finset EndM :=
  (centralSectorResolution A).choose

theorem sectors_spec (A : StarSubalgebra ℂ EndM) :
    (∀ P, P∈sectors A ↔ IsMinimalCentralSectorProjection A P) ∧
    (∑ P∈sectors A,P)=1 ∧
    (∀ P∈sectors A, ∀ Q∈sectors A,P≠Q → P*Q=0) :=
  (centralSectorResolution A).choose_spec

def active (V : U4) (P : EndM) : Prop :=
  ∃ X ∈ completeDefectBimodule (allDefects V), act P X≠0

def retained (A : StarSubalgebra ℂ EndM) (V : U4) : Finset EndM := by
  classical
  exact (sectors A).filter (active V)

def support (A : StarSubalgebra ℂ EndM) (V : U4) : EndM := ∑ P∈retained A V,P

theorem support_star (A : StarSubalgebra ℂ EndM) (V : U4) :
    (support A V)ᴴ=support A V := by
  classical
  unfold support
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro P hp
  exact (((sectors_spec A).1 P).mp (Finset.mem_filter.mp hp).1).1.selfadjoint

theorem sector_mul_support (A : StarSubalgebra ℂ EndM) (V : U4)
    (P : EndM) (hp : P∈retained A V) : P*support A V=P := by
  classical
  rw [support,Matrix.mul_sum,Finset.sum_eq_single P]
  · exact (((sectors_spec A).1 P).mp (Finset.mem_filter.mp hp).1).1.idempotent
  · intro Q hq hQP
    exact (sectors_spec A).2.2 P (Finset.mem_filter.mp hp).1
      Q (Finset.mem_filter.mp hq).1 (Ne.symm hQP)
  · intro hn
    exact False.elim (hn hp)

theorem support_idem (A : StarSubalgebra ℂ EndM) (V : U4) :
    support A V*support A V=support A V := by
  classical
  conv_lhs => arg 1; unfold support
  rw [Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro P hp
  exact sector_mul_support A V P hp

theorem support_bimodule (A : StarSubalgebra ℂ EndM) (V : U4) (X : M)
    (hX : X ∈ completeDefectBimodule (allDefects V)) :
    support A V*ᵥvec X=vec X := by
  classical
  have hm (s : Finset EndM) : (∑ P∈s,P)*ᵥvec X=∑ P∈s,P*ᵥvec X := by
    funext a
    simp only [Matrix.mulVec,dotProduct,Matrix.sum_apply,Finset.sum_mul,Finset.sum_apply]
    exact Finset.sum_comm
  calc
    _ = ∑ P∈sectors A,P*ᵥvec X := by
      rw [support,hm,retained,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro P _
      by_cases h : active V P
      · rw [ite_eq_left h]
      · rw [ite_eq_right h]
        symm
        have hz : act P X=0 := by
          by_contra hn
          exact h ⟨X,hX,hn⟩
        have hv := congrArg vec hz
        funext a
        have ha := congrFun hv a
        change (P*ᵥvec X) a=0 at ha
        exact ha
    _ = (∑ P∈sectors A,P)*ᵥvec X := (hm _).symm
    _ = _ := by rw [(sectors_spec A).2.1,Matrix.one_mulVec]

theorem support_defect (A : StarSubalgebra ℂ EndM) (V : U4) (p : Face) :
    support A V*defect V p.val.1 p.val.2=defect V p.val.1 p.val.2 := by
  apply DilationDefectConnection.action_ext
  intro X
  apply (show Function.Injective (vec (ι:=Index)) from fun _ _ h =>
    Matrix.ext fun i j => congrFun h (i,j))
  simp only [vec_act,← Matrix.mulVec_mulVec]
  exact support_bimodule A V (act (defect V p.val.1 p.val.2) X)
    (DilationDefectImage.actual_face_membership V p X)

def inclusion (A : StarSubalgebra ℂ EndM) (V : U4) : Matrix FullRecord Source ℂ :=
  pauliInclusion V*support A V

theorem inclusion_gram (A : StarSubalgebra ℂ EndM) (V : U4) :
    (inclusion A V)ᴴ*inclusion A V=support A V := by
  rw [inclusion,Matrix.conjTranspose_mul]
  calc
    _ = (support A V)ᴴ*((pauliInclusion V)ᴴ*pauliInclusion V)*support A V := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [pauliInclusion_gram,support_star,Matrix.mul_one,support_idem]

theorem inclusion_actual_sample (A : StarSubalgebra ℂ EndM) (V : U4)
    (p : Face) (X : M) :
    inclusion A V*ᵥ vec (act (defect V p.val.1 p.val.2) X)=
      pauliInclusion V*ᵥ vec (act (defect V p.val.1 p.val.2) X) := by
  have hp : support A V*ᵥ vec (act (defect V p.val.1 p.val.2) X)=
      vec (act (defect V p.val.1 p.val.2) X) := by
    simp only [vec_act]
    rw [Matrix.mulVec_mulVec,support_defect]
  rw [inclusion,← Matrix.mulVec_mulVec,hp]

theorem inclusion_bimodule_element (A : StarSubalgebra ℂ EndM) (V : U4)
    (X : M) (hX : X ∈ completeDefectBimodule (allDefects V)) :
    inclusion A V*ᵥvec X=pauliInclusion V*ᵥvec X := by
  rw [inclusion,← Matrix.mulVec_mulVec,support_bimodule A V X hX]

def copiedSupport (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    Operator (Copies Source m) := copyMap (support A V) m

theorem copiedSupport_star (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    (copiedSupport A V m)ᴴ=copiedSupport A V m := by
  induction m with
  | zero => change (1:Operator Unit)ᴴ=1; simp
  | succ m ih =>
    change (support A V ⊗ₖ copiedSupport A V m)ᴴ= _
    rw [Matrix.conjTranspose_kronecker,support_star,ih]
    rfl

theorem copiedSupport_idem (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    copiedSupport A V m*copiedSupport A V m=copiedSupport A V m := by
  induction m with
  | zero => change (1:Operator Unit)*1=1; simp
  | succ m ih =>
    change (support A V ⊗ₖ copiedSupport A V m)*(support A V ⊗ₖ copiedSupport A V m)= _
    rw [← Matrix.mul_kronecker_mul,support_idem,ih]
    rfl

def occurrenceInclusion (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    Matrix (Copies FullRecord m) (Copies Source m) ℂ :=
  pauliOccurrenceInclusion V m*copiedSupport A V m

theorem occurrenceInclusion_gram (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    (occurrenceInclusion A V m)ᴴ*occurrenceInclusion A V m=copiedSupport A V m := by
  rw [occurrenceInclusion,Matrix.conjTranspose_mul]
  calc
    _ = (copiedSupport A V m)ᴴ*
        ((pauliOccurrenceInclusion V m)ᴴ*pauliOccurrenceInclusion V m)*
        copiedSupport A V m := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [pauliOccurrenceInclusion_gram,copiedSupport_star,Matrix.mul_one,copiedSupport_idem]

def occurrenceSupport (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    Operator (Copies FullRecord m) :=
  pauliOccurrenceInclusion V m*copiedSupport A V m*(pauliOccurrenceInclusion V m)ᴴ

theorem occurrenceSupport_star (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    (occurrenceSupport A V m)ᴴ=occurrenceSupport A V m := by
  simp only [occurrenceSupport,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,copiedSupport_star,Matrix.mul_assoc]

theorem occurrenceSupport_idem (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    occurrenceSupport A V m*occurrenceSupport A V m=occurrenceSupport A V m := by
  calc
    _ = pauliOccurrenceInclusion V m*copiedSupport A V m*
        ((pauliOccurrenceInclusion V m)ᴴ*pauliOccurrenceInclusion V m)*
        copiedSupport A V m*(pauliOccurrenceInclusion V m)ᴴ := by
      simp only [occurrenceSupport,Matrix.mul_assoc]
    _ = _ := by
      rw [pauliOccurrenceInclusion_gram,Matrix.mul_one,
        Matrix.mul_assoc _ (copiedSupport A V m) (copiedSupport A V m),copiedSupport_idem]
      rfl









end
end PartVRetainedSource
