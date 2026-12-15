module
public import PartVOccurrenceRestriction
@[expose] public section

/-! Operator algebra on the retained source range, with its represented
unit. Ambient padded coordinates are not mistaken for that range. -/
namespace PartVSupportedOccurrenceAlgebra
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVSourcePauliFrame
open PartVPositiveTensor PartVRetainedSource
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {ι κ η : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η]

def represented (F : Matrix κ ι ℂ) (X : Operator ι) : Operator κ := F*X*Fᴴ

theorem represented_star (F : Matrix κ ι ℂ) (X : Operator ι) :
    represented F Xᴴ=(represented F X)ᴴ := by
  simp only [represented,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem supported_product (F : Matrix κ ι ℂ) (P X Y : Operator ι)
    (hg : Fᴴ*F=P) (hp : P*P=P) :
    represented F ((P*X*P)*(P*Y*P))=
      represented F (P*X*P)*represented F (P*Y*P) := by
  unfold represented
  calc
    _ = F*P*X*(P*P)*Y*P*Fᴴ := by simp only [Matrix.mul_assoc]
    _ = F*P*X*(P*(Fᴴ*F)*P)*Y*P*Fᴴ := by simp only [hg,hp]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem supported_recovery (F : Matrix κ ι ℂ) (P X : Operator ι)
    (hg : Fᴴ*F=P) (hp : P*P=P) :
    Fᴴ*represented F (P*X*P)*F=P*X*P := by
  calc
    _ = (Fᴴ*F)*P*X*(P*(Fᴴ*F)) := by simp only [represented,Matrix.mul_assoc]
    _ = _ := by rw [hg,hp]

theorem inclusion_supported (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    occurrenceInclusion A V m*copiedSupport A V m=occurrenceInclusion A V m := by
  rw [PartVRetainedSource.occurrenceInclusion,Matrix.mul_assoc,copiedSupport_idem]

theorem actual_supported_algebra (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ)
    (X Y : Operator (Copies Source m)) :
    let P := copiedSupport A V m
    let F := occurrenceInclusion A V m
    represented F ((P*X*P)*(P*Y*P))=represented F (P*X*P)*represented F (P*Y*P) ∧
    Fᴴ*represented F (P*X*P)*F=P*X*P ∧ represented F P=F*Fᴴ := by
  dsimp only
  refine ⟨supported_product _ _ X Y (PartVRetainedSource.occurrenceInclusion_gram A V m)
      (copiedSupport_idem A V m),
    supported_recovery _ _ X (PartVRetainedSource.occurrenceInclusion_gram A V m)
      (copiedSupport_idem A V m),?_⟩
  rw [represented,inclusion_supported]

theorem represented_commute (F : Matrix η ι ℂ) (P X Y : Operator ι)
    (hg : Fᴴ*F=P) (hx : X*P=X) (hc : X*Y=Y*X) (hy' : Y*P=Y) :
    Commute (represented F X) (represented F Y) := by
  change represented F X*represented F Y=represented F Y*represented F X
  have he (A B : Operator ι) :
      represented F A*represented F B=F*A*P*B*Fᴴ := by
    simp only [represented,Matrix.mul_assoc,← hg]
  rw [he,he]
  calc
    _ = F*(X*P)*Y*Fᴴ := by simp only [Matrix.mul_assoc]
    _ = F*(Y*P)*X*Fᴴ := by
      rw [hx,hy',Matrix.mul_assoc F X Y,hc]
      simp only [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem retained_type_resolution (A : StarSubalgebra ℂ EndM) (V : U4) :
    (∑ P∈retained A V,represented (pauliInclusion V) P)=
      inclusion A V*(inclusion A V)ᴴ ∧
    (∀ P∈retained A V, ∀ Q∈retained A V,
      represented (pauliInclusion V) P*represented (pauliInclusion V) Q=
        if P=Q then represented (pauliInclusion V) P else 0) := by
  classical
  constructor
  · calc
      _ = pauliInclusion V*support A V*(pauliInclusion V)ᴴ := by
        simp only [support,represented,Matrix.mul_sum,Matrix.sum_mul]
      _ = pauliInclusion V*(support A V*support A V)*(pauliInclusion V)ᴴ := by
        rw [support_idem]
      _ = _ := by
        simp only [inclusion,Matrix.conjTranspose_mul,support_star,Matrix.mul_assoc]
  · intro P hp Q hq
    have hP := ((sectors_spec A).1 P).mp (Finset.mem_filter.mp hp).1
    have he : represented (pauliInclusion V) P*represented (pauliInclusion V) Q=
        pauliInclusion V*(P*Q)*(pauliInclusion V)ᴴ := by
      calc
        _ = pauliInclusion V*P*((pauliInclusion V)ᴴ*pauliInclusion V)*Q*
            (pauliInclusion V)ᴴ := by simp only [represented,Matrix.mul_assoc]
        _ = _ := by rw [pauliInclusion_gram,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [he]
    by_cases h : P=Q
    · subst Q
      rw [hP.1.idempotent,ite_eq_left rfl]
      rfl
    · rw [(sectors_spec A).2.2 P (Finset.mem_filter.mp hp).1
        Q (Finset.mem_filter.mp hq).1 h,ite_eq_right h,Matrix.mul_zero,Matrix.zero_mul]

def representedSeparable (F : Matrix η (ι × κ) ℂ) (R : Operator η) : Prop :=
  ∃ S : Operator (ι × κ),Separable S ∧ R=represented F S

theorem represented_cone_covariance (U : Matrix.unitaryGroup η ℂ)
    (F : Matrix η (ι × κ) ℂ) (R : Operator η) :
    representedSeparable F R ↔
      representedSeparable ((U:Operator η)*F) (adjointAction (U:Operator η) R) := by
  constructor
  · rintro ⟨S,hs,rfl⟩
    refine ⟨S,hs,?_⟩
    simp only [adjointAction,represented,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  · rintro ⟨S,hs,he⟩
    refine ⟨S,hs,?_⟩
    have hu : (U:Operator η)ᴴ*(U:Operator η)=1 := by
      simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp U.property).1
    have hh := congrArg (fun X : Operator η => (U:Operator η)ᴴ*X*(U:Operator η)) he
    simpa only [adjointAction,represented,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc (U:Operator η)ᴴ (U:Operator η),hu,
      Matrix.one_mul,Matrix.mul_one] using hh

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m

theorem actual_frame_advance (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ)
    (F G H : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (X : Operator (Copies Source m)) :
    represented (PartVOccurrenceRestriction.currentInclusion A V m F H) X=
      adjointAction ((H:Operator (Copies FullRecord m))*(G:Operator (Copies FullRecord m))ᴴ)
        (represented (PartVOccurrenceRestriction.currentInclusion A V m F G) X) := by
  have hg : (G:Operator (Copies FullRecord m))ᴴ*(G:Operator (Copies FullRecord m))=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp G.property).1
  have he : ((H:Operator (Copies FullRecord m))*(G:Operator (Copies FullRecord m))ᴴ)*
      PartVOccurrenceRestriction.currentInclusion A V m F G=
      PartVOccurrenceRestriction.currentInclusion A V m F H := by
    simp only [PartVOccurrenceRestriction.currentInclusion,Matrix.mul_assoc,
      ← Matrix.mul_assoc (G:Operator (Copies FullRecord m))ᴴ
        (G:Operator (Copies FullRecord m)),hg,Matrix.one_mul]
  calc
    _ = represented (((H:Operator (Copies FullRecord m))*(G:Operator (Copies FullRecord m))ᴴ)*
        PartVOccurrenceRestriction.currentInclusion A V m F G) X := by rw [he]
    _ = _ := by
      simp only [adjointAction,represented,Matrix.conjTranspose_mul,Matrix.mul_assoc]





end
end PartVSupportedOccurrenceAlgebra
