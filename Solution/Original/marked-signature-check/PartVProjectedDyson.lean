module
public import PartVSupportedSectorMatch
@[expose] public section

/-! Exact relation of the review's compressed defects to the complete
ordered expansion. Projection between successive factors is retained as
an operation; it is not assumed to commute with a general step. -/
namespace PartVProjectedDyson
open BoundaryV2 ChallengeIV PartVInteractionSequence PartVCompleteTypeResolution
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def insertion (P U : Operator ι) : Operator ι := P*(U-1)*P
def factor (P U : Operator ι) : Operator ι := 1+insertion P U

theorem factor_explicit (P U : Operator ι) (hP : P*P=P) :
    factor P U=(1-P)+P*U*P := by
  simp only [factor,insertion,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hP]
  abel

theorem factor_on_support (P U : Operator ι) (hP : P*P=P) :
    factor P U*P=P*U*P := by
  rw [factor_explicit P U hP]
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,hP,sub_self,zero_add,
    Matrix.mul_assoc]

theorem complete_factor (U : Operator ι) : factor 1 U=U := by
  simp [factor,insertion]

def insertionTerms : List (Operator ι) → List (Operator ι)
  | [] => [1]
  | D::ds => insertionTerms ds ++ (insertionTerms ds).map (fun A => D*A)

theorem review_terms_are_complete_terms (ds : List (Operator ι)) :
    terms (ds.map (fun D => 1+D))=insertionTerms ds := by
  induction ds with
  | nil => rfl
  | cons D ds ih => simp only [List.map_cons,terms,insertionTerms,ih,add_sub_cancel_left]

theorem review_ordered_sum (ds : List (Operator ι)) :
    (insertionTerms ds).sum=ordered (ds.map (fun D => 1+D)) := by
  rw [← review_terms_are_complete_terms,terms_sum]

theorem review_density_expansion (ds : List (Operator ι)) (R : Operator ι) :
    adjointAction (ordered (ds.map (fun D => 1+D))) R=
      ((insertionTerms ds).map (fun A =>
        ((insertionTerms ds).map (fun B => A*R*Bᴴ)).sum)).sum := by
  rw [ordered_density,review_terms_are_complete_terms]

theorem two_step_excursion (P U V : Operator ι) (hP : P*P=P) :
    P*U*V*P=(P*U*P)*(P*V*P)+P*U*(1-P)*V*P := by
  calc
    _ = P*U*(P+(1-P))*V*P := by rw [add_sub_cancel,Matrix.mul_one]
    _ = (P*U*P)*V*P+P*U*(1-P)*V*P := by
      simp only [Matrix.mul_add,Matrix.add_mul]
    _ = _ := by
      have he : (P*U*P)*(P*V*P)=(P*U*P)*V*P := by
        calc
          _ = P*U*(P*P)*V*P := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hP]
      rw [he]

theorem two_step_agreement_iff (P U V : Operator ι) (hP : P*P=P) :
    P*U*V*P=(P*U*P)*(P*V*P) ↔ P*U*(1-P)*V*P=0 := by
  rw [two_step_excursion P U V hP]
  exact add_eq_left

theorem relative_increment (U V : Matrix.unitaryGroup ι ℂ) :
    ((U:Operator ι)*(V:Operator ι)ᴴ-1)*(V:Operator ι)=
      (U:Operator ι)-(V:Operator ι) := by
  have hV : IsMatrixUnitary (V:Operator ι) := Unitary.mem_iff.mp V.property
  rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hV.1,Matrix.mul_one]

theorem projected_relative_increment (P : Operator ι)
    (U V : Matrix.unitaryGroup ι ℂ) :
    insertion P ((U:Operator ι)*(V:Operator ι)ᴴ)=
      P*((U:Operator ι)-(V:Operator ι))*(V:Operator ι)ᴴ*P := by
  have hV : IsMatrixUnitary (V:Operator ι) := Unitary.mem_iff.mp V.property
  unfold insertion
  have he : ((U:Operator ι)-(V:Operator ι))*(V:Operator ι)ᴴ=
      (U:Operator ι)*(V:Operator ι)ᴴ-1 := by rw [Matrix.sub_mul,hV.2]
  rw [← he]
  simp only [Matrix.mul_assoc]

theorem ordered_commutes (P : Operator ι) (us : List (Operator ι))
    (h : ∀ U∈us,Commute U P) : Commute (ordered us) P := by
  induction us with
  | nil => exact Commute.one_left P
  | cons U us ih =>
      exact (h U (by simp)).mul_left (ih (fun V hV => h V (by simp [hV])))

theorem ordered_projected_on_reducing_support (P : Operator ι) (hP : P*P=P)
    (us : List (Operator ι)) (h : ∀ U∈us,Commute U P) :
    ordered (us.map (factor P))*P=ordered us*P := by
  induction us with
  | nil => simp [ordered]
  | cons U us ih =>
      have hU := h U (by simp)
      have ht : ∀ V∈us,Commute V P := fun V hV => h V (by simp [hV])
      have hProd : Commute (ordered us) P := ordered_commutes P us ht
      have hup : P*U*P=U*P := by rw [← hU.eq,Matrix.mul_assoc,hP]
      simp only [List.map_cons,ordered]
      rw [Matrix.mul_assoc,ih ht,hProd.eq,← Matrix.mul_assoc,factor_on_support P U hP,hup]
      calc
        _ = U*(P*ordered us) := Matrix.mul_assoc _ _ _
        _ = U*(ordered us*P) := by rw [← hProd.eq]
        _ = _ := (Matrix.mul_assoc _ _ _).symm

theorem actual_face_insertion (V : U4) (p : Face) (P : EndM) :
    insertion P (barredUnitary (plaquette V p.val.1 p.val.2))=
      P*defect V p.val.1 p.val.2*P := rfl

/-- All actual type-central projections reduce every actual plaquette
of their parent. No spectral-projector invariance is assumed here. -/
theorem actual_type_dyson (V : U4) (c : CompleteSector (actualSectorAlgebra V))
    (ps : List Face) :
    ordered ((ps.map (fun p => barredUnitary (plaquette V p.val.1 p.val.2))).map
      (factor c.val))*c.val=
      ordered (ps.map (fun p => barredUnitary (plaquette V p.val.1 p.val.2)))*c.val := by
  have hc := ((PartVRetainedSource.sectors_spec (actualSectorAlgebra V)).1 c.val).mp c.property
  apply ordered_projected_on_reducing_support c.val hc.1.idempotent
  intro U hU
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hU
  exact (hc.1.central _ (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p,rfl⟩))).symm






end
end PartVProjectedDyson
