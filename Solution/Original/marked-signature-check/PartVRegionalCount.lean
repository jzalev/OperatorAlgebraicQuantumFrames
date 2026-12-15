module
public import PartVTypeCounts
public import PartVActualSourceState
public import PartVCarrierHistory
@[expose] public section

/-! V.4(i),(ii),(iv). A regional observable is selected by the same event
projector as the geometric record quantities. The joint operator is never
dephased in these identities. Positivity hypotheses below are generic
matrix lemmas; the generated-state applications derive positivity. -/
namespace PartVRegionalCount
open BoundaryV2 ChallengeIV PartVPositiveTensor
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def recordOperator (A : ι → Operator κ) : Operator (ι × κ) :=
  fun p q => if p.1=q.1 then A p.1 p.2 q.2 else 0

def diagonalBlock (R : Operator (ι × κ)) (η : ι) : Operator κ :=
  R.submatrix (fun a => (η,a)) (fun a => (η,a))

theorem record_mul (A B : ι → Operator κ) :
    recordOperator A * recordOperator B=recordOperator (fun η => A η*B η) := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,recordOperator]
  by_cases h : η=ξ
  · subst ξ
    simp
  · simp [h]

theorem record_star (A : ι → Operator κ) :
    (recordOperator A)ᴴ=recordOperator (fun η => (A η)ᴴ) := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  by_cases h : η=ξ <;> simp [recordOperator,Matrix.conjTranspose_apply,h,Ne.symm]

theorem record_positive (A : ι → Operator κ) (hA : ∀ η,(A η).PosSemidef) :
    (recordOperator A).PosSemidef := by
  choose B hB using fun η => positive_gram (hA η)
  have he : (recordOperator B)ᴴ*recordOperator B=recordOperator A := by
    rw [record_star,record_mul]
    congr 1
    funext η
    exact hB η
  rw [← he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

def regional (x : ι → EventPoint) (A : ι → Operator κ) (M : Set EventPoint) :
    Operator (ι × κ) :=
  recordOperator (fun η => eventIndicator M (x η) • A η)

def value (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (M : Set EventPoint) : ℂ := (R*regional x A M).trace

theorem event_tensor_record (x : ι → EventPoint) (M : Set EventPoint) :
    eventProjector x M ⊗ₖ (1:Operator κ)=
      recordOperator (fun η => eventIndicator M (x η) • (1:Operator κ)) := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  by_cases h : η=ξ <;> by_cases hab : a=b <;>
    simp [eventProjector,recordOperator,Matrix.kroneckerMap_apply,h,hab]

theorem event_selection_commutes (x : ι → EventPoint) (A : ι → Operator κ)
    (M : Set EventPoint) :
    (eventProjector x M ⊗ₖ (1:Operator κ))*recordOperator A=
      recordOperator A*(eventProjector x M ⊗ₖ (1:Operator κ)) := by
  rw [event_tensor_record,record_mul,record_mul]
  congr 1
  funext η
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]

theorem record_mul_entry (R : Operator (ι × κ)) (A : ι → Operator κ)
    (η ξ : ι) (a b : κ) :
    (R*recordOperator A) (η,a) (ξ,b)=
      ∑ c : κ,R (η,a) (ξ,c)*A ξ c b := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Finset.sum_eq_single ξ]
  · simp [recordOperator]
  · intro ζ _ hζ
    simp [recordOperator,hζ]
  · simp

theorem regional_as_event_selection (x : ι → EventPoint) (A : ι → Operator κ)
    (M : Set EventPoint) :
    regional x A M =
      (eventProjector x M ⊗ₖ (1:Operator κ))*recordOperator A := by
  have he : eventProjector x M ⊗ₖ (1:Operator κ)=
      recordOperator (fun η => eventIndicator M (x η) • (1:Operator κ)) := by
    ext ⟨η,a⟩ ⟨ξ,b⟩
    by_cases h : η=ξ <;> by_cases hab : a=b <;>
      simp [eventProjector,recordOperator,Matrix.kroneckerMap_apply,h,hab]
  unfold regional
  rw [he,record_mul]
  congr 1
  funext η
  simp only [Matrix.smul_mul,Matrix.one_mul]

theorem value_leaf_sum (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (M : Set EventPoint) :
    value R x A M =
      ∑ η : ι,eventIndicator M (x η)*(diagonalBlock R η*A η).trace := by
  simp only [value,regional,Matrix.trace,Matrix.diag,
    Fintype.sum_prod_type,record_mul_entry]
  apply Finset.sum_congr rfl
  intro η _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  simp only [diagonalBlock,Matrix.mul_apply,Matrix.submatrix_apply,
    Matrix.smul_apply,smul_eq_mul]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem regional_positive (x : ι → EventPoint) (A : ι → Operator κ)
    (hA : ∀ η,(A η).PosSemidef) (M : Set EventPoint) :
    (regional x A M).PosSemidef := by
  classical
  apply record_positive
  intro η
  by_cases h : x η∈M
  · simpa only [eventIndicator_mem h,one_smul] using hA η
  · simp only [eventIndicator_not_mem h,zero_smul]
    exact Matrix.PosSemidef.zero

theorem positive_pairing (R A : Operator κ) (hR : R.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ (R*A).trace := by
  obtain ⟨B,hB⟩ := positive_gram hA
  have hp := hR.conjTranspose_mul_mul_same Bᴴ
  have ht : (B*R*Bᴴ).trace=(R*(Bᴴ*B)).trace := by
    calc
      _ = (B*(R*Bᴴ)).trace := by rw [Matrix.mul_assoc]
      _ = ((R*Bᴴ)*B).trace := Matrix.trace_mul_comm _ _
      _ = _ := by rw [Matrix.mul_assoc]
  rw [← hB,← ht]
  simpa only [Matrix.conjTranspose_conjTranspose] using hp.trace_nonneg

theorem value_nonnegative (R : Operator (ι × κ)) (hR : R.PosSemidef)
    (x : ι → EventPoint) (A : ι → Operator κ) (hA : ∀ η,(A η).PosSemidef)
    (M : Set EventPoint) : 0 ≤ value R x A M :=
  positive_pairing R _ hR (regional_positive x A hA M)

theorem value_additive (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (M N : Set EventPoint) (h : Disjoint M N) :
    value R x A (M∪N)=value R x A M+value R x A N := by
  simp only [value_leaf_sum,eventIndicator_union_of_disjoint h,add_mul,Finset.sum_add_distrib]

theorem indicator_atomic (x : ι → EventPoint) (M : Set EventPoint) (η : ι) :
    (∑ p∈BoundaryV2.eventSupport x,eventIndicator M p*eventIndicator {p} (x η))=
      eventIndicator M (x η) := by
  classical
  have hm : x η∈BoundaryV2.eventSupport x :=
    Finset.mem_image.mpr ⟨η,Finset.mem_univ _,rfl⟩
  rw [Finset.sum_eq_single (x η)]
  · simp [eventIndicator]
  · intro p _ hp
    simp [eventIndicator,Ne.symm hp]
  · exact fun hn => False.elim (hn hm)

theorem value_atomic (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (M : Set EventPoint) :
    value R x A M =
      ∑ p∈BoundaryV2.eventSupport x,eventIndicator M p*value R x A {p} := by
  simp only [value_leaf_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro η _
  simp only [← mul_assoc,← Finset.sum_mul,indicator_atomic]

def geometricRecord (o : ι → ℂ) : Operator (ι × κ) :=
  recordOperator (fun η => o η • (1:Operator κ))

def reducedGeometric (R : Operator (ι × κ)) (x : ι → EventPoint)
    (o : ι → ℂ) (p : EventPoint) : ℂ :=
  value R x (fun η => o η • (1:Operator κ)) {p} /
    value R x (fun _ => (1:Operator κ)) {p}

theorem reducedGeometric_formula (R : Operator (ι × κ)) (x : ι → EventPoint)
    (o : ι → ℂ) (p : EventPoint) :
    reducedGeometric R x o p=
      (∑ η : ι,eventIndicator {p} (x η)*o η*(diagonalBlock R η).trace) /
      (∑ η : ι,eventIndicator {p} (x η)*(diagonalBlock R η).trace) := by
  simp only [reducedGeometric,value_leaf_sum,Matrix.mul_smul,Matrix.mul_one,
    Matrix.trace_smul,smul_eq_mul,mul_assoc]

theorem geometric_reduction (R : Operator (ι × κ)) (x : ι → EventPoint)
    (o : ι → ℂ) (M : Set EventPoint) :
    (R*((eventProjector x M ⊗ₖ (1:Operator κ))*geometricRecord o)).trace =
      ∑ η : ι,eventIndicator M (x η)*o η*(diagonalBlock R η).trace := by
  rw [geometricRecord,← regional_as_event_selection]
  change value R x (fun η => o η • (1:Operator κ)) M=_
  rw [value_leaf_sum]
  apply Finset.sum_congr rfl
  intro η _
  simp only [Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul,mul_assoc]

/-- The density is the actual generated history restriction, not an input
state. The event map is the earlier Pauli–Fourier representation. -/
theorem generated_count_nonnegative (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (a : PauliFourierAmplitude L)
    (A : StarSubalgebra ℂ EndM)
    (P : PartVTypeCounts.Sector A (PartVPropagation.parent W k j))
    (M : Set EventPoint) :
    0 ≤ value (PartVActualSourceState.jointSourceRecord W k j L m)
      (pauliFourierEventPosition L a)
      (fun _ => PartVRetainedSource.occurrenceInclusion A (PartVPropagation.parent W k j) m *
        PartVTypeCounts.count P.val m *
        (PartVRetainedSource.occurrenceInclusion A (PartVPropagation.parent W k j) m)ᴴ) M := by
  apply value_nonnegative _ (PartVActualSourceState.jointSourceRecord_positive W k j L m)
  intro _
  exact PartVTypeCounts.inclusion_represents_count A _ P m









end
end PartVRegionalCount
