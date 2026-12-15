module
public import PartVRepresentedResolution
@[expose] public section

/-! Apply the interaction identity to history-resolved, represented type
counts and the original V.2 density operator and child comparison. The
ambient complement is retained in the unitary resolution with count zero. -/
namespace PartVInteractionApplication
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVInteractionBalance PartVCompleteTypeResolution PartVRepresentedResolution
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ α : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype α] [DecidableEq α]

def taggedProjector (P : ProjectionResolution α κ) (z : ι × α) : Operator (ι × κ) :=
  recordOperator (fun h => if h=z.1 then P.proj z.2 else 0)

def tagged (P : ProjectionResolution α κ) (hP : P.support=1) :
    ProjectionResolution (ι × α) (ι × κ) where
  proj := taggedProjector P
  support := 1
  selfadjoint z := by
    rw [taggedProjector,record_star]
    congr 1
    funext h
    split_ifs <;> simp [P.selfadjoint]
  orthogonal z w := by
    rcases z with ⟨h,a⟩
    rcases w with ⟨k,b⟩
    change recordOperator (fun s => if s=h then P.proj a else 0)*
      recordOperator (fun s => if s=k then P.proj b else 0)= _
    rw [record_mul]
    by_cases hh : h=k
    · subst k
      by_cases ha : a=b
      · subst b
        simp only [ite_true]
        unfold taggedProjector
        congr 1
        funext s
        split_ifs <;> simp [P.orthogonal]
      · simp only [Prod.mk.injEq,and_false,ha,ite_false]
        ext p q
        simp only [recordOperator]
        split_ifs <;> simp [P.orthogonal,ha]
    · simp only [Prod.mk.injEq,hh,false_and,ite_false]
      ext p q
      by_cases hs : p.1=h
      · simp [recordOperator,hs,hh]
      · simp [recordOperator,hs]
  sum_eq := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.sum_apply,Fintype.sum_prod_type,taggedProjector,recordOperator]
    by_cases hij : i=j
    · subst j
      simp only [ite_true]
      have hs : (∑ c,P.proj c a b)=(1:Operator κ) a b := by
        simpa only [Matrix.sum_apply] using congrArg (fun X : Operator κ => X a b)
          (P.sum_eq.trans hP)
      rw [Finset.sum_comm]
      have he (q : α) (s : ι) :
          (if i=s then P.proj q else 0) a b=if i=s then P.proj q a b else 0 := by
        split_ifs <;> rfl
      simp_rw [he]
      simpa [Prod.mk.injEq,Matrix.one_apply] using hs
    · simp [hij,Prod.mk.injEq]

theorem tagged_weighted (P : ProjectionResolution α κ) (hP : P.support=1)
    (n : α → ℂ) (w : ι → ℂ) :
    weighted (tagged (ι:=ι) P hP) (fun z => w z.1*n z.2)=
      recordOperator (fun h => w h • weighted P n) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [weighted,Matrix.sum_apply,Fintype.sum_prod_type,tagged,taggedProjector,
    recordOperator,Matrix.smul_apply,smul_eq_mul]
  by_cases h : i=j
  · subst j
    simp only [ite_true]
    rw [Finset.sum_comm]
    have he (q : α) (s : ι) :
        (if i=s then P.proj q else 0) a b=if i=s then P.proj q a b else 0 := by
      split_ifs <;> rfl
    simp_rw [he]
    simp [Finset.mul_sum,mul_assoc]
  · simp [h]

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m
local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m
local instance configEq (A : StarSubalgebra ℂ EndM) (m : ℕ) :
    DecidableEq (Copies (CompleteSector A) m) := copiesDecidableEq _ m

def occurrenceResolution (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    ProjectionResolution (Option (Copies (CompleteSector A) m)) (Copies FullRecord m) :=
  complete (jointResolution A m) rfl
    (PartVSourcePauliFrame.pauliOccurrenceInclusion V m)
    (PartVSourcePauliFrame.pauliOccurrenceInclusion_gram V m)

def occurrenceWeight (A : StarSubalgebra ℂ EndM) (V : U4) (c : CompleteSector A) (m : ℕ) :
    Option (Copies (CompleteSector A) m) → ℂ :=
  completedWeight (fun q => (retainedMultiplicity A V c m q:ℂ))

theorem occurrence_support (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ) :
    (occurrenceResolution A V m).support=1 := rfl

def representedCount (A : StarSubalgebra ℂ EndM) (V : U4)
    (c : CompleteSector A) (m : ℕ) : Operator (Copies FullRecord m) :=
  represented (PartVRetainedSource.occurrenceInclusion A V m)
    (PartVTypeCounts.count c.val m)

theorem occurrence_count_spectral (A : StarSubalgebra ℂ EndM) (V : U4)
    (c : CompleteSector A) (m : ℕ) :
    weighted (occurrenceResolution A V m) (occurrenceWeight A V c m)=
      representedCount A V c m := by
  rw [occurrenceResolution,occurrenceWeight,completed_count]
  change represented (PartVSourcePauliFrame.pauliOccurrenceInclusion V m)
    (∑ q : Copies (CompleteSector A) m,(retainedMultiplicity A V c m q:ℂ) • joint A m q)= _
  rw [← retained_count_spectral A V c m]
  simp only [representedCount,PartVRepresentedResolution.represented,PartVRetainedSource.occurrenceInclusion,
    Matrix.conjTranspose_mul,PartVRetainedSource.copiedSupport_star,Matrix.mul_assoc]

theorem regional_count_spectral (A : StarSubalgebra ℂ EndM) (V : U4)
    (c : CompleteSector A) (m : ℕ) (x : ι → EventPoint) (M : Set EventPoint) :
    weighted (tagged (ι:=ι) (occurrenceResolution A V m) (occurrence_support A V m))
      (fun z => eventIndicator M (x z.1)*occurrenceWeight A V c m z.2)=
      regional x (fun _ => representedCount A V c m) M := by
  rw [tagged_weighted (occurrenceResolution A V m) (occurrence_support A V m)
    (occurrenceWeight A V c m) (fun h => eventIndicator M (x h)),occurrence_count_spectral]
  rfl

def carrierUnitary (L m : ℕ) (G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4) :
    Matrix.unitaryGroup (Word L × Copies FullRecord m) ℂ :=
  ⟨PartVCarrierHistory.liftCarrier (H μ*star G:Matrix.unitaryGroup (Copies FullRecord m) ℂ),
    Unitary.mem_iff.mpr (PartVCarrierHistory.liftCarrier_unitary (H μ*star G))⟩

/-- General incoming/outgoing type algebras can differ. Both complete
resolutions are derived, including their representation complements. -/
theorem actual_v2_interaction_balance
    (A₀ AMinus APlus : StarSubalgebra ℂ EndM) (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4)
    (cMinus : CompleteSector AMinus) (cPlus : CompleteSector APlus)
    (xMinus xPlus : Word L → EventPoint) (M : Set EventPoint) :
    let S := PartVActualSourceState.retainedContribution A₀ W h ell k j L m F G
    let R := PartVCarrierHistory.recordBlock S μ μ
    let U := PartVCarrierHistory.liftCarrier
      (H μ*star G:Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    let VMinus := PartVPropagation.parent W k j
    let VPlus := PartVPropagation.parent W (k+1) (j,μ)
    let P := tagged (ι:=Word L) (occurrenceResolution AMinus VMinus m)
      (occurrence_support AMinus VMinus m)
    let Q := tagged (ι:=Word L) (occurrenceResolution APlus VPlus m)
      (occurrence_support APlus VPlus m)
    let nMinus := fun z => eventIndicator M (xMinus z.1)*occurrenceWeight AMinus VMinus cMinus m z.2
    let nPlus := fun z => eventIndicator M (xPlus z.1)*occurrenceWeight APlus VPlus cPlus m z.2
    value (PartVCarrierHistory.childDescription S 1 (H μ*star G) μ) xPlus
        (fun _ => representedCount APlus VPlus cPlus m) M-
      value R xMinus (fun _ => representedCount AMinus VMinus cMinus m) M=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q U b).trace := by
  dsimp only
  rw [PartVCarrierHistory.childDescription_eq_ordered]
  simp only [Submonoid.coe_one,Matrix.mul_one]
  have ht := density_weighted_balance
    (tagged (ι:=Word L) (occurrenceResolution AMinus (PartVPropagation.parent W k j) m)
      (occurrence_support AMinus (PartVPropagation.parent W k j) m))
    (tagged (ι:=Word L) (occurrenceResolution APlus (PartVPropagation.parent W (k+1) (j,μ)) m)
      (occurrence_support APlus (PartVPropagation.parent W (k+1) (j,μ)) m))
    rfl rfl (carrierUnitary L m G H μ)
    (PartVCarrierHistory.recordBlock
      (PartVActualSourceState.retainedContribution A₀ W h ell k j L m F G) μ μ)
    (fun z => eventIndicator M (xMinus z.1)*occurrenceWeight AMinus (PartVPropagation.parent W k j) cMinus m z.2)
    (fun z => eventIndicator M (xPlus z.1)*occurrenceWeight APlus (PartVPropagation.parent W (k+1) (j,μ)) cPlus m z.2)
  rw [regional_count_spectral,regional_count_spectral] at ht
  exact ht






/-- The algebra arguments in the preceding universal application can be
the actual algebras derived from the source, current parent, and selected
child. No proposed particle table is supplied to choose these algebras. -/
theorem actual_parent_interaction_balance
    (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4)
    (cMinus : CompleteSector (actualSectorAlgebra (PartVPropagation.parent W k j)))
    (cPlus : CompleteSector (actualSectorAlgebra (PartVPropagation.parent W (k+1) (j,μ))))
    (xMinus xPlus : Word L → EventPoint) (M : Set EventPoint) :
    let VSource := PartVPropagation.parent W h ell
    let VMinus := PartVPropagation.parent W k j
    let VPlus := PartVPropagation.parent W (k+1) (j,μ)
    let AMinus := actualSectorAlgebra VMinus
    let APlus := actualSectorAlgebra VPlus
    let S := PartVActualSourceState.retainedContribution
      (actualSectorAlgebra VSource) W h ell k j L m F G
    let R := PartVCarrierHistory.recordBlock S μ μ
    let U := PartVCarrierHistory.liftCarrier
      (H μ*star G:Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    let P := tagged (ι:=Word L) (occurrenceResolution AMinus VMinus m)
      (occurrence_support AMinus VMinus m)
    let Q := tagged (ι:=Word L) (occurrenceResolution APlus VPlus m)
      (occurrence_support APlus VPlus m)
    let nMinus := fun z => eventIndicator M (xMinus z.1)*occurrenceWeight AMinus VMinus cMinus m z.2
    let nPlus := fun z => eventIndicator M (xPlus z.1)*occurrenceWeight APlus VPlus cPlus m z.2
    value (PartVCarrierHistory.childDescription S 1 (H μ*star G) μ) xPlus
        (fun _ => representedCount APlus VPlus cPlus m) M-
      value R xMinus (fun _ => representedCount AMinus VMinus cMinus m) M=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q U b).trace :=
  actual_v2_interaction_balance _ _ _ W h ell k j L m F G H μ cMinus cPlus
    xMinus xPlus M


end
end PartVInteractionApplication
