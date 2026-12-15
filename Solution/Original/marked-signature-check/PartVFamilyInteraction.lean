module
public import PartVParticleInteraction
@[expose] public section

/-! History-dependent type resolutions and counts. Different histories
can have different type label sets and multiplicities; their joint density
operator is not replaced by a sum of independent states. -/
namespace PartVFamilyInteraction
open BoundaryV2 ChallengeIV PartVRegionalCount PartVInteractionBalance
open PartVOccurrenceProducts PartVInteractionApplication PartVParticleSupport
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {α : ι → Type} [∀ i,Fintype (α i)] [∀ i,DecidableEq (α i)]

def projection (P : ∀ i,ProjectionResolution (α i) κ) (z : Sigma α) : Operator (ι × κ) :=
  recordOperator (fun h => if h=z.1 then (P z.1).proj z.2 else 0)

def resolution (P : ∀ i,ProjectionResolution (α i) κ) (hP : ∀ i,(P i).support=1) :
    ProjectionResolution (Sigma α) (ι × κ) where
  proj := projection P
  support := 1
  selfadjoint z := by
    rw [projection,record_star]
    congr 1
    funext h
    split_ifs <;> simp [(P z.1).selfadjoint]
  orthogonal z w := by
    rcases z with ⟨h,a⟩
    rcases w with ⟨k,b⟩
    change recordOperator (fun s => if s=h then (P h).proj a else 0)*
      recordOperator (fun s => if s=k then (P k).proj b else 0)= _
    rw [record_mul]
    by_cases hh : h=k
    · subst k
      by_cases ha : a=b
      · subst b
        simp only [ite_true]
        unfold projection
        congr 1
        funext s
        split_ifs <;> simp [(P h).orthogonal]
      · have hz : (⟨h,a⟩:Sigma α)≠⟨h,b⟩ := by
          intro he
          exact ha (eq_of_heq (Sigma.mk.inj he).2)
        rw [ite_eq_right hz]
        ext p q
        simp only [recordOperator]
        split_ifs <;> simp [(P h).orthogonal,ha]
    · have hz : (⟨h,a⟩:Sigma α)≠⟨k,b⟩ := fun he => hh (congrArg Sigma.fst he)
      rw [ite_eq_right hz]
      ext p q
      by_cases hs : p.1=h
      · simp [recordOperator,hs,hh]
      · simp [recordOperator,hs]
  sum_eq := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp only [Matrix.sum_apply,Fintype.sum_sigma,projection,recordOperator]
    by_cases hij : i=j
    · subst j
      simp only [ite_true]
      rw [Finset.sum_eq_single i]
      · simpa only [ite_true,Matrix.sum_apply,Matrix.one_apply,Prod.mk.injEq,and_self,
          true_and] using
          congrArg (fun X : Operator κ => X a b) ((P i).sum_eq.trans (hP i))
      · intro h _ hhi
        simp [Ne.symm hhi]
      · simp
    · simp [hij,Prod.mk.injEq]

theorem weighted_resolution (P : ∀ i,ProjectionResolution (α i) κ)
    (hP : ∀ i,(P i).support=1) (n : ∀ i,α i → ℂ) :
    weighted (resolution P hP) (fun z => n z.1 z.2)=
      recordOperator (fun i => weighted (P i) (n i)) := by
  ext ⟨i,a⟩ ⟨j,b⟩
  simp only [weighted,Matrix.sum_apply,Fintype.sum_sigma,resolution,projection,
    recordOperator,Matrix.smul_apply,smul_eq_mul]
  by_cases hij : i=j
  · subst j
    simp only [ite_true]
    rw [Finset.sum_eq_single i]
    · simp
    · intro h _ hhi
      simp [Ne.symm hhi]
    · simp
  · simp [hij]

/-- The matrix balance applies to the entire history-dependent family,
including every off-diagonal history/type density block. -/
theorem complete_family_balance
    {β : ι → Type} [∀ i,Fintype (β i)] [∀ i,DecidableEq (β i)]
    (P : ∀ i,ProjectionResolution (α i) κ) (Q : ∀ i,ProjectionResolution (β i) κ)
    (hP : ∀ i,(P i).support=1) (hQ : ∀ i,(Q i).support=1)
    (U : Matrix.unitaryGroup (ι × κ) ℂ) (R : Operator (ι × κ))
    (nMinus : ∀ i,α i → ℂ) (nPlus : ∀ i,β i → ℂ) :
    (adjointAction (U:Operator (ι × κ)) R*
      recordOperator (fun i => weighted (Q i) (nPlus i))).trace-
      (R*recordOperator (fun i => weighted (P i) (nMinus i))).trace=
      (∑ b : Sigma β,∑ a : Sigma α,(nPlus b.1 b.2-nMinus a.1 a.2)*
        (R*diagonalTerm (resolution P hP) (resolution Q hQ) U b a).trace)+
      ∑ b : Sigma β,nPlus b.1 b.2*(R*coherence (resolution P hP) (resolution Q hQ) U b).trace := by
  have ht := density_weighted_balance (resolution P hP) (resolution Q hQ)
    rfl rfl U R (fun z => nMinus z.1 z.2) (fun z => nPlus z.1 z.2)
  rw [weighted_resolution,weighted_resolution] at ht
  exact ht




end
end PartVFamilyInteraction
