module
public import PartVHistoryParticleInteraction
@[expose] public section

/-! Complete resolutions on a direct sum with genuinely different
finite occurrence spaces at different histories. This is a coordinate
description of the direct sum, not a replacement by independent states. -/
namespace PartVDependentResolution
open BoundaryV2 ChallengeIV PartVInteractionBalance
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {κ α : ι → Type} [∀ i,Fintype (κ i)] [∀ i,DecidableEq (κ i)]
  [∀ i,Fintype (α i)] [∀ i,DecidableEq (α i)]

def projection (P : ∀ i,ProjectionResolution (α i) (κ i)) (z : Sigma α) :
    Operator (Sigma κ) := Matrix.blockDiagonal' (Pi.single z.1 ((P z.1).proj z.2))

theorem family_sum (P : ∀ i,ProjectionResolution (α i) (κ i))
    (n : ∀ i,α i → ℂ) :
    (∑ z : Sigma α, n z.1 z.2 • projection P z)=
      Matrix.blockDiagonal' (fun i => weighted (P i) (n i)) := by
  have hs : (∑ z : Sigma α, n z.1 z.2 • Pi.single z.1 ((P z.1).proj z.2))=
      (fun i => weighted (P i) (n i)) := by
    funext i
    rw [Finset.sum_apply,Fintype.sum_sigma]
    rw [Finset.sum_eq_single i]
    · simp [weighted]
    · intro h _ hhi
      simp [Pi.single_eq_of_ne hhi.symm]
    · simp
  calc
    _ = Matrix.blockDiagonal'
        (∑ z : Sigma α, n z.1 z.2 • Pi.single z.1 ((P z.1).proj z.2)) := by
      have hd := map_sum (Matrix.blockDiagonal'AddMonoidHom κ κ ℂ)
        (fun z : Sigma α => n z.1 z.2 • Pi.single z.1 ((P z.1).proj z.2)) Finset.univ
      simpa only [Matrix.blockDiagonal'AddMonoidHom_apply,Matrix.blockDiagonal'_smul,
        projection] using hd.symm
    _ = _ := congrArg Matrix.blockDiagonal' hs

def resolution (P : ∀ i,ProjectionResolution (α i) (κ i))
    (hP : ∀ i,(P i).support=1) : ProjectionResolution (Sigma α) (Sigma κ) where
  proj := projection P
  support := 1
  selfadjoint z := by
    rw [projection,Matrix.blockDiagonal'_conjTranspose]
    congr 1
    funext i
    by_cases hi : i=z.1
    · subst i
      simp [(P z.1).selfadjoint]
    · simp [Pi.single_eq_of_ne hi]
  orthogonal z w := by
    rcases z with ⟨i,a⟩
    rcases w with ⟨j,b⟩
    unfold projection
    rw [← Matrix.blockDiagonal'_mul]
    by_cases hij : i=j
    · subst j
      by_cases hab : a=b
      · subst b
        simp only [ite_true]
        congr 1
        funext s
        by_cases hsi : s=i
        · subst s; simp [(P i).orthogonal]
        · simp [Pi.single_eq_of_ne hsi]
      · have hne : (⟨i,a⟩:Sigma α)≠⟨i,b⟩ := by
          intro he
          exact hab (eq_of_heq (Sigma.mk.inj he).2)
        rw [ite_eq_right hne]
        have hz : (Pi.single i ((P i).proj a):∀ s,Operator (κ s))*
            Pi.single i ((P i).proj b)=0 := by
          funext s
          by_cases hsi : s=i
          · subst s; simp [(P i).orthogonal,hab]
          · simp [Pi.single_eq_of_ne hsi]
        change Matrix.blockDiagonal' ((Pi.single i ((P i).proj a):∀ s,Operator (κ s))*
          Pi.single i ((P i).proj b))=0
        rw [hz,Matrix.blockDiagonal'_zero]
    · have hne : (⟨i,a⟩:Sigma α)≠⟨j,b⟩ := fun he => hij (congrArg Sigma.fst he)
      rw [ite_eq_right hne]
      have hz : (Pi.single i ((P i).proj a):∀ s,Operator (κ s))*
          Pi.single j ((P j).proj b)=0 := by
        funext s
        by_cases hsi : s=i
        · subst s; simp [Pi.single_eq_of_ne hij]
        · simp [Pi.single_eq_of_ne hsi]
      change Matrix.blockDiagonal' ((Pi.single i ((P i).proj a):∀ s,Operator (κ s))*
        Pi.single j ((P j).proj b))=0
      rw [hz,Matrix.blockDiagonal'_zero]
  sum_eq := by
    have he := family_sum P (fun _ _ => (1:ℂ))
    simp only [one_smul] at he
    rw [he]
    have hs : (fun i => weighted (P i) (fun _ => (1:ℂ)))=1 := by
      funext i
      change weighted (P i) (fun _ => (1:ℂ))=(1:Operator (κ i))
      simpa only [weighted,one_smul] using (P i).sum_eq.trans (hP i)
    rw [hs,Matrix.blockDiagonal'_one]

theorem weighted_resolution (P : ∀ i,ProjectionResolution (α i) (κ i))
    (hP : ∀ i,(P i).support=1) (n : ∀ i,α i → ℂ) :
    weighted (resolution P hP) (fun z => n z.1 z.2)=
      Matrix.blockDiagonal' (fun i => weighted (P i) (n i)) := family_sum P n

/-- All off-diagonal history and occurrence blocks of R remain present.
Completeness is derived even though the sizes of the summands differ. -/
theorem coherent_balance
    {β : ι → Type} [∀ i,Fintype (β i)] [∀ i,DecidableEq (β i)]
    (P : ∀ i,ProjectionResolution (α i) (κ i))
    (Q : ∀ i,ProjectionResolution (β i) (κ i))
    (hP : ∀ i,(P i).support=1) (hQ : ∀ i,(Q i).support=1)
    (U : Matrix.unitaryGroup (Sigma κ) ℂ) (R : Operator (Sigma κ))
    (nMinus : ∀ i,α i → ℂ) (nPlus : ∀ i,β i → ℂ) :
    (adjointAction (U:Operator (Sigma κ)) R*
      Matrix.blockDiagonal' (fun i => weighted (Q i) (nPlus i))).trace-
      (R*Matrix.blockDiagonal' (fun i => weighted (P i) (nMinus i))).trace=
      (∑ b,∑ a,(nPlus b.1 b.2-nMinus a.1 a.2)*
        (R*diagonalTerm (resolution P hP) (resolution Q hQ) U b a).trace)+
      ∑ b,nPlus b.1 b.2*(R*coherence (resolution P hP) (resolution Q hQ) U b).trace := by
  have ht := density_weighted_balance (resolution P hP) (resolution Q hQ)
    rfl rfl U R (fun z => nMinus z.1 z.2) (fun z => nPlus z.1 z.2)
  rw [weighted_resolution,weighted_resolution] at ht
  exact ht




end
end PartVDependentResolution
