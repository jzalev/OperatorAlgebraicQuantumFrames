module
public import ParentDerivedOppositeSlots
@[expose] public section
/-! No single simultaneous change of frame can put these six
represented actions into four-copy form. Labels and phases are immaterial. -/
namespace ParentDerivedOpposite
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

open ParentDerivedProduct (copies copies_mul copies_one copies_inj copies_add copies_smul copies_rank copies_star copies_bar)
open BranchClassificationSectors (rank_move)

theorem obstruction (F₁ : U4) : ¬ ∀ p : Face, ∃ X : M,
    BranchClassificationSectors.move F₁ (barredUnitary (W V p)) = copies X := by
  intro h
  let f := BranchClassificationSectors.move F₁
  have hAll (Y : EndM) (hY : Y ∈ A) : ∃ X : M, f Y = copies X := by
    unfold A at hY
    rw [← quadratic_eq_actual] at hY
    induction hY using StarAlgebra.adjoin_induction with
    | mem T hT =>
      rcases hT with (⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩
      · change ∃ X, f (twoSided (faceLeftGram V p) 1) = copies X
        rw [scalar_gram,show twoSided ((8:ℂ) • (1:M)) 1 = (8:ℂ) • (1:EndM) by
          simp [twoSided,Matrix.smul_kronecker]]
        exact ⟨(8:ℂ) • (1:M),by rw [map_smul,map_one,copies_smul,copies_one]⟩
      · change ∃ X, f (twoSided 1 (faceLeftGram V p)) = copies X
        rw [scalar_gram,show twoSided 1 ((8:ℂ) • (1:M)) = (8:ℂ) • (1:EndM) by
          simp [twoSided,Matrix.kronecker_smul]]
        exact ⟨(8:ℂ) • (1:M),by rw [map_smul,map_one,copies_smul,copies_one]⟩
      · exact h p
    | algebraMap r =>
      exact ⟨r • (1:M),by rw [Algebra.algebraMap_eq_smul_one,map_smul,map_one,copies_smul,copies_one]⟩
    | add _ _ _ _ hX hY =>
      obtain ⟨X,hx⟩ := hX
      obtain ⟨Y,hy⟩ := hY
      exact ⟨X+Y,by rw [map_add,hx,hy,copies_add]⟩
    | mul _ _ _ _ hX hY =>
      obtain ⟨X,hx⟩ := hX
      obtain ⟨Y,hy⟩ := hY
      exact ⟨X*Y,by rw [map_mul,hx,hy,copies_mul]⟩
    | star _ _ hX =>
      obtain ⟨X,hx⟩ := hX
      exact ⟨Xᴴ,by rw [map_star,hx,Matrix.star_eq_conjTranspose,copies_star]⟩
  obtain ⟨X,hx⟩ := hAll _ (inA (0,false))
  have hi : X*X=X := copies_inj (by rw [copies_mul,← hx,← map_mul,PPid])
  have hr := rank_move F₁ (P (0,false))
  change (f (P (0,false))).rank = _ at hr
  rw [hx,copies_rank hi,rankP] at hr
  omega

theorem nonproduct (F₁ : U4) : ¬ ∀ p : Face, ∃ X : B,
    BranchClassificationSectors.move F₁ (barredUnitary (W V p)) = barredUnitary (blocks X X) := by
  intro h
  apply obstruction F₁
  intro p
  obtain ⟨X,hx⟩ := h p
  exact ⟨barredUnitary X,hx.trans (copies_bar X).symm⟩



end
end ParentDerivedOpposite

