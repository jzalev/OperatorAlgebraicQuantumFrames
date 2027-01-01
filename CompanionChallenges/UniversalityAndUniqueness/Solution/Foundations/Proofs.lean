module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Algebras
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Transitions
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Boundary
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.LoopCriterion
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.JointLaw
@[expose] public section

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- The growing identity example refutes universal existence of ordered readings.
-/
theorem every_comparison_false : ¬ EveryComparisonAdmitsReading := by
  intro hall
  have test := unchanged_comparison ℕ (realizedSupports ℕ)
    (realizedAdvances ℕ) (realizedSupports_zero ℕ) (realizedSupports_next ℕ)
  obtain ⟨V,_,_,_,hu,hn⟩ := test.2
  obtain ⟨W,g,he,_,hf⟩ := hall ℕ (realizedSupports ℕ) (realizedAdvances ℕ)
    (realizedSupports_zero ℕ) (realizedSupports_next ℕ) (fun _ _ => 1) (fun k _ => test.1 k)
  have e := hu W (fun k j => (he k j).symm)
  subst W
  exact hn _ g hf

/-- The stationary law holds, while the two weakenings of the ordered reading fail.
-/
theorem stationary_scope :
    RecordedJointLaw ∧ ¬ UnmarkedSign ∧ ¬ EveryComparisonAdmitsReading :=
  ⟨recorded_joint_law, unmarked_sign_false, every_comparison_false⟩

open ResponseHistory TransitionLift
open scoped ComplexOrder

/-- For the present density as encoding, each letter must preserve all linear
relations and the observed densities must span the matrix space. These tests are
also sufficient for uniqueness over every past and continuation. -/
theorem density_updates_unique_iff {A ι : Type} [Fintype ι] [DecidableEq ι]
    (ρ : List A → {m : Operator ι // m.PosSemidef ∧ m.trace = 1}) :
    let X : ResponseHistory.State ρ → Operator ι := fun s => (s.val []).val
    (∃! D : A → Superoperator ι, ∀ j w : List A,
      act (product D w) (ρ j).val = (ρ (j ++ w)).val) ↔
    ∀ a, PreservesRelations X (fun s => X ((canonical ρ).step s a)) ∧
      Submodule.span ℂ (Set.range (fun j => (ρ j).val)) = ⊤ := by
  intro X
  have read (j : List A) : X (point ρ j) = (ρ j).val := by
    change (ρ (j ++ [])).val = (ρ j).val
    rw [List.append_nil]
  have image : Set.range X = Set.range (fun j => (ρ j).val) := by
    ext m
    constructor
    · rintro ⟨⟨_,j,rfl⟩,rfl⟩
      exact ⟨j,(read j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨point ρ j,read j⟩
  simpa only [read, image] using canonical_histories_unique_iff ρ X

open GaugeStatements Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion

/-- At every history require a unitary comparison preserving the inherited units
and one sampled block matching the prescribed arc column. A compatible pair exists
exactly when the loop test holds. That test is also equivalent to uniqueness with
the canonical parent, geometry, field identity, defect sectors and detection of the
action and generators. -/
theorem comparison_joint_iff (P : (k : ℕ) → Word k → Arc)
    (M : (k : ℕ) → Word k → Superoperator (FrameIndex (k+1)))
    (hm : ∀ k j, IsMatrixUnitary (M k j) ∧ WindowExhaustion.Preserves k (M k j))
    (hz : ∀ k j, ∃ z : Address k, closedColumn (sampledWindow k (M k j) z) = column (P k j)) :
    let fits := fun W : ParentDirections × EventRepresentation =>
      (∀ k j, M k j = PalomarChallenge.liftWindow k (W.1 k j)) ∧
      Fits (columns W.1) W.1 W.2
    ((∃ W, fits W) ↔ LoopTest P) ∧
    (LoopTest P ↔ (∃! W, fits W) ∧ ∀ W, fits W →
      W = (rowParents P, rowGeometry P) ∧ FieldIdentity W.1 W.2 ∧
      CanonicalDefectDecomposition W.1 ∧ Matched.DetectsAction W.1 ∧
      Moving.DetectsGenerators W.1) := by
  intro fits
  obtain ⟨test, forced⟩ := full_comparison_criterion P M hm hz
  refine ⟨⟨?_,fun h => (test.mp h).exists⟩, ⟨?_, fun h => test.mpr h.1⟩⟩
  · rintro ⟨W,hW⟩
    exact test.mpr ⟨W,hW,fun U hU => (forced U hU).trans (forced W hW).symm⟩
  · intro h
    refine ⟨test.mp h, fun W hw => ⟨forced W hw, ?_⟩⟩
    rw [forced W hw]
    exact law_from_loop P h

end
end PalomarChallenge.Uniqueness
