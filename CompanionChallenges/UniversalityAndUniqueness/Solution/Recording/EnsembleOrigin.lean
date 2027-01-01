module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.JointCriterion
@[expose] public section

namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part9Draft.ArcFamily Part9Draft.ExclusionChain
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- The original compatible ensemble realizes the entire parent family in a single
stationary update. The unused column belongs to the window representation.
At each history one completion supplies the parent before the four outcomes
are taken. The same parent supplies the blank blocks and the recursive frames. -/
def EnsembleOrigin (V : ParentDirections) : Prop :=
  ∃ hV : UnitaryDirections V,
    BoundaryV2.ClosedEnsembleFrameFamily (recursiveBranchFrames V hV) ∧
    (∀ k j, IsMatrixUnitary (closedDilation (V k j)) ∧
      (∑ μ, measurementEffect (V k j) μ) = 1 ∧
      ∀ μ, dilationBlock (closedDilation (V k j)) μ 0 = recordedBlock (V k j) μ ∧
        BoundaryV2.frameWindowAlignment (recursiveBranchFrames V hV)
          (k+1) (wordSourceEquiv (k+1) (j,μ)) = childWindow V k j μ) ∧
    ∀ (S : Submodule ℂ (positionHilbert WindowIndex)) (i : WindowIndex),
      (∀ y ∈ S, y i = 0) → ∀ U : HSColumns WindowIndex ≃ₗᵢ[ℂ] HSColumns WindowIndex,
      ∃ direction : BoundaryV2.CompatibleCompletion S U →
          positionHilbert WindowIndex ≃ₗᵢ[ℂ] positionHilbert WindowIndex,
        (∀ X, (BoundaryV2.ensembleAction direction).symm (BoundaryV2.ensembleAction direction X) = X) ∧
        ∀ k j, ∃ s, direction s = BoundaryV2.matrixUnitaryDirection (V k j) (hV k j) ∧
          (∀ X, (U.symm (s.val X)) i = direction s (X i)) ∧
          ∀ μ, BoundaryV2.derivedChildWindow (sourceWindowFamily V hV) k
            (wordSourceEquiv k j) μ = childWindow V k j μ

/-- S.II.2 and S.IV.0 apply to every unitary parent family, including grade zero.
Reuse the compatible completion theorem and its recursively aligned endpoints. -/
theorem ensemble_origin (V : ParentDirections) (hV : UnitaryDirections V) :
    EnsembleOrigin V := by
  refine ⟨hV,recursiveBranchFrames_closed V hV,?_,?_⟩
  · intro k j
    obtain ⟨hu,hb⟩ := closed_dilation _ (hV k j)
    exact ⟨hu,(measurement_completeness _ (hV k j)).2,
      fun μ => ⟨hb μ,recursiveBranchFrames_alignment V hV k j μ⟩⟩
  · intro S i hi U
    obtain ⟨direction,stationary,_,recover⟩ :=
      BoundaryV2.windowDirections_in_one_closed_ensemble S i hi U (sourceWindowFamily V hV)
    refine ⟨direction,stationary,?_⟩
    intro k j
    obtain ⟨s,hs,read,_⟩ := recover k (wordSourceEquiv k j)
    refine ⟨s,?_,?_,childWindow_derived V hV k j⟩
    · simpa only [sourceWindowFamily,Equiv.symm_apply_apply] using hs
    · rw [hs]
      exact read

/-- The active reflected parent comes from the same ensemble construction and
fits its own ordered geometry. Its coherent response fails the marked test.
This does not compare two fits on one common recording. -/
theorem reflected_origin (p : Arc) :
    EnsembleOrigin (RelativePhase.W p) ∧
    Fits (columns (RelativePhase.W p)) (RelativePhase.W p) (RelativePhase.G p) ∧
    ¬ Tested (childOutputs (RelativePhase.W p) 0) := by
  refine ⟨ensemble_origin _ (RelativePhase.unit p),RelativePhase.fits p,?_⟩
  intro h
  obtain ⟨W,hw,hm⟩ := (tested_iff _).mp h
  have fit := (child_fit_iff _ (RelativePhase.unit p) W).mp hw
  have eq := (ExclusionChain.unique fit (RelativePhase.fits p)).1
  rw [eq] at hm
  exact RelativePhase.fails_marked p 0 () (hm 0 ())

end
end PalomarChallenge.Uniqueness.Joint
