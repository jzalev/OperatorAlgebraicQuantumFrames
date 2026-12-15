module
public import ChallengeIV.SampleGrams
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open BoundaryV2
open scoped Matrix BigOperators

theorem act_identity (X : M) : act (1 : EndM) X = X := by
  ext i j
  change ((1 : EndM) *ᵥ vec X) (i,j) = _
  rw [Matrix.one_mulVec]
  rfl

theorem act_right_unitary_range (T S : EndM) (hS : IsMatrixUnitary S) :
    Set.range (act (T*S)) = Set.range (act T) := by
  ext Y
  constructor
  · rintro ⟨X,rfl⟩
    exact ⟨act S X, (act_composition T S X).symm⟩
  · rintro ⟨X,rfl⟩
    refine ⟨act Sᴴ X, ?_⟩
    rw [act_composition, ← act_composition S Sᴴ X, hS.2, act_identity]

theorem defect_curvature_same_range (V : U4) (μ ν : Fin 4) :
    Set.range (act (defect V μ ν)) = Set.range (act (orderedCurvature V μ ν)) := by
  have he : defect V μ ν = orderedCurvature V μ ν *
      ((barredUnitary (child V μ))ᴴ*(barredUnitary (child V ν))ᴴ) := by
    rw [actual_defect_factor]
    simp only [orderedCurvature,Matrix.mul_assoc]
  rw [he]
  exact act_right_unitary_range _ _ (isMatrixUnitary_mul
    (isMatrixUnitary_adjoint (barredUnitary_unitary (child_unitary V μ)))
    (isMatrixUnitary_adjoint (barredUnitary_unitary (child_unitary V ν))))

theorem plaquette_same (V : U4) (μ : Fin 4) : plaquette V μ μ=1 := by
  unfold plaquette matrixPlaquette
  calc
    _ = child V μ*(child V μ*(child V μ)ᴴ)*(child V μ)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [(child_unitary V μ).2,Matrix.mul_one,(child_unitary V μ).2]

theorem defect_same_apply (V : U4) (μ : Fin 4) (X : M) :
    act (defect V μ μ) X=0 := by
  rw [defect_apply,plaquette_same]
  simp [adjointAction]

theorem defect_reverse_apply (V : U4) (μ ν : Fin 4) (X : M) :
    act (defect V ν μ) X =
      -act (defect V μ ν) (adjointAction (plaquette V μ ν)ᴴ X) := by
  rw [defect_apply,defect_apply,plaquette_reverse,adjointAction_comp]
  rw [(plaquette_unitary V μ ν).2]
  simp [adjointAction]

/-- Using all ordered pairs does not add any defect image to the six faces. -/
theorem six_faces_same_seed (V : U4) :
    defectSeed (fun p : Face => defect V p.val.1 p.val.2) =
      defectSeed (allDefects V) := by
  apply le_antisymm
  · apply Submodule.span_le.2
    rintro Y ⟨p,X,rfl⟩
    exact Submodule.subset_span ⟨p.val,X,rfl⟩
  · apply Submodule.span_le.2
    rintro Y ⟨⟨μ,ν⟩,X,rfl⟩
    change act (defect V μ ν) X ∈ _
    rcases lt_trichotomy μ ν with h|rfl|h
    · exact Submodule.subset_span ⟨⟨(μ,ν),h⟩,X,rfl⟩
    · rw [defect_same_apply]
      exact Submodule.zero_mem _
    · rw [defect_reverse_apply V ν μ X]
      apply Submodule.neg_mem
      exact Submodule.subset_span ⟨⟨(ν,μ),h⟩,adjointAction (plaquette V ν μ)ᴴ X,rfl⟩

theorem six_faces_same_bimodule (V : U4) :
    completeDefectBimodule (fun p : Face => defect V p.val.1 p.val.2) =
      completeDefectBimodule (allDefects V) := by
  unfold completeDefectBimodule
  rw [six_faces_same_seed]

end
end ChallengeIV
