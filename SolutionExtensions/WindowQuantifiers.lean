module
public import PartIIV2
@[expose] public section
namespace WindowQuantifiers
open BoundaryV2
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- At a specified label the requested child determines the whole tuple. -/
theorem inverse_at (μ : Fin 4) (X : WindowOperator) :
    (windowBranch μ)ᴴ * (windowBranch μ * X * (windowBranch μ)ᴴ) * windowBranch μ = X := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (windowBranch μ)ᴴ (windowBranch μ),
    (windowBranch_unitary μ).1,Matrix.one_mul,Matrix.mul_one]

theorem any_child (k : ℕ) (j : Word k) (μ : Fin 4) (A : WindowOperator)
    (h : IsMatrixUnitary A) :
    ∃ F : FrameFamily, ClosedEnsembleFrameFamily F ∧
      frameWindowAlignment F (k+1) (j,μ) = A ∧
      ∀ a, frameWindowAlignment F (k+1) (j,a) =
        (windowBranch a * (windowBranch μ)ᴴ) * A * (windowBranch a * (windowBranch μ)ᴴ)ᴴ := by
  let D := (windowBranch μ)ᴴ * A * windowBranch μ
  have hd : IsMatrixUnitary D := isMatrixUnitary_mul
    (isMatrixUnitary_mul (isMatrixUnitary_adjoint (windowBranch_unitary μ)) h)
    (windowBranch_unitary μ)
  obtain ⟨F,hf,_,ha⟩ := unitaryDirections_realize_closedEnsemble (fun _ _ => D) (fun _ _ => hd)
  refine ⟨F,hf,?_,?_⟩
  · rw [ha]
    simp only [D, Matrix.mul_assoc, ← Matrix.mul_assoc (windowBranch μ) (windowBranch μ)ᴴ,
      (windowBranch_unitary μ).2, Matrix.one_mul, Matrix.mul_one]
  · intro a
    rw [ha]
    simp only [D,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem constant_alignment :
    ∃ F : FrameFamily, ClosedEnsembleFrameFamily F ∧
      ∀ k j, frameWindowAlignment F k j = 1 := by
  refine ⟨_,stationaryRefinementFrames_closed identityWindowUnitaryFamily,?_⟩
  intro k j
  rw [stationaryRefinement_windowAlignment,prescribedWindow_identityWindowUnitaryFamily]

end
end WindowQuantifiers
