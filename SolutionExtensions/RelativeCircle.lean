module
public import RecordTest
@[expose] public section
namespace RelativeCircle
open ChallengeIV BoundaryV2 ActualJointSpectrum
open ParticleEnumeration FullSectorClosedSymmetry RetainedClosedExtension
open ActualLinkedRecordPhase FullSectorCommonHistory
open scoped Matrix BigOperators Classical ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 18000

abbrev phaseOperator (u : unitary ℂ) : RecordMatrix := phase (Fin 4 × Index) u

/-- Relative action on an ordered contribution and its adjoint. -/
theorem exponents (V : U4) (u : unitary ℂ) (X : M) :
    adjointAction (phaseOperator u) (actualUpper V X) = (u:ℂ) • actualUpper V X ∧
    adjointAction (phaseOperator u) (actualUpper V X)ᴴ =
      ((u⁻¹:unitary ℂ):ℂ) • (actualUpper V X)ᴴ := by
  refine ⟨actual_upper_phase V u X,?_⟩
  rw [SectorKernelEquations.actual_upper_star,← Unitary.star_eq_inv,Unitary.coe_star]
  exact actual_lower_phase V u Xᴴ

/-- The relative action is central on the image even before stationarity
and event matching narrow the set of admissible transformations. -/
theorem central (V : U4) (u : unitary ℂ) (S : RecordMatrix) (hr : retains V S)
    (X : M) (hx : X ∈ RetainedTernaryHull.activeSpace V) :
    ∀ A ∈ ({actualUpper V X, (actualUpper V X)ᴴ} : Set RecordMatrix),
      adjointAction (phaseOperator u) (adjointAction S A) =
        adjointAction S (adjointAction (phaseOperator u) A) := by
  obtain ⟨Y,_,hy⟩ := hr X hx
  have hs : (actualUpper V Y)ᴴ = adjointAction S (actualUpper V X)ᴴ := by
    rw [hy]
    simp only [adjointAction,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  intro A ha
  rcases ha with rfl|ha
  · rw [← hy,(exponents V u Y).1,(exponents V u X).1,hy]
    simp only [adjointAction,Matrix.mul_smul,Matrix.smul_mul]
  · rw [Set.mem_singleton_iff] at ha
    rw [ha,← hs,(exponents V u Y).2,(exponents V u X).2,hs]
    simp only [adjointAction,Matrix.mul_smul,Matrix.smul_mul]

/-- The same phase works for every history comparison, in both descriptions. -/
theorem comparison {σ : Type*} [Fintype σ] [DecidableEq σ] (V Vnext : U4)
    (F : Fin 4 → Matrix.unitaryGroup RecordIndex ℂ)
    (u : unitary ℂ) (mu : Fin 4) (x : σ → EventPoint) :
    stationary V (phaseOperator u) ∧ retains V (phaseOperator u) ∧
      Matched V Vnext F ⟨phaseOperator u,phase_unitary u⟩ u mu x := by
  obtain ⟨_,hr,hs,ha⟩ := realized V u
  exact ⟨hs,hr,matched _ _ _ _ _ _ _ ha⟩

end
end RelativeCircle
