module
public import Solution.JointBase
@[expose] public section

/-!
# The fraction of a completed frame history common to all frames

Problem statement. Only the original Solution is imported.
See Challenge.md for the frame notation. The goal is to prove Challenge.
-/
namespace LambdaK
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false

/-- The history algebra consists of all ordered relations X = π X π.
It is viewed as a complex vector space with the Hilbert–Schmidt pairing. -/
def retained (K : ℕ) (ℓ : Word K) : Submodule ℂ (Superoperator (FrameIndex K)) :=
  let π := piHistory K ℓ
  LinearMap.ker (linearAct (twoSided π π) - LinearMap.id)

/-- The intersection is over the whole configuration space at grade K.
It is formed before specifying a local frame or conditioning on a child. -/
def shared (K : ℕ) : Submodule ℂ (Superoperator (FrameIndex K)) :=
  ⨅ ℓ : Word K, retained K ℓ

/-- The trace is taken on the space of operators. Both projections are
written in the full frame algebra, extended by zero off their supports. -/
def IsCoefficient (K : ℕ) (ℓ : Word K) (a : ℝ) : Prop :=
  (opProjection (shared K) - (a : ℂ) • opProjection (retained K ℓ)).trace = 0

/-- Determine the common projection, then solve for its scalar part.
The event question uses the Solution's conditional trace at positive weight. -/
def Challenge : Prop :=
  (∀ K (ℓ : Word K),
    opProjection (shared K) = twoSided (historyCorner K ℓ 0) (historyCorner K ℓ 0) ∧
    Module.finrank ℂ (shared K) = 1 ∧
    Module.finrank ℂ (retained K ℓ) = (K+1)^2 ∧
    ∀ a : ℝ, IsCoefficient K ℓ a ↔ a = 1 / ((K:ℝ)+1)^2) ∧
  (∃! f : ℕ → ℝ, ∀ K (ℓ : Word K), IsCoefficient K ℓ (f K)) ∧
  (∀ (k : ℕ) (j : Word k) (L m : ℕ)
     (ρ : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L)
     (p : EventPoint) (r : Word L → ℝ),
     (∀ η, IsCoefficient (k+L) (appendWord j L η) (r η)) →
     0 < (eventWeight L m ρ x {p}).re →
     snapshotValue L m ρ x (fun η => (r η : ℂ)) p =
       ((1 / (((k+L:ℕ):ℝ)+1)^2 : ℝ) : ℂ))

end
end LambdaK
