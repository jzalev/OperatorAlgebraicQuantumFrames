module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.StateInput
@[expose] public section

/-!
# Measured outputs at fixed response tables

Use the before and after tables of candidate_law_iff. Quantification over all
tables also covers tables obtained from any state history with its chosen
schedule. These predicates separate the existing competitor tests so that
one can study their consequences without assuming their consistency.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false

/-- The first two tests on a rival in candidate_law_iff. A pair consists of a
parent family and an event representation. The same parent must match both
the sampled transitions and the ordered reading at every history. -/
def FitsResponses {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (W : ParentDirections × EventRepresentation) : Prop :=
  (∀ k j, PalomarChallenge.liftWindow k (W.1 k j) * X k j = Y k j) ∧
  Fits (columns W.1) W.1 W.2

/-- Add the same all-probe source comparison as in candidate_law_iff.
The tensor F is arbitrary. No particular curvature expression occurs here. -/
def PassesReadout {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (W : ParentDirections × EventRepresentation)
    (F : (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) : Prop :=
  FitsResponses X Y W ∧ ∀ k j L, AgreeOnEvents (W.2.events k j L) (F k j L)
    (leafSource W.1 W.2 k j L)

end
end PalomarChallenge.Uniqueness
