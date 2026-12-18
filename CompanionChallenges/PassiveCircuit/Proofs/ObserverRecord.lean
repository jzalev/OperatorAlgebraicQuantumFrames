module
public import ObserverInduction
public import FutureMarginal
public import BranchNetwork
public import BuresArrow
@[expose] public section

/-!
# Which information survives when the observer sees a marginal?

A prefix test is exact on all descendants and on their conditional mixture.
Every other test with the same action on descendants agrees there. This fixes
only what can be read in the compatible subspace. The entropy of a retained
history is distinguished from the rank of a leaf or of a reduced state.
-/
namespace PalomarChallenge.ObserverRecord
open Part8Draft Part9Draft ObserverInduction Part9Draft.FutureMarginal
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def snapshot (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :=
  traceLabels k L (futureState V k j L)

/-- Linearity extends the exact response on every leaf to the marginal,
including a mixed marginal with any number of nonzero continuations. -/
theorem marginal_mask (V : ParentDirections) (k : ℕ) (j i : Word k) (L : ℕ) :
    prefixTest k L i * snapshot V k j L =
      if i = j then snapshot V k j L else 0 := by
  rw [snapshot, future_state_marginal, Finset.mul_sum]
  simp only [Matrix.mul_smul, read_prefix]
  by_cases h : i = j <;> simp [h]

theorem read_own_prefix (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) (i : Word k) :
    Matrix.trace (prefixTest k L i * snapshot V k j L) =
      if i = j then 1 else 0 := by
  rw [marginal_mask]
  split
  · exact future_state_trace V k j L h
  · exact Matrix.trace_zero _ _

/-- Any two operators with the same response on the compatible corners
agree on the whole prefix projection and on the observer's mixture. -/
theorem agree_on_prefix (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (A B : Superoperator (FrameIndex (k+L)))
    (h : ∀ η : Word L, A * frameCorner (k+L) (appendWord j L η) =
      B * frameCorner (k+L) (appendWord j L η)) :
    A * prefixTest k L j = B * prefixTest k L j ∧
    A * snapshot V k j L = B * snapshot V k j L := by
  have he : A * prefixTest k L j = B * prefixTest k L j := by
    simp only [prefixTest, Finset.mul_sum, h]
  have hm : prefixTest k L j * snapshot V k j L = snapshot V k j L := by
    rw [marginal_mask, ite_eq_left rfl]
  exact ⟨he, by rw [← hm, ← Matrix.mul_assoc, he, Matrix.mul_assoc, hm]⟩

theorem retained_step (k : ℕ) (j : Word k) (μ : Fin 4) :
    (frameCorner k j).rank = 1 ∧ (frameCorner (k+1) (j,μ)).rank = 1 ∧
    (piHistory (k+1) (j,μ)).rank = (piHistory k j).rank + 1 ∧
    historyEntropy (k+1) (j,μ) - historyEntropy k j =
      Real.log (((k : ℝ)+2) / ((k : ℝ)+1)) ∧
    historyEntropy k j < historyEntropy (k+1) (j,μ) := by
  have e := history_entropy k j μ
  exact ⟨corner_rank _ _, corner_rank _ _, (piHistory_rank (k+1) (j,μ)).trans (congrArg Nat.succ (piHistory_rank k j)).symm,
    e.2.1, sub_pos.mp e.2.2⟩

/-- This combines the operational self-location statement with its
actual realization on the closed network, without a psychological premise. -/
theorem internal_record (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (L : ℕ) (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) :
    Fintype.card (Word k) = 4^k ∧ Fintype.card (Word L) = 4^L ∧
    IsMatrixUnitary (BranchNetwork.network V k j L) ∧
    (futureState V k j L).rank = 1 ∧
    (snapshot V k j L).rank = Nat.card {η : Word L // prefixRay V k j L η ≠ 0} ∧
    (∀ i : Word k, Matrix.trace (prefixTest k L i * snapshot V k j L) =
      if i = j then 1 else 0) ∧
    ∀ μ : Fin 4, historyEntropy k j < historyEntropy (k+1) (j,μ) :=
  ⟨addresses _, addresses _, BranchNetwork.network_of_directions V k j hV L,
   (coherent_pure V k j L h).2.2, reduced_rank V k j L h,
   read_own_prefix V k j L h, fun μ => (retained_step k j μ).2.2.2.2⟩

end
end PalomarChallenge.ObserverRecord
