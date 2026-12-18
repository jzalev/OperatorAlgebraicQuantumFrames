module
public import MaskAudit
public import ObserverRecord
@[expose] public section

/-!
# From a definite leaf to its retained history

The input is a member of the ordered family of frame corners, or a marginal
at a definite prefix. The reconstruction uses the given address tests and
the submitted zero-extension rule. It is a formula for an operator, with
no assertion that this operator-valued readout is a trace-preserving channel.
-/

namespace PalomarChallenge.LeafHistory
open ObserverInduction ObserverRecord MaskAudit Part8Draft Part9Draft Part9Draft.FutureMarginal
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem current_in_history (k : ℕ) (j : Word k) : Q k j ∈ prefixHistory k j := by
  cases k with
  | zero => exact Submodule.mem_span_singleton_self _
  | succ k =>
    rcases j with ⟨i,μ⟩
    rw [prefixHistory]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

/-- An orthogonal projection fixes every member of the specified range. -/
theorem fixes_range {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : Submodule ℂ (Operator ι)} {X : Operator ι} (hx : X ∈ S) :
    act (opProjection S) X = X := by
  have hs := opProjection_spec S
  have h : X ∈ (linearAct (opProjection S)).range := by rw [hs.2]; exact hx
  obtain ⟨Y,hy⟩ := h
  change act (opProjection S) Y = X at hy
  rw [← hy, ← act_mul, hs.1.2]

/-- The rank-one leaf is contained in its full retained history. -/
theorem history_contains_leaf (k : ℕ) (j : Word k) :
    piHistory k j * frameCorner k j = frameCorner k j := by
  have hf (X : Operator (FrameIndex k)) :
      act (piHistory k j * frameCorner k j) X = act (frameCorner k j) X := by
    rw [act_mul]
    apply fixes_range (S := prefixHistory k j)
    rw [frameCorner_action]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (current_in_history k j))
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  funext a
  exact congrFun (congrFun (hf (fun s t => x (s,t))) a.1) a.2

theorem leaf_in_history (k : ℕ) (j : Word k) :
    frameCorner k j * piHistory k j = frameCorner k j := by
  have h := congrArg Matrix.conjTranspose (history_contains_leaf k j)
  rw [Matrix.conjTranspose_mul, frameCorner_selfadjoint, piHistory,
      (opProjection_spec _).1.1] at h
  exact h

/-- Evaluate the definite address tests and use their values as coefficients
of the corresponding history projectors. -/
def recover (k : ℕ) (X : Superoperator (FrameIndex k)) : Superoperator (FrameIndex k) :=
  ∑ i : Word k, Matrix.trace (frameCorner k i * X) • piHistory k i

theorem recover_leaf (k : ℕ) (j : Word k) :
    recover k (frameCorner k j) = piHistory k j := by
  simp [recover, address_response, ite_smul]

theorem recover_weighted (k : ℕ) (j : Word k) (w : ℂ) :
    recover k (w • frameCorner k j) = w • piHistory k j := by
  simp only [recover, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_smul,
    ← Finset.smul_sum]
  exact congrArg (fun X => w • X) (recover_leaf k j)

/-- A positive weight fixes the address. Dividing the readout by the
observed mass recovers the same history independently of that weight. -/
theorem positive_leaf (k : ℕ) (j : Word k) (w : ℝ) (hw : 0 < w) :
    let X := (w : ℂ) • frameCorner k j
    (∃! i : Word k, 0 < (Matrix.trace (frameCorner k i * X)).re) ∧
      (Matrix.trace X)⁻¹ • recover k X = piHistory k j := by
  refine ⟨positive_address k j w hw, ?_⟩
  rw [Matrix.trace_smul, leaf_trace, smul_eq_mul, mul_one, recover_weighted,
    smul_smul, inv_mul_cancel₀ (by exact_mod_cast hw.ne'), one_smul]

/-- At a common refinement k+L, the prefix tests recover the earlier
history without requiring a choice of the unknown continuation. -/
def recoverPrefix (k L : ℕ) (X : Superoperator (FrameIndex (k+L))) :
    Superoperator (FrameIndex k) :=
  ∑ i : Word k, Matrix.trace (prefixTest k L i * X) • piHistory k i

theorem recover_descendant (k L : ℕ) (j : Word k) (η : Word L) :
    recoverPrefix k L (frameCorner (k+L) (appendWord j L η)) = piHistory k j := by
  simp [recoverPrefix, prefix_certainty, ite_smul]

/-- Nonzero prefix weight permits conditioning. Even when the future
marginal is mixed its prefix recovers exactly the same retained history. -/
theorem recover_snapshot (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) :
    recoverPrefix k L (snapshot V k j L) = piHistory k j := by
  simp [recoverPrefix, read_own_prefix V k j L h, ite_smul]

theorem snapshot_identifies_prefix (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ)
    (h : Matrix.trace (prefixMatrix V k j L) ≠ 0) :
    ∃! i : Word k, 0 < (Matrix.trace (prefixTest k L i * snapshot V k j L)).re := by
  simp only [read_own_prefix V k j L h]
  refine ⟨j, by simp, ?_⟩
  intro i hi
  by_contra hn
  simp [hn] at hi

/-- All ranks here are computed for the given Pauli words. -/
theorem leaf_and_history (k : ℕ) (j : Word k) :
    let C := frameCorner k j
    C.rank = 1 ∧ (recover k C).rank = k + 1 ∧
      recover k C * C = C ∧ C * recover k C = C ∧
      ∀ i : Word k, Matrix.trace (frameCorner k i * C) = if i = j then 1 else 0 := by
  dsimp
  rw [recover_leaf]
  exact ⟨corner_rank k j, piHistory_rank k j, history_contains_leaf k j,
    leaf_in_history k j, fun i => address_response k j i⟩

/-- Every selection, including t, gives a rank-one child. The history
read from the child has one more dimension, while its prefix readout
returns the earlier history. -/
theorem retained_advance (k : ℕ) (j : Word k) (μ : Fin 4) :
    let C := frameCorner k j
    let C' := frameCorner (k+1) (j,μ)
    C.rank = 1 ∧ C'.rank = 1 ∧
      recoverPrefix k 1 C' = recover k C ∧
      (recover (k+1) C').rank = (recover k C).rank + 1 ∧
      historyEntropy k j < historyEntropy (k+1) (j,μ) := by
  dsimp
  rw [recover_leaf, recover_leaf]
  have h := retained_step k j μ
  exact ⟨h.1, h.2.1, recover_descendant k 1 j ((),μ), h.2.2.1, h.2.2.2.2⟩

#print axioms history_contains_leaf
#print axioms recover_leaf
#print axioms positive_leaf
#print axioms recover_descendant
#print axioms recover_snapshot
#print axioms snapshot_identifies_prefix
#print axioms leaf_and_history
#print axioms retained_advance

end
end PalomarChallenge.LeafHistory
