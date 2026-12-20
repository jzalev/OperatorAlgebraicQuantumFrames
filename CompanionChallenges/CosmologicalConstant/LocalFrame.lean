module
public import CompanionChallenges.CosmologicalConstant.LambdaKProof
import all CompanionChallenges.CosmologicalConstant.LambdaKProof
@[expose] public section

/-!
# Reading the current depth in a larger configuration space

The denominator for a local frame j is the dimension of the operator
algebra shared by every continuation of j. The numerator is the dimension
of the algebra shared by all configurations at the same grade.
Both are computed as actual intersections. Varying the length of the
continuations changes neither dimension. This is a result about the
configuration algebra. It makes no identification with a metric source.
-/
namespace LambdaK
open PalomarChallenge PalomarChallenge.Part9Draft PalomarChallenge.Part8Draft
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sharedHistory {k : ℕ} (j : Word k) (L : ℕ) :=
  ⨅ η : Word L, prefixHistory (k+L) (appendWord j L η)

def sharedAtFrame {k : ℕ} (j : Word k) (L : ℕ) :=
  ⨅ η : Word L, retained (k+L) (appendWord j L η)

theorem no_continuation {k : ℕ} (j : Word k) :
    sharedHistory j 0 = prefixHistory k j := by
  ext X
  simp only [sharedHistory, Submodule.mem_iInf, appendWord]
  exact ⟨fun h => h (), fun h _ => h⟩

/-- A further step only carries the intersection forward by zero extension. -/
theorem descendants_step {k : ℕ} (j : Word k) (L : ℕ) :
    sharedHistory j (L+1) =
      (sharedHistory j L).map (zeroExtend (FrameIndex (k+L))) := by
  ext A
  simp only [sharedHistory, Submodule.mem_iInf, Submodule.mem_map]
  constructor
  · intro h
    have ex (η : Word L) :=
      separate (k+L) (appendWord j L η) A (h (η,0)) (h (η,1))
    obtain ⟨B,_,he⟩ := ex (blank L)
    refine ⟨B, ?_, he⟩
    intro η
    obtain ⟨D,hd,he'⟩ := ex η
    rw [zeroExtend_injective _ (he.trans he'.symm)]
    exact hd
  · rintro ⟨B,hB,rfl⟩ ⟨η,μ⟩
    change zeroExtend (FrameIndex (k+L)) B ∈ prefixHistory (k+L+1) (appendWord j L η,μ)
    rw [prefixHistory]
    exact Submodule.mem_sup_left ⟨B,hB η,rfl⟩

theorem sharedHistory_rank {k : ℕ} (j : Word k) (L : ℕ) :
    Module.finrank ℂ (sharedHistory j L) = k+1 := by
  induction L with
  | zero =>
    rw [no_continuation]
    exact prefixHistory_dimension k j
  | succ L ih =>
    rw [descendants_step]
    exact (Submodule.equivMapOfInjective (zeroExtend (FrameIndex (k+L)))
      (zeroExtend_injective _) (sharedHistory j L)).finrank_eq.symm.trans ih

/-- Every ordered pair of the retained history directions contributes. -/
theorem frame_projection {k : ℕ} (j : Word k) (L : ℕ) :
    opProjection (sharedAtFrame j L) =
      twoSided (opProjection (sharedHistory j L)) (opProjection (sharedHistory j L)) := by
  apply opProjection_eq
  apply (projection_fixed_spec _ _).mpr
  refine ⟨compression_is_projection _ (opProjection_spec _).1, ?_⟩
  intro A
  simp only [act_twoSided, sharedAtFrame, Submodule.mem_iInf, mem_retained,
    piHistory, fun S => on_both (opProjection S) A (opProjection_spec S).1,
    on_left, sharedHistory, Submodule.mem_iInf]
  exact ⟨fun h η => ⟨fun X => h.1 X η,fun X => h.2 X η⟩,
    fun h => ⟨fun X η => (h η).1 X,fun X η => (h η).2 X⟩⟩

theorem frame_dimension {k : ℕ} (j : Word k) (L : ℕ) :
    Module.finrank ℂ (sharedAtFrame j L) = (k+1)^2 := by
  apply Nat.cast_injective (R := ℂ)
  rw [← trace_rank,frame_projection,compression_trace,sharedHistory_rank,Nat.cast_pow]

/-- Trace test for the current frame on *any* continuation space.
The same ambient grade k+L is used for both intersections. -/
theorem current_frame {k : ℕ} (j : Word k) (L : ℕ) (a : ℝ) :
    (opProjection (shared (k+L)) - (a : ℂ) • opProjection (sharedAtFrame j L)).trace = 0
      ↔ a = Lambda k := by
  rw [Matrix.trace_sub, Matrix.trace_smul, trace_rank, trace_rank,
    (dimensions (k+L) (blank _)).1,frame_dimension,smul_eq_mul,sub_eq_zero,eq_comm,
    ← eq_div_iff (by exact_mod_cast (show (k+1)^2 ≠ 0 from pow_ne_zero _ (Nat.succ_ne_zero k))),
    lambda_value]
  rw [← Complex.ofReal_inj (z := a)]
  simp

/-- The trace test at the current frame agrees with the original endpoint
test on j itself. No future step is needed to read the coefficient. -/
theorem same_as_present {k : ℕ} (j : Word k) (L : ℕ) (a : ℝ) :
    (opProjection (shared (k+L)) - (a : ℂ) • opProjection (sharedAtFrame j L)).trace = 0
      ↔ IsCoefficient k j a := by
  rw [current_frame, solve, lambda_value]

#print axioms descendants_step
#print axioms sharedHistory_rank
#print axioms frame_projection
#print axioms frame_dimension
#print axioms current_frame
#print axioms same_as_present
end
end LambdaK
end
