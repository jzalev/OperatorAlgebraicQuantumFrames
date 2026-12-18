module
public import MixedReadout
public import RadialShell
@[expose] public section

/-!
# From the actual temporal polars to the passive frame marginal

Fix a positive prefix j. The continuation in D062 comes from the recorded
circuit. After tracing the explicit labels, its matched Pauli blocks carry
the squared traces of the ordered G024(b) polars. There is no independent
measurement preparation, choice of feedback or uniform branch prior.

The factors in a path product are scalars. Successive polars belong to
different comparison grades. Their traces multiply without identifying
these spaces or mistaking the result for a coherent path amplitude.
-/

namespace PalomarChallenge.PassiveBorn
open Part8Draft Part9Draft Part9Draft.FutureMarginal MixedReadout
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The factors are evaluated at the successive local histories along ζ. -/
def polarProduct (V : ParentDirections) (k : ℕ) (j : Word k) :
    (n : ℕ) → Word n → ℂ
  | 0, _ => 1
  | n+1, (ζ,μ) => polarProduct V k j n ζ *
      Matrix.trace (polarStep V (k+n) (appendWord j n ζ) μ)

variable (V : ParentDirections) (hV : UnitaryDirections V)
  (k : ℕ) (j : Word k) (μ : Fin 4) (n : ℕ) (ζ : Word n) (L : ℕ)
include hV

/-- D033 at every finite depth, including paths whose weight is zero. -/
theorem path_weight :
    historyWeight V k j n ζ = ‖polarProduct V k j n ζ‖^2 := by
  induction n with
  | zero => cases ζ; simp [weight_overlap, amplitude, polarProduct]
  | succ n ih =>
    obtain ⟨ζ,μ⟩ := ζ
    have e := (RadialShell.born_from_polar V hV (k+n) (appendWord j n ζ) μ).2
    simp only [weight_overlap, amplitude, appendWord, Nat.add_zero, one_mul] at e
    rw [polarProduct, norm_mul, mul_pow, ← ih ζ, weight_overlap, weight_overlap,
        amplitude, norm_mul, mul_pow, e]

/-- Given only the matched suffix lines, every path block of the present
marginal has this trace and this unnormalized descendant operator. -/
theorem path_block (hp : 0 < historyWeight V 0 () k j) :
    let B := block k j n ζ L (mixed V k j (n+L))
    let p := ‖polarProduct V k j n ζ‖^2
    B.trace = (p : ℂ) ∧ B = (p : ℂ) •
      read (k+n) (appendWord j n ζ) L (mixed V (k+n) (appendWord j n ζ) L) := by
  dsimp only
  rw [← path_weight V hV]
  exact ⟨MixedReadout.block_trace V hV k j n ζ L hp,
    MixedReadout.path_block V hV k j n ζ L hp⟩

/-- The same formula on one branch uses exactly the temporal step and
the actual child. It needs no positivity hypothesis for that child. -/
theorem polar_block (hp : 0 < historyWeight V 0 () k j) :
    let B := block k j 1 ((),μ) L (mixed V k j (1+L))
    let p := ‖Matrix.trace (polarStep V k j μ)‖^2
    B.trace = (p : ℂ) ∧ B = (p : ℂ) • read (k+1) (j,μ) L (mixed V (k+1) (j,μ) L) := by
  simpa only [polarProduct, appendWord, Nat.add_zero, one_mul] using path_block V hV k j 1 ((),μ) L hp

/-- Exactly the nonzero selected components admit normalization. -/
theorem nonzero_iff (hp : 0 < historyWeight V 0 () k j) :
    let B := block k j 1 ((),μ) L (mixed V k j (1+L))
    (B ≠ 0 ↔ selectedQ V k j μ ≠ 0) ∧
    (0 < B.trace.re ↔ selectedQ V k j μ ≠ 0) := by
  dsimp only
  rw [MixedReadout.block_trace V hV k j 1 ((),μ) L hp, Complex.ofReal_re]
  by_cases hy : selectedQ V k j μ = 0
  · have hz : historyWeight V k j 1 ((),μ) = 0 := by
      rw [RadialShell.history_ratio V hV,hy]
      simp [hsLength,pairing]
    rw [MixedReadout.path_block V hV k j 1 ((),μ) L hp, hz]
    simp [hy]
  · have hq := (RadialShell.born_angle V hV k j μ hy).1
    have hn : block k j 1 ((),μ) L (mixed V k j (1+L)) ≠ 0 := by
      intro hz
      have ht := MixedReadout.block_trace V hV k j 1 ((),μ) L hp
      rw [hz,Matrix.trace_zero] at ht
      exact hq.ne' (Complex.ofReal_eq_zero.mp ht.symm)
    exact ⟨iff_of_true hn hy, iff_of_true hq hy⟩

/-- The Bures angle and the C028 effect give the same probability.
Normalizing the chosen block and matching the suffix coordinates
recovers the full child marginal for the remaining horizon. -/
theorem conditioned (hp : 0 < historyWeight V 0 () k j)
    (hy : selectedQ V k j μ ≠ 0) :
    let B := block k j 1 ((),μ) L (mixed V k j (1+L))
    let S := suffixMap (k+1) (j,μ) L
    let θ := RadialShell.buresAngle (predecessorQ V k j) (selectedQ V k j μ)
    B.trace.re = (Matrix.trace (measurementEffect (V k j) μ * pauliLine 0)).re ∧
    B.trace.re = Real.cos θ ^ 2 ∧
    S * ((B.trace)⁻¹ • B) * Sᴴ = mixed V (k+1) (j,μ) L := by
  obtain ⟨hq,_,htr,_,_,_,hθ⟩ := RadialShell.born_angle V hV k j μ hy
  refine ⟨?_,?_,MixedReadout.child_marginal V hV k j 1 ((),μ) L hp hq⟩
  · dsimp only
    rw [MixedReadout.block_trace V hV k j 1 ((),μ) L hp, Complex.ofReal_re,htr]
  · dsimp only
    rw [MixedReadout.block_trace V hV k j 1 ((),μ) L hp, Complex.ofReal_re,hθ]

/-- Express the present suffix coordinates as a residual word and its
preceding n-step control. This reindexing changes no basis vectors. -/
def order (n L : ℕ) :=
  (PathPartition.words n L).symm.trans (Equiv.prodComm (Word n) (Word L))

/-- Simultaneous decomposition of the entire matched marginal at any
cut. All 4^n controls appear, including those with a zero block.
Off-diagonal control pairs vanish only in the label-traced marginal. -/
theorem direct_sum (hp : 0 < historyWeight V 0 () k j) :
    read k j (n+L) (mixed V k j (n+L)) =
      BranchNetwork.blocks (order n L) (fun ζ : Word n =>
        ((‖polarProduct V k j n ζ‖^2 : ℝ) : ℂ) •
        read (k+n) (appendWord j n ζ) L (mixed V (k+n) (appendWord j n ζ) L)) := by
  ext u v : 1
  obtain ⟨⟨ζ,η⟩, rfl⟩ := (PathPartition.words n L).surjective u
  obtain ⟨⟨ζ',ξ⟩, rfl⟩ := (PathPartition.words n L).surjective v
  simp only [BranchNetwork.blocks, Matrix.submatrix_apply, order, Equiv.trans_apply,
    Equiv.symm_apply_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
  by_cases e : ζ = ζ'
  · subst ζ'
    rw [ite_eq_left rfl,PathPartition.words_apply,PathPartition.words_apply]
    exact congrArg (fun B : Operator (Word L) => B η ξ) (path_block V hV k j n ζ L hp).2
  · have hne : PathPartition.words n L (ζ,η) ≠ PathPartition.words n L (ζ',ξ) :=
      fun h => e (Prod.mk.inj ((PathPartition.words n L).injective h)).1
    rw [ite_eq_right e, read_mixed, Matrix.diagonal_apply_ne _ hne]

/-- Return from the suffix basis to the actual D062 frame coordinates. -/
theorem reconstruction (hp : 0 < historyWeight V 0 () k j) :
    let S := suffixMap k j (n+L)
    mixed V k j (n+L) = S *
      BranchNetwork.blocks (order n L) (fun ζ : Word n =>
        ((‖polarProduct V k j n ζ‖^2 : ℝ) : ℂ) •
        read (k+n) (appendWord j n ζ) L (mixed V (k+n) (appendWord j n ζ) L)) * Sᴴ := by
  rw [← direct_sum V hV k j n L hp]
  exact (MixedReadout.reassemble V k j (n+L)).symm

end
end PalomarChallenge.PassiveBorn
