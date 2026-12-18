module
public import PassiveConditioning
public import CoherentReadout
@[expose] public section
/-!
# Suffix statistics and descendant marginals from the present mixed marginal

The sole state input to the readout is the D062 frame marginal after tracing
the explicit labels. The suffix map uses the known ordered Pauli frame.
No observable that detects coherence between distinct labels is assumed.
-/
namespace PalomarChallenge.MixedReadout
open Part8Draft Part9Draft Part9Draft.FutureMarginal
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- D062 with only the explicit continuation register traced out. -/
def mixed (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :=
  traceLabels k L (futureState V k j L)

/-- Use the normalized Pauli suffix vectors as columns. -/
def read (k : ℕ) (j : Word k) (L : ℕ) (X : Operator (Coord (k+L))) : Operator (Word L) :=
  (suffixMap k j L)ᴴ * X * suffixMap k j L

/-- Select a fixed path, retaining both of the remaining label indices. -/
def block (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L : ℕ)
    (X : Operator (Coord (k+(n+L)))) :=
  (read k j (n+L) X).submatrix (appendWord ζ L) (appendWord ζ L)

theorem read_mixed (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :
    read k j L (mixed V k j L) =
      Matrix.diagonal (fun η => futureRecord V k j L η η) :=
  recover_diagonal k j L (futureRecord V k j L)

theorem reassemble (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :
    suffixMap k j L * read k j L (mixed V k j L) * (suffixMap k j L)ᴴ =
      mixed V k j L := by
  rw [read_mixed]
  exact (marginal_diagonal k j L (futureRecord V k j L)).symm

private theorem inj (n : ℕ) (ζ : Word n) (L : ℕ) : Function.Injective (appendWord ζ L) := by
  intro η ξ e
  rw [← PathPartition.words_apply, ← PathPartition.words_apply] at e
  exact (Prod.mk.inj ((PathPartition.words n L).injective e)).2

variable (V : ParentDirections) (hV : UnitaryDirections V)
  (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L : ℕ)
include hV

/-- The path probability is the sum of the matched suffix diagonals. -/
theorem path_probability (hp : 0 < historyWeight V 0 () k j) :
    (∑ η : Word L, read k j (n+L) (mixed V k j (n+L))
        (appendWord ζ L η) (appendWord ζ L η)) = (historyWeight V k j n ζ : ℂ) := by
  simp only [read_mixed, Matrix.diagonal_apply_eq]
  exact CoherentReadout.record_trace V hV k j n ζ L hp

theorem block_trace (hp : 0 < historyWeight V 0 () k j) :
    Matrix.trace (block k j n ζ L (mixed V k j (n+L))) =
      (historyWeight V k j n ζ : ℂ) := path_probability V hV k j n ζ L hp

/-- Unnormalized comparison. It also holds when the entire child block vanishes. -/
theorem path_block (hp : 0 < historyWeight V 0 () k j) :
    block k j n ζ L (mixed V k j (n+L)) =
      (historyWeight V k j n ζ : ℂ) •
        read (k+n) (appendWord j n ζ) L (mixed V (k+n) (appendWord j n ζ) L) := by
  rw [block,read_mixed,read_mixed]
  ext η ξ : 1
  simp only [Matrix.submatrix_apply,Matrix.diagonal_apply,Matrix.smul_apply,
    (inj n ζ L).eq_iff]
  by_cases he : η = ξ
  · subst ξ
    simp only [↓reduceIte]
    exact congrArg (fun R : Operator (Word L) => R η η)
      (CoherentReadout.record_block V hV k j n ζ L hp)
  · simp [he]

/-- All scalar normalization comes from the block of the current marginal. -/
theorem child_coordinates (hp : 0 < historyWeight V 0 () k j)
    (hq : 0 < historyWeight V k j n ζ) :
    let B := block k j n ζ L (mixed V k j (n+L))
    (Matrix.trace B)⁻¹ • B =
      read (k+n) (appendWord j n ζ) L (mixed V (k+n) (appendWord j n ζ) L) := by
  have hn : (historyWeight V k j n ζ : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  dsimp only
  rw [block_trace V hV k j n ζ L hp, path_block V hV k j n ζ L hp, inv_smul_smul₀ hn]

/-- The full descendant frame marginal follows by returning to its Pauli coordinates.
The left-hand side uses only the present marginal and fixed address maps. -/
theorem child_marginal (hp : 0 < historyWeight V 0 () k j)
    (hq : 0 < historyWeight V k j n ζ) :
    let B := block k j n ζ L (mixed V k j (n+L))
    let S := suffixMap (k+n) (appendWord j n ζ) L
    S * ((Matrix.trace B)⁻¹ • B) * Sᴴ =
      traceLabels (k+n) L (futureState V (k+n) (appendWord j n ζ) L) := by
  dsimp only
  rw [child_coordinates V hV k j n ζ L hp hq]
  exact reassemble V _ _ _

/-- Two different window families with the same present marginal give the
same path probability and, if positive, the same descendant mixed state. -/
theorem equal_predictions (W : ParentDirections) (hW : UnitaryDirections W)
    (hp : 0 < historyWeight V 0 () k j) (hr : 0 < historyWeight W 0 () k j)
    (he : mixed V k j (n+L) = mixed W k j (n+L)) :
    historyWeight V k j n ζ = historyWeight W k j n ζ ∧
    (0 < historyWeight V k j n ζ →
      mixed V (k+n) (appendWord j n ζ) L = mixed W (k+n) (appendWord j n ζ) L) := by
  have hw : historyWeight V k j n ζ = historyWeight W k j n ζ := by
    apply Complex.ofReal_injective
    rw [← block_trace V hV k j n ζ L hp, he, block_trace W hW k j n ζ L hr]
  refine ⟨hw, fun hq => ?_⟩
  have hq' : 0 < historyWeight W k j n ζ := hw ▸ hq
  have ha := child_marginal V hV k j n ζ L hp hq
  rw [he] at ha
  exact ha.symm.trans (child_marginal W hW k j n ζ L hr hq')

theorem terminal_weight (hp : 0 < historyWeight V 0 () k j) (η : Word L) :
    read k j L (mixed V k j L) η η = (historyWeight V k j L η : ℂ) := by
  have t := path_probability V hV k j L η 0 hp
  change (∑ ξ : Unit, read k j L (mixed V k j L) η η) = _ at t
  simpa only [Fintype.sum_unique] using t

/-- In matched Pauli coordinates the mixed marginal is exactly the
finite path law. This only determines the diagonal of the coherent record. -/
theorem read_law (hp : 0 < historyWeight V 0 () k j) :
    read k j L (mixed V k j L) =
      Matrix.diagonal (fun η => (historyWeight V k j L η : ℂ)) := by
  ext η ξ : 1
  by_cases e : η = ξ
  · subst ξ
    rw [Matrix.diagonal_apply_eq,terminal_weight V hV k j L hp]
  · rw [read_mixed,Matrix.diagonal_apply_ne _ e,Matrix.diagonal_apply_ne _ e]

theorem same_iff (W : ParentDirections) (hW : UnitaryDirections W)
    (hp : 0 < historyWeight V 0 () k j) (hr : 0 < historyWeight W 0 () k j) :
    mixed V k j L = mixed W k j L ↔
      ∀ η : Word L, historyWeight V k j L η = historyWeight W k j L η := by
  constructor
  · intro he η
    apply Complex.ofReal_injective
    rw [← terminal_weight V hV k j L hp, he, terminal_weight W hW k j L hr]
  · intro he
    rw [← reassemble V k j L, ← reassemble W k j L, read_law V hV k j L hp,
      read_law W hW k j L hr]
    simp only [he]

#print axioms same_iff
#print axioms equal_predictions
#print axioms child_marginal
#print axioms path_probability

end
end PalomarChallenge.MixedReadout
