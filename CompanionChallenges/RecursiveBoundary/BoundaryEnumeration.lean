module
public import Solution.WindowRigidity
public import Mathlib.Topology.Instances.Matrix
@[expose] public section
/-! # Which boundary windows occur?
The family is defined in OAQF 058365e.
The last-symbol classification concerns the submitted spatial-swap family.
The trace exclusion uses positive curvature at every parent, independently
of the choice of that family. The set includes zero-weight branch labels. -/
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open PalomarChallenge.GaugeStatements
open scoped Matrix
namespace BoundaryEnumeration
noncomputable section
set_option maxHeartbeats 420000
set_option autoImplicit false
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Received windows at all labelled nonempty histories, including branches
of zero probability. A fixed Pauli coordinate convention is used throughout. -/
def received (V : ParentDirections) : Set WindowOperator :=
  {X | ∃ (k : ℕ) (j : Word k) (μ : Fin 4), X = childWindow V k j μ}

/-- The exact image for any one parameter in the submitted construction. -/
theorem release_image (p : ArcFamily.Arc) :
    received (ArcFamily.parent p) =
      Set.range (childWindow (ArcFamily.parent p) 0 ()) := by
  ext X
  constructor
  · rintro ⟨k,j,μ,rfl⟩
    exact ⟨μ,rfl⟩
  · rintro ⟨μ,rfl⟩
    exact ⟨0,(),μ,rfl⟩

def traceSquare (X : WindowOperator) : ℂ := star (Matrix.trace X) * Matrix.trace X

theorem trace_of_exchange {X : WindowOperator} {R : ℝ}
    (hx : Necessity.SpatialExchange X R) : traceSquare X = 0 ∨ traceSquare X = 4 := by
  obtain ⟨x,y,z,_,_,_,hxy,_,_,p,q,b,c,hp,_,_,_,h,hq,_⟩ := hx
  have htrace : Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
    simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] using
      markedPauliCoordinates_pairing (1 : WindowOperator) X
  unfold traceSquare
  rw [← htrace,h]
  simp only [Matrix.trace_add, Matrix.trace_single_eq_same, Matrix.trace_single_eq_of_ne _ _ _ hxy,
    Matrix.trace_single_eq_of_ne _ _ _ hxy.symm, add_zero]
  rcases hq with hq | hq
  · right
    rw [hq,star_add,add_mul,mul_add,hp]
    ring
  · left
    simp [hq]

theorem trace_child (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :
    traceSquare (childWindow V k j μ) = traceSquare (V k j) := by
  unfold traceSquare childWindow
  rw [Matrix.trace_mul_cycle, (windowLeft_unitary μ).1, Matrix.one_mul]

/-- The scalar and the spatial axis permutation can vary across histories. -/
theorem spectrum_of_traces (V : ParentDirections) (h : ∀ k j, ∃ R, Necessity.SpatialExchange (V k j) R) {X : WindowOperator} (hx : X ∈ received V) :
    traceSquare X = 0 ∨ traceSquare X = 4 := by
  obtain ⟨k,j,μ,rfl⟩ := hx
  rw [trace_child]
  obtain ⟨R,hR⟩ := h k j
  exact trace_of_exchange hR

theorem trace_closed : IsClosed {X : WindowOperator | traceSquare X = 0 ∨ traceSquare X = 4} := by
  have ht : Continuous (fun X : WindowOperator => Matrix.trace X) := continuous_id.matrix_trace
  have hc : Continuous traceSquare := ht.star.mul ht
  exact (isClosed_eq hc (continuous_const (y := (0 : ℂ)))).union
    (isClosed_eq hc (continuous_const (y := (4 : ℂ))))

/-- A unitary with trace 2+2i, in the basis of matrix units. -/
def omitted : WindowOperator :=
  Matrix.diagonal (fun a : WindowIndex => if a.1 = 0 then (1 : ℂ) else Complex.I)

theorem omitted_unitary : IsMatrixUnitary omitted := by
  constructor <;> simp only [omitted, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one] <;> congr 1 <;> funext a <;>
    simp only [Pi.star_apply] <;> split <;> norm_num [Complex.star_def]

theorem omitted_trace : traceSquare omitted = 8 := by
  have e : Matrix.trace omitted = 2 + 2 * Complex.I := by
    simp [omitted,Matrix.trace_diagonal,WindowIndex,Fintype.sum_prod_type,Fin.sum_univ_two]
    ring
  unfold traceSquare
  rw [e]
  norm_num [Complex.star_def]
  linear_combination -4 * Complex.I_sq

/-- Even after including the initial identity, an entire open neighborhood
of a unitary is missed in the matrix topology. -/
theorem misses_unitary (V : ParentDirections) (h : ∀ k j, ∃ R, Necessity.SpatialExchange (V k j) R) :
    IsMatrixUnitary omitted ∧ omitted ∉ closure (insert 1 (received V)) := by
  refine ⟨omitted_unitary, ?_⟩
  have h : closure (received V) ⊆ {X | traceSquare X = 0 ∨ traceSquare X = 4} :=
    closure_minimal (fun _ hx => spectrum_of_traces V h hx) trace_closed
  rw [← Set.singleton_union, closure_union, isClosed_singleton.closure_eq]
  rintro (e|e)
  · change omitted = 1 at e
    have ht := omitted_trace
    rw [e] at ht
    norm_num [traceSquare,Matrix.trace_one,WindowIndex] at ht
  · have ht := h e
    norm_num [Set.mem_ofPred_eq,omitted_trace] at ht
#print axioms release_image
#print axioms spectrum_of_traces
#print axioms misses_unitary

open OccurrenceAndSharedRoot.ConditionalObstruction
open Necessity.PhaseCalculation

/-- Three entries distinguish the four conjugates even at the endpoint R=4. -/
def readings (X : WindowOperator) : ℝ × ℝ × ℝ :=
  let M := markedPauliCoordinates X
  ((M 0 0).re, (M 1 2).re, (M 0 3).im)

def table (p : ArcFamily.Arc) : Fin 4 → ℝ × ℝ × ℝ :=
  ![(1,1,0),(0,0,-1),(0,0,p.A),(1,-p.A,0)]

theorem four_readings (p : ArcFamily.Arc) (μ : Fin 4) :
    readings (childWindow (ArcFamily.parent p) 0 () μ) = table p μ := by
  unfold readings childWindow
  rw [child_matrix, parent_pauli]
  fin_cases μ <;>
    norm_num [child, table, swap, ArcFamily.phase, BoundaryV2.leftPauliInPauliBasis,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_four, Matrix.one_apply,
      Complex.star_def]

theorem release_distinct (p : ArcFamily.Arc) :
    Function.Injective (childWindow (ArcFamily.parent p) 0 ()) := by
  intro a b h
  have e := congrArg readings h
  rw [four_readings, four_readings] at e
  have ha := p.ha
  fin_cases a <;> fin_cases b
  all_goals try rfl
  all_goals norm_num [table] at e
  all_goals linarith

theorem release_four (p : ArcFamily.Arc) : (received (ArcFamily.parent p)).ncard = 4 := by
  rw [release_image, Set.ncard_range_of_injective (release_distinct p)]
  simp
#print axioms release_four

/-- The fixed-curvature witness uses the same action for any two occurrences
of the same last symbol, independent of grade. -/
theorem last_symbol (p : ArcFamily.Arc) (k m : ℕ) (j : Word k) (l : Word m)
    (a b : Fin 4) :
    childWindow (ArcFamily.parent p) k j a = childWindow (ArcFamily.parent p) m l b ↔ a = b := by
  change childWindow (ArcFamily.parent p) 0 () a = childWindow (ArcFamily.parent p) 0 () b ↔ _
  exact (release_distinct p).eq_iff
#print axioms last_symbol
/-- Positive scalar at the empty continuation of each parent, possibly
varying with the word. No constant-scalar or constant-parent assumption. -/
theorem positive_not_dense (V : ParentDirections) (g : EventRepresentation)
    (hv : UnitaryDirections V) (hg : RealizesGeometry V g) (hf : FieldIdentity V g)
    (hp : ∀ k j, ∃ R : ℝ, 0 < R ∧ leafScalar g k j 0 () = R) :
    IsMatrixUnitary omitted ∧ omitted ∉ closure (insert 1 (received V)) := by
  apply misses_unitary
  intro k j
  obtain ⟨R,hp,hr⟩ := hp k j
  have hm := Necessity.positive_parent V hv g hg hf k j R hp hr
  exact ⟨R,hm.2.2.1⟩
#print axioms positive_not_dense

open scoped Kronecker

/-- For the submitted family both partial traces of a two-window block
recover the corresponding factor, up to multiplication by two. -/
abbrev branch (p : ArcFamily.Arc) := childWindow (ArcFamily.parent p) 0 ()

theorem branch_trace (p : ArcFamily.Arc) (a : Fin 4) : Matrix.trace (branch p a) = 2 := by
  unfold branch childWindow
  rw [Matrix.trace_mul_cycle, (windowLeft_unitary a).1, Matrix.one_mul]
  have h (X : WindowOperator) : Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
    simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] using
      markedPauliCoordinates_pairing (1 : WindowOperator) X
  rw [← h, parent_pauli]
  norm_num [swap, Matrix.trace, Fin.sum_univ_four]

def pairBlock (p : ArcFamily.Arc) (ab : Fin 4 × Fin 4) :=
  (branch p ab.1)ᴴ ⊗ₖ branch p ab.2

theorem pair_injective (p : ArcFamily.Arc) : Function.Injective (pairBlock p) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change (branch p a)ᴴ ⊗ₖ branch p b = (branch p c)ᴴ ⊗ₖ branch p d at h
  apply Prod.ext
  · apply release_distinct p
    change branch p a = branch p c
    apply Matrix.conjTranspose_injective
    ext i j
    have e := congrArg (fun M : Operator (WindowIndex × WindowIndex) =>
      ∑ l : WindowIndex, M (i,l) (j,l)) h
    simp only [Matrix.kroneckerMap_apply, ← Finset.mul_sum] at e
    change ((branch p a)ᴴ i j) * Matrix.trace (branch p b) =
      ((branch p c)ᴴ i j) * Matrix.trace (branch p d) at e
    rw [branch_trace, branch_trace] at e
    exact mul_right_cancel₀ (by norm_num : (2:ℂ) ≠ 0) e
  · apply release_distinct p
    change branch p b = branch p d
    ext i j
    have e := congrArg (fun M : Operator (WindowIndex × WindowIndex) =>
      ∑ l : WindowIndex, M (l,i) (l,j)) h
    simp only [Matrix.kroneckerMap_apply, ← Finset.sum_mul] at e
    change Matrix.trace ((branch p a)ᴴ) * branch p b i j =
      Matrix.trace ((branch p c)ᴴ) * branch p d i j at e
    rw [Matrix.trace_conjTranspose, Matrix.trace_conjTranspose, branch_trace, branch_trace] at e
    exact mul_left_cancel₀ (by norm_num : star (2:ℂ) ≠ 0) e

theorem sixteen_blocks (p : ArcFamily.Arc) : (Set.range (pairBlock p)).ncard = 16 := by
  rw [Set.ncard_range_of_injective (pair_injective p)]
  simp
#print axioms sixteen_blocks
end
end BoundaryEnumeration
