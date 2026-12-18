module
public import Solution.EventQuotient
@[expose] public section

/-!
# Integrating definite edge evaluations

An edge at a prefix is tested by pulling a scalar test back to that prefix.
The test equation involves only the last edge and a comparison computed
from transports. It determines an entire path table, with the origin fixed.
-/

namespace PalomarChallenge.Part9Draft.RecordGeometry
open Part8Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Comparison from a prefix back to the observing frame, before any positions. -/
def alignment (T : Transports) :
    (n k : ℕ) → Word k → Word n → EventMatrix
  | 0, _, _, _ => 1
  | n+1, k, j, η =>
    let (μ,ξ) := splitFirst n η
    (T k j μ)⁻¹ * alignment T n (k+1) (j,μ) ξ

theorem basis_from_alignment (T : Transports) (ι : Tangents)
    (n k : ℕ) (j : Word k) (η : Word n) :
    eventBasis (rootedRepresentation T ι) k j n η = alignment T n k j η := by
  induction n generalizing k with
  | zero => cases η; exact rooted_basis_origin T ι k j
  | succ n ih =>
    rw [← firstWord_splitFirst n η, rooted_basis_first, ih]
    simp only [alignment, splitFirst_firstWord]

abbrev Table := (n : ℕ) → EventQuery n

def EdgeLaw (T : Transports) (k : ℕ) (j : Word k) (X : Table) : Prop :=
  X 0 () = 0 ∧ ∀ n (η : Word n) (μ : Fin 4) (f : Test),
    response (X (n+1) (η,μ) - X n η) f = ((alignment T n k j η)ᵀ *ᵥ f) μ

theorem edge_law (T : Transports) (k : ℕ) (j : Word k) :
    EdgeLaw T k j (fun n => rootedEventPosition T n k j) := by
  refine ⟨rfl, ?_⟩
  intro n η μ f
  have col : rootedEventPosition T (n+1) k j (η,μ) - rootedEventPosition T n k j η =
      fun α => alignment T n k j η α μ := by
    funext α
    exact congrArg (fun B : EventMatrix => B α μ)
      (basis_from_alignment T (fun _ _ => 0) n k j η)
  rw [col]; rfl

theorem integral_unique {T : Transports} {k : ℕ} {j : Word k} {X Y : Table}
    (hx : EdgeLaw T k j X) (hy : EdgeLaw T k j Y) : X = Y := by
  funext n
  induction n with
  | zero =>
    funext η
    cases η
    exact hx.1.trans hy.1.symm
  | succ n ih =>
    funext η
    rcases η with ⟨ξ,μ⟩
    have he : X (n+1) (ξ,μ) - X n ξ = Y (n+1) (ξ,μ) - Y n ξ :=
      response_separates fun f => (hx.2 n ξ μ f).trans (hy.2 n ξ μ f).symm
    rw [ih] at he
    have hsum := congrArg (fun v : EventPoint => v + Y n ξ) he
    simpa only [sub_add_cancel] using hsum

theorem integral_exists_unique (T : Transports) (k : ℕ) (j : Word k) :
    ∃! X : Table, EdgeLaw T k j X :=
  ⟨fun n => rootedEventPosition T n k j, edge_law T k j,
    fun _ h => integral_unique h (edge_law T k j)⟩

/-- The local edge condition and the scalar test formulation agree. -/
theorem edge_iff_tests (T : Transports) (k : ℕ) (j : Word k) (X : Table) :
    EdgeLaw T k j X ↔ ∀ n, Readout T n k j (X n) := by
  constructor
  · intro h n
    have e : X = fun n => rootedEventPosition T n k j :=
      integral_unique h (edge_law T k j)
    rw [e]
    exact rooted_readout T n k j
  · intro h
    have e : X = fun n => rootedEventPosition T n k j := by
      funext n
      exact (testPoint_eq (h n)).symm.trans (testPoint_eq (rooted_readout T n k j))
    rw [e]
    exact edge_law T k j

/-- Within G025–G026, one-step calibration is necessary and sufficient
for the full edge condition. Only the ordered transport is used. -/
theorem calibration_iff_edges {V : ParentDirections} {g : EventRepresentation}
    (hg : RealizesGeometry V g) :
    Calibrated g ↔ ∀ k j, EdgeLaw g.transport k j (g.events k j) := by
  constructor
  · intro hc k j
    exact (edge_iff_tests _ _ _ _).mpr fun n => calibrated_readout hg hc n k j
  · intro h
    apply (calibrated_iff g).mpr
    intro k j μ
    apply response_separates
    intro f
    have he := (h k j).2 0 () μ f
    rw [hg.origin, sub_zero, show alignment g.transport 0 k j () = 1 from rfl,
      Matrix.transpose_one, Matrix.one_mulVec] at he
    exact he.trans (response_unit μ f).symm

end
end PalomarChallenge.Part9Draft.RecordGeometry
