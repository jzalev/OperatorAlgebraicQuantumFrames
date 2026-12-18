module
public import Solution.RecordGeometry
@[expose] public section

/-!
# Scalar tests and the quotient of histories

The real-valued tests below require only the comparison matrices and the
ordered record, without a position table or a measure on events. Their
common equality relation is the coarsest partition retaining all these
tests. This choice of tests specifies the scope of the universal property.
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

/-- Pull the scalar test back by the inverse frame comparison and evaluate
it at each successive definite branch. -/
def pathTest (T : Transports) :
    (n k : ℕ) → Word k → Word n → Test → ℝ
  | 0, _, _, _, _ => 0
  | n+1, k, j, η, f =>
    let (μ,ξ) := splitFirst n η
    f μ + pathTest T n (k+1) (j,μ) ξ (((T k j μ)⁻¹)ᵀ *ᵥ f)

/-- No position is used in the construction of this family of scalar tests. -/
def Readout (T : Transports) (n k : ℕ) (j : Word k) (X : EventQuery n) : Prop :=
  ∀ η f, response (X η) f = pathTest T n k j η f

private theorem response_step (μ : Fin 4) (B : EventMatrix) (v : EventPoint) (f : Test) :
    response (Pi.single μ 1 + B *ᵥ v) f = f μ + response v (Bᵀ *ᵥ f) := by
  change dotProduct (Pi.single μ 1 + B *ᵥ v) f = f μ + dotProduct v (Bᵀ *ᵥ f)
  rw [add_dotProduct, single_one_dotProduct, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm (B *ᵥ v) f]

theorem rooted_readout (T : Transports) (n k : ℕ) (j : Word k) :
    Readout T n k j (rootedEventPosition T n k j) := by
  induction n generalizing k with
  | zero =>
    intro η f
    change dotProduct (0 : EventPoint) f = 0
    simp [dotProduct]
  | succ n ih =>
    intro η f
    rw [← firstWord_splitFirst n η]
    simp only [rootedEventPosition, pathTest, splitFirst_firstWord, response_step]
    exact congrArg (fun r : ℝ => f (splitFirst n η).1 + r)
      (ih (k+1) (j,(splitFirst n η).1) (splitFirst n η).2
        (((T k j (splitFirst n η).1)⁻¹)ᵀ *ᵥ f))

/-- The coordinates representing all scalar tests exist and are unique. -/
theorem readout_exists_unique (T : Transports) (n k : ℕ) (j : Word k) :
    ∃! X : EventQuery n, Readout T n k j X := by
  refine ⟨rootedEventPosition T n k j, rooted_readout T n k j, ?_⟩
  intro Y hY
  funext η
  exact response_separates fun f =>
    (hY η f).trans (rooted_readout T n k j η f).symm

theorem calibrated_readout {V : ParentDirections} {g : EventRepresentation}
    (hg : RealizesGeometry V g) (hc : Calibrated g) (n k : ℕ) (j : Word k) :
    Readout g.transport n k j (g.events k j n) := by
  intro η f
  rw [forced_positions hg hc n k j η]
  exact rooted_readout _ _ _ _ η f

/-- The point is the list of responses to the four outcome indicators. -/
def testPoint (T : Transports) (n k : ℕ) (j : Word k) : EventQuery n :=
  fun η α => pathTest T n k j η (Pi.single α 1)

variable {T : Transports} {n k : ℕ} {j : Word k} {X : EventQuery n}

theorem testPoint_eq (h : Readout T n k j X) : testPoint T n k j = X := by
  funext η α
  exact (h η (Pi.single α 1)).symm.trans (response_indicator (X η) α)

theorem same_event_iff (h : Readout T n k j X) (η ξ : Word n) :
    X η = X ξ ↔ ∀ f : Test, pathTest T n k j η f = pathTest T n k j ξ f := by
  constructor
  · intro equal f
    rw [← h η f, ← h ξ f, equal]
  · intro htest
    exact response_separates fun f => (h η f).trans ((htest f).trans (h ξ f).symm)

/-- Every other coding retaining the tests admits exactly one map on its
attained values that recovers the event query. This permits refinements
of the partition and rules out all further identifications. -/
theorem quotient_universal (h : Readout T n k j X) {Y : Type} (q : Word n → Y)
    (retains : ∀ f : Test, ∃ b : Y → ℝ, ∀ η, b (q η) = pathTest T n k j η f) :
    ∃! d : Set.range q → EventPoint, ∀ η, d ⟨q η, η, rfl⟩ = X η := by
  let d : Set.range q → EventPoint :=
    fun y α => (retains (Pi.single α 1)).choose y.val
  have hd : ∀ η, d ⟨q η, η, rfl⟩ = X η := by
    intro η
    funext α
    exact ((retains (Pi.single α 1)).choose_spec η).trans
      (congrFun (congrFun (testPoint_eq h) η) α)
  refine ⟨d, hd, ?_⟩
  intro d' hd'
  funext y
  rcases y with ⟨_,η,rfl⟩
  exact (hd' η).trans (hd η).symm

/-- Once an alternative coding also identifies every indistinguishable pair,
its fibres are exactly the same, regardless of the names of its outputs. -/
theorem quotient_exact (h : Readout T n k j X) {Y : Type} (q : Word n → Y)
    (retains : ∀ f : Test, ∃ b : Y → ℝ, ∀ η, b (q η) = pathTest T n k j η f)
    (minimal : ∀ η ξ, (∀ f : Test, pathTest T n k j η f = pathTest T n k j ξ f) →
      q η = q ξ) (η ξ : Word n) : q η = q ξ ↔ X η = X ξ := by
  rw [same_event_iff h]
  constructor
  · intro e f
    obtain ⟨b,hb⟩ := retains f
    rw [← hb η, ← hb ξ, e]
  · exact minimal η ξ

open scoped Classical in
/-- Canonical event selection, formulated entirely in terms of the scalar tests. -/
theorem projector_from_tests (T : Transports) (n k : ℕ) (j : Word k) (M : Set EventPoint) :
    ∃! P : Operator (Word n), ∀ η, P * E η η =
      if testPoint T n k j η ∈ M then E η η else 0 := by
  let X := testPoint T n k j
  have h := (event_projector n X M).2
  exact ⟨eventProjection n X M, (h _).mpr rfl, fun P hP => (h P).mp hP⟩

/-- The original trace on every region is the pushforward along the point
reconstructed by tests. No division by a zero-probability fibre is used. -/
theorem pushforward_from_tests (h : Readout T n k j X) (m : ℕ)
    (ρ : Operator (Word n × Copies SourceIndex m)) (o : Word n → ℂ)
    (M : Set EventPoint) :
    eventNumerator n m ρ X o M = eventPushforward n (testPoint T n k j)
      (fun η => Matrix.trace (ρ * recordLift n m (E η η)) * o η) M := by
  rw [testPoint_eq h]
  exact event_pushforward n m ρ X o M

end
end PalomarChallenge.Part9Draft.RecordGeometry
