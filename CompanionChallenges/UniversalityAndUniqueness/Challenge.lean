module
public import Assembly
public import CompanionChallenges.CosmologicalConstant.LambdaKProof
public import Cut
public import LocalFrame
public import PassivePerspective
public import PrefixView
public import Solution
public import Solution.Arrival
public import Solution.OrbitUniqueness
public import Solution.RecordDetermination
public import Solution.ResidualSpan
public import Solution.TransitionLift
public import TemporalSection
@[expose] public section
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix BigOperators ComplexOrder InnerProductSpace Kronecker
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option linter.unusedVariables false
section
open scoped Classical
/-!
# Universality and uniqueness of algebraic constructions for unified models arising from quantum-state transitions

Companion to Operator Algebraic Quantum Frames, Palomar registration PALOMAR-2026-12-23-000035.
The original results below come from revision 960096871e589aa2a0d13309dfb74c1b2f01fb5b.
Removing the prefix Earlier from a name gives its declaration in that revision.
The corresponding proofs are collected in Solution/PriorResults.lean.

The first question concerns arbitrary response histories. Which descriptions represent the same
updates? The second concerns the joint recording of each update. What particle sectors, geometry
and field predictions must agree across all realizations of that recording?

Read representation_chain first. The main theorem recording_uniqueness quantifies over a state
history f and a recording family W. RecordingDomain specifies which W it covers. The common
output is fixed before the candidate equations or any of their solutions are introduced.
-/

/-! ## Earlier results on histories, transitions and linear representations -/

/-- All continuation answers fix the transition and readout maps on the canonical states. -/
theorem Earlier.PalomarChallenge.ResponseHistory.canonical_unique.{u, v} : ∀ {I : Type u} {O : Type v} (f : List I → O), ∃! M :
    ResponseHistory.Machine I O (ResponseHistory.State f), (∀ (j : List I), M.read (ResponseHistory.point f j) = f j) ∧ ∀ (j : List I) (μ : I), M.step
    (ResponseHistory.point f j) μ = ResponseHistory.point f (j ++ [μ]) := by sorry
/-- The quotient by equal continuation responses admits a unique machine preserving both readings and transitions. -/
theorem Earlier.PalomarChallenge.ResponseHistory.Machine.quotient_forced.{u, v, w} : ∀ {I : Type u} {O : Type v} {S : Type w} (M :
    ResponseHistory.Machine I O S), ∃! N : ResponseHistory.Machine I O M.Visible, (∀ (s : S), N.read (M.project s) = M.read s) ∧ ∀ (s : S) (μ : I),
    N.step (M.project s) μ = M.project (M.step s μ) := by sorry
/-- A reachable separated realization of a given answer function admits a unique relabelling onto its canonical machine. -/
theorem Earlier.PalomarChallenge.ResponseHistory.Machine.canonical_relabelling.{u, v, w} : ∀ {I : Type u} {O : Type v} {S : Type w} (M :
    ResponseHistory.Machine I O S) {r : S} {f : List I → O}, M.Reachable r → M.Separated → M.answer r = f → ∃! e : S ≃ ResponseHistory.State f,
    M.Relabels (ResponseHistory.canonical f) r (ResponseHistory.point f []) e := by sorry
/-- Reachable separated machines have identical root responses exactly when a unique relabelling relates them. -/
theorem Earlier.PalomarChallenge.ResponseHistory.Machine.minimal_iff.{u, v, w, w'} : ∀ {I : Type u} {O : Type v} {S : Type w} {T : Type w'} (M :
    ResponseHistory.Machine I O S) (N : ResponseHistory.Machine I O T) {r : S} {q : T}, M.Reachable r → M.Separated → N.Reachable q → N.Separated →
    (M.answer r = N.answer q ↔ ∃! e : S ≃ T, M.Relabels N r q e) := by sorry
/-- Every response law has a reachable separated realization, unique among such realizations up to a unique relabelling. -/
theorem Earlier.PalomarChallenge.ResponseHistory.representation.{u, v, w} : ∀ {I : Type u} {O : Type v} {S : Type w} (f : List I → O),
    (ResponseHistory.canonical f).answer (ResponseHistory.point f []) = f ∧ (ResponseHistory.canonical f).Reachable (ResponseHistory.point f []) ∧
    (ResponseHistory.canonical f).Separated ∧ ∀ (M : ResponseHistory.Machine I O S) (r : S), M.Reachable r → M.Separated → (M.answer r = f ↔ ∃! e : S
    ≃ ResponseHistory.State f, M.Relabels (ResponseHistory.canonical f) r (ResponseHistory.point f []) e) := by sorry
/-- Unique updates along every finite history are equivalent to preserving the retained state equivalence at each step. -/
theorem Earlier.PalomarChallenge.ResponseHistory.Machine.arbitrary_history_iff.{u, v, w, u_1} : ∀ {I : Type u} {O : Type v} {S : Type w} {A : Type
    u_1} (M : ResponseHistory.Machine I O S) (π : S → A), (∀ (s : S) (j : List I), ∃! b : A, M.Possible π (π s) j b) ↔ ∀ (μ : I) (s t : S), π s = π t
    → π (M.step s μ) = π (M.step t μ) := by sorry
/-- Reachable observable linear presentations agree on every response exactly when they admit a unique isomorphism. -/
theorem Earlier.PalomarChallenge.ResponseHistory.ResidualSpan.Presentation.minimal_iff.{u, v, w} : ∀ {I : Type u} {V : Type v} {W : Type w}
    [AddCommGroup V] [_root_.Module ℂ V] [AddCommGroup W] [_root_.Module ℂ W] (M : ResponseHistory.ResidualSpan.Presentation I V) (N :
    ResponseHistory.ResidualSpan.Presentation I W), M.Reachable → M.Observable → N.Reachable → N.Observable → (M.table M.initial = N.table N.initial ↔
    ∃! e : V ≃ₗ[ℂ] W, M.Isomorphism N e) := by sorry
/-- Any assignment of formal outputs to labels extends uniquely to a complex linear map. -/
theorem Earlier.PalomarChallenge.TransitionLift.unique_lift : ∀ {S T : Type} (K : S → TransitionLift.Formal T), ∃! L : TransitionLift.Formal S →ₗ[ℂ]
    TransitionLift.Formal T, ∀ (s : S), L (TransitionLift.label s) = K s := by sorry
/-- Every deterministic transition on a finite label set has a unique matrix acting on the label basis. -/
theorem Earlier.PalomarChallenge.TransitionLift.unique_state_matrix : ∀ {S : Type} [Fintype S] [DecidableEq S] (step : S → S), ∃! M : Operator S, ∀ (s
    : S), M *ᵥ Pi.single s 1 = Pi.single (step s) 1 := by sorry
/-- A response assignment extends linearly exactly when it preserves all linear relations among encoded inputs. -/
theorem Earlier.PalomarChallenge.TransitionLift.relations_iff_linear : ∀ {S ι : Type} (X Y : S → Operator ι), TransitionLift.PreservesRelations X Y ↔
    ∃ (L : Operator ι →ₗ[ℂ] Operator ι), ∀ (s : S), L (X s) = Y s := by sorry
/-- An expansion in the original transition units exists exactly when the responses preserve all linear relations. -/
theorem Earlier.PalomarChallenge.TransitionLift.transition_units_iff : ∀ {S ι : Type} (X Y : S → Operator ι) [Fintype ι] [DecidableEq ι], (∃ (D :
    Superoperator ι), ∀ (s : S), act (∑ α : ι × ι, ∑ β : ι × ι, D α β • BoundaryV2.T α β) (X s) = Y s) ↔ TransitionLift.PreservesRelations X Y := by
    sorry
/-- A unique superoperator exists exactly when the inputs span the matrix space and the outputs preserve their linear relations. -/
theorem Earlier.PalomarChallenge.TransitionLift.unique_superoperator_iff : ∀ {S ι : Type} (X Y : S → Operator ι) [Fintype ι], (∃! D : Superoperator ι,
    ∀ (s : S), act D (X s) = Y s) ↔ TransitionLift.PreservesRelations X Y ∧ Submodule.span ℂ (Set.range X) = ⊤ := by sorry
/-- One family of superoperators implements every finite word exactly when each letter preserves the encoding relations. -/
theorem Earlier.PalomarChallenge.TransitionLift.history_superoperator_iff : ∀ {S A ι : Type} [Fintype ι] (X : S → Operator ι) [DecidableEq ι] (step :
    A → S → S), (∃ (D : A → Superoperator ι), ∀ (w : List A) (s : S), act (TransitionLift.product D w) (X s) = X (TransitionLift.run step w s)) ↔ ∀ (a
    : A), TransitionLift.PreservesRelations X (X ∘ step a) := by sorry
/-- Every finite deterministic update admits an involutive unitary extension retaining the old label. -/
theorem Earlier.PalomarChallenge.TransitionLift.reversible_completion : ∀ {S : Type} [Fintype S] [DecidableEq S] (f : S → S), ∃ (M : Operator (S ×
    Option S)), IsMatrixUnitary M ∧ M * M = 1 ∧ ∀ (s : S), M *ᵥ Pi.single (s, none) 1 = Pi.single (s, some (f s)) 1 := by sorry
/-- Each input induces a unique linear update on formal combinations of the canonical continuation states. -/
theorem Earlier.PalomarChallenge.TransitionLift.canonical_formal_update : ∀ {A O : Type} (f : List A → O) (a : A), ∃! L : TransitionLift.Formal
    (ResponseHistory.State f) →ₗ[ℂ] TransitionLift.Formal (ResponseHistory.State f), ∀ (j : List A), L (TransitionLift.label (ResponseHistory.point f
    j)) = TransitionLift.label (ResponseHistory.point f (j ++ [a])) := by sorry

/-! ## Earlier results on the four children and the boundary window -/

/-- A complete resolution of a scalar corner identifies the complex star algebra with a full matrix algebra. -/
def Earlier.PalomarChallenge.CornerAlgebra.Resolution.coordinates.{u_1, u_2} : {A : Type u_1} → [Ring A] → [StarRing A] → [Algebra ℂ A] → {P : A} → {ι
    : Type u_2} → [Fintype ι] → CornerAlgebra.Resolution P ι → [StarModule ℂ A] → A ≃⋆ₐ[ℂ] Matrix ι ι ℂ :=
    @_root_.PalomarChallenge.CornerAlgebra.Resolution.coordinates.{u_1, u_2}
/-- On a generated space the basis-line and common-line tests force a unique representation of all inherited operators. -/
theorem Earlier.BoundaryV2.InheritedAction.unique_representation.{u_1, u_2} : ∀ {H : Type u_1} {ι : Type u_2} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Submodule ℂ H} [FiniteDimensional ℂ ↥S] {V : H ≃ₗᵢ[ℂ] H} [Fintype ι] (b : OrthonormalBasis ι ℂ ↥S),
    BoundaryV2.InheritedAction.Generated S V → (∀ (i : ι), BoundaryV2.InheritedAction.Available V (BoundaryV2.InheritedAction.line b i)) →
    BoundaryV2.InheritedAction.Available V (BoundaryV2.InheritedAction.common b) → ∃! ρ : (↥S →L[ℂ] ↥S) →⋆ₐ[ℂ] H →L[ℂ] H, ∀ (A : ↥S →L[ℂ] ↥S),
    BoundaryV2.InheritedAction.Carries ρ V A := by sorry
/-- For total labelled orbits in complete spaces, all word overlaps characterize a unique isometry matching seeds and gates. -/
theorem Earlier.BoundaryV2.OrbitUniqueness.labelled_uniqueness.{u_1, u_2, u_3, u_4} : ∀ {H : Type u_1} {K : Type u_2} {α : Type u_3} {ι : Type u_4}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] {V : α → H ≃ₗᵢ[ℂ] H} {W : α → K ≃ₗᵢ[ℂ] K} {v : ι →
    H} {w : ι → K} [CompleteSpace H] [CompleteSpace K], BoundaryV2.OrbitUniqueness.Total (BoundaryV2.OrbitUniqueness.words V v) →
    BoundaryV2.OrbitUniqueness.Total (BoundaryV2.OrbitUniqueness.words W w) → ((∀ (s t : List α) (i j : ι), ⟪BoundaryV2.OrbitUniqueness.run V v s i,
    BoundaryV2.OrbitUniqueness.run V v t j⟫_ℂ = ⟪BoundaryV2.OrbitUniqueness.run W w s i, BoundaryV2.OrbitUniqueness.run W w t j⟫_ℂ) ↔ ∃! U : H ≃ₗᵢ[ℂ]
    K, BoundaryV2.OrbitUniqueness.MatchesGates V W v w U) := by sorry
/-- Matching elementary transitions to labelled matrix units uniquely determines the representation of the resolved algebra. -/
theorem Earlier.PalomarChallenge.WindowExhaustion.representation_unique.{u_1, u_2} : ∀ {A : Type u_1} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule
    ℂ A] {P : A} {ι : Type u_2} [Fintype ι] (d : CornerAlgebra.Resolution P ι) (k : ℕ) (e : ι ≃ WindowExhaustion.Address k), ∃! F : A ≃⋆ₐ[ℂ]
    Superoperator (FrameIndex k), ∀ (i j : ι), F (d.E i j) = T (e i) (e j) := by sorry
/-- The four Pauli line projections sum to the identity. -/
theorem Earlier.BoundaryV2.pauliLine_sum : ∑ μ : Fin 4, BoundaryV2.pauliLine μ = 1 := by sorry
/-- Every complete disjoint rank-one resolution of the operator space on the generated plane has four children. -/
theorem Earlier.BoundaryV2.internal_child_count.{u_1, u_2} : ∀ {ι : Type u_1} {K : Type u_2} [NormedAddCommGroup K] [InnerProductSpace ℂ K] (ξ : K), ξ
    ≠ 0 → ∀ (W : K ≃ₗᵢ[ℂ] K), W ξ ∉ ℂ ∙ ξ → have plane := ℂ ∙ ξ ⊔ ℂ ∙ W ξ; ∀ (p : ι → Module.End ℂ (Module.End ℂ ↥plane)), (∀ (i : ι), Module.finrank
    ℂ ↥(LinearMap.range (p i)) = 1) → (∀ (i : ι), p i ∘ₗ p i = p i) → (∀ (i j : ι), i ≠ j → p i ∘ₗ p j = 0) → ⨆ (i : ι), LinearMap.range (p i) = ⊤ →
    Nat.card ι = 4 := by sorry
/-- A generated unitary gives a support advance exactly when it retains the basis questions and has nonzero innovation. -/
theorem Earlier.PalomarChallenge.AdmissionAudit.admitted_iff : ∀ {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Fintype ι] (S : Submodule ℂ H) [FiniteDimensional ℂ ↥S] (b : OrthonormalBasis ι ℂ ↥S) (V : H ≃ₗᵢ[ℂ] H), BoundaryV2.InheritedAction.Generated S V
    → ((∃ (r : RealizedAdvance S), r.direction = V) ↔ BoundaryV2.InheritedAction.RetainedQuestions b V ∧ innovation S V ≠ 0) := by sorry
/-- Induction from the initial line gives support dimension 2^k and operator dimension 4^k on every admitted chain. -/
theorem Earlier.PalomarChallenge.AdmissionAudit.every_admitted_chain : ∀ (I : Type) [Infinite I] (S : ℕ → FiniteSupport I) (r : (k : ℕ) →
    SupportAdvance (S k)), (S 0).space = initialSupport I → (∀ (k : ℕ), (S (k + 1)).space = forwardSupport (S k).space (r k).direction) → ∀ (k : ℕ),
    Module.finrank ℂ ↥(S k).space = 2 ^ k ∧ Module.finrank ℂ (Module.End ℂ ↥(S k).space) = 4 ^ k := by sorry
/-- Every unitary parent family admits an ambient window realization on each admitted support chain. -/
theorem Earlier.PalomarChallenge.AdmissionAudit.every_window : ∀ {I : Type} [Infinite I] (S : ℕ → FiniteSupport I) (r : (k : ℕ) → SupportAdvance (S
    k)), (S 0).space = initialSupport I → (∀ (k : ℕ), (S (k + 1)).space = forwardSupport (S k).space (r k).direction) → ∀ (V : ParentDirections),
    UnitaryDirections V → AmbientWindowRealization I S V := by sorry
/-- At each grade of an admitted chain one embedding accommodates every record unitary. -/
theorem Earlier.PalomarChallenge.AdmissionAudit.every_record : ∀ {I : Type} [Infinite I] (S : ℕ → FiniteSupport I) (r : (k : ℕ) → SupportAdvance (S
    k)), (S 0).space = initialSupport I → (∀ (k : ℕ), (S (k + 1)).space = forwardSupport (S k).space (r k).direction) →
    GaugeStatements.Matched.AllRecordUnitaries I S := by sorry
/-- On each admitted chain, complete data pass the response tests exactly when a unique unitary window family realizes them. -/
theorem Earlier.PalomarChallenge.AdmissionAudit.family_on_every_chain : ∀ {I : Type} [Infinite I] (S : ℕ → FiniteSupport I) (r : (k : ℕ) →
    SupportAdvance (S k)), (S 0).space = initialSupport I → (∀ (k : ℕ), (S (k + 1)).space = forwardSupport (S k).space (r k).direction) → ∀ {J : (k :
    ℕ) → Word k → Type} [(k : ℕ) → (j : Word k) → Fintype (J k j)] (X Y : (k : ℕ) → (j : Word k) → WindowExhaustion.Records k (J k j)), (∀ (k : ℕ) (j
    : Word k), WindowExhaustion.CompleteData (X k j)) → ((∀ (k : ℕ) (j : Word k), WindowExhaustion.SameResponses k (X k j) (Y k j)) ↔ ∃! V :
    ParentDirections, UnitaryDirections V ∧ (∀ (k : ℕ) (j : Word k), PalomarChallenge.liftWindow k (V k j) * X k j = Y k j) ∧ (∀ (k : ℕ) (j : Word k),
    IsMatrixUnitary (closedDilation (V k j)) ∧ ∀ (μ : Fin 4), dilationBlock (closedDilation (V k j)) μ 0 = recordedBlock (V k j) μ) ∧
    AmbientWindowRealization I S V) := by sorry
/-- On an admitted chain unitary comparisons preserving inherited units factor through a unique family of windows. -/
theorem Earlier.PalomarChallenge.AdmissionAudit.all_comparisons_iff : ∀ {I : Type} [Infinite I] (S : ℕ → FiniteSupport I) (r : (k : ℕ) →
    SupportAdvance (S k)), (S 0).space = initialSupport I → (∀ (k : ℕ), (S (k + 1)).space = forwardSupport (S k).space (r k).direction) → ∀ (M : (k :
    ℕ) → Word k → Superoperator (FrameIndex (k + 1))), (∀ (k : ℕ) (j : Word k), IsMatrixUnitary (M k j) ∧ WindowExhaustion.Preserves k (M k j)) ↔ ∃! V
    : ParentDirections, UnitaryDirections V ∧ (∀ (k : ℕ) (j : Word k), M k j = PalomarChallenge.liftWindow k (V k j)) ∧ AmbientWindowRealization I S V
    := by sorry
/-- Each aligned child of a unitary parent family equals the lift of its child window. -/
theorem Earlier.PalomarChallenge.alignedChild_eq_lift : ∀ (V : ParentDirections), UnitaryDirections V → ∀ (k : ℕ) (j : Word k) (μ : Fin 4),
    alignedChild V k j μ = PalomarChallenge.liftWindow k (childWindow V k j μ) := by sorry

/-! ## Earlier results on ordered reconstruction -/

/-- Any two fits to the same full data agree on both parent directions and event geometry. -/
theorem Earlier.PalomarChallenge.Part9Draft.ExclusionChain.unique : ∀ {C : ExclusionChain.Data} {U V : ParentDirections} {g h : EventRepresentation},
    ExclusionChain.Fits C U g → ExclusionChain.Fits C V h → U = V ∧ g = h := by sorry
/-- Decoding the closed column of any unitary window recovers the window itself. -/
theorem Earlier.PalomarChallenge.Part9Draft.ParentRecovery.decode_closedColumn : ∀ (V : WindowOperator), IsMatrixUnitary V → ParentRecovery.decode
    (closedColumn V) = V := by sorry
/-- Two unitary parent windows with the same complete recording column coincide. -/
theorem Earlier.PalomarChallenge.Part9Draft.ParentRecovery.parent_unique : ∀ {V W : WindowOperator}, IsMatrixUnitary V → IsMatrixUnitary W →
    closedColumn V = closedColumn W → V = W := by sorry
/-- Equality of the complete recording columns forces equality of the arc parameters. -/
theorem Earlier.PalomarChallenge.Part9Draft.ParentRecovery.parameter_unique : ∀ {p q : ArcFamily.Arc}, ParentRecovery.column p = ParentRecovery.column
    q → p = q := by sorry
/-- Calibrated geometries for the same parent coincide when their tangent families agree. -/
theorem Earlier.PalomarChallenge.Part9Draft.RecordGeometry.representation_unique : ∀ {V : ParentDirections} {g h : EventRepresentation},
    RealizesGeometry V g → RealizesGeometry V h → g.tangent = h.tangent → RecordGeometry.Calibrated g → RecordGeometry.Calibrated h → g = h := by
    sorry
/-- For complete inputs the overlap and insertion tests characterize a unique lifted unitary window. -/
theorem Earlier.PalomarChallenge.WindowExhaustion.window_iff_responses : ∀ {R : Type} [Fintype R] (k : ℕ) (X Y : WindowExhaustion.Records k R),
    WindowExhaustion.CompleteData X → (WindowExhaustion.SameResponses k X Y ↔ ∃! W : WindowOperator, IsMatrixUnitary W ∧ PalomarChallenge.liftWindow k
    W * X = Y) := by sorry

/-! ## Earlier results on the joint construction and its particle sectors -/

/-- Every scalar curvature in (0,4] admits a joint realization with the defect decomposition and detectable marked action. -/
theorem Earlier.PalomarChallenge.GaugeStatements.palomar_challenge : (∃ (I : Type), Infinite I) ∧ ∀ (I : Type) [Infinite I], ¬FiniteDimensional ℂ
    ↥(positionHilbert I) ∧ ∀ (R : ℝ), 0 < R → R ≤ 4 → ∃ (S : ℕ → FiniteSupport I) (r : (k : ℕ) → SupportAdvance (S k)) (V : ParentDirections) (g :
    EventRepresentation), (∀ (k : ℕ) (j : Word k) (L : ℕ) (η : Word L), leafScalar g k j L η = R) ∧ (∀ (k : ℕ) (j : Word k), intrinsicSource V k j 0 0
    = -R / 2) ∧ RealizesStartingRules I S r V g ∧ Part10Draft.CanonicalDefectDecomposition V ∧ GaugeStatements.Matched.AllRecordUnitaries I S ∧ (∀ (k
    : ℕ) (j : Word k), defectSpace V k j = ⊤) ∧ GaugeStatements.Matched.DetectsAction V ∧ ∀ (s : Fin 4), s ≠ 0 → ∃ (M :
    GaugeStatements.Matched.MarkedComparison V s), Nonempty (GaugeStatements.Matched.RetainedComparison M) ∧ GaugeStatements.Matched.Recorded M := by
    sorry
/-- A source star subalgebra determines a unique finite set of minimal central projections. -/
theorem Earlier.PalomarChallenge.Part8Draft.central_resolution_unique : ∀ (A : StarSubalgebra ℂ SourceOperator), ∃! S : Finset SourceOperator, ∀ (P :
    SourceOperator), P ∈ S ↔ IsMinimalCentral A P := by sorry
/-- The active minimal central projections determine a unique sector set at each history. -/
theorem Earlier.PalomarChallenge.Part8Draft.active_sector_resolution_unique : ∀ (V : ParentDirections) (k : ℕ) (j : Word k), ∃! S : Finset
    SourceOperator, ∀ (P : SourceOperator), P ∈ S ↔ IsMinimalCentral (typeAlgebra V k j) P ∧ active V k j P := by sorry
/-- Every parent family admits the canonical decomposition of its defects into active sectors. -/
theorem Earlier.PalomarChallenge.Part10Draft.canonical_defect_decomposition : ∀ (V : ParentDirections), Part10Draft.CanonicalDefectDecomposition V :=
    by sorry
/-- The three spatial Pauli faces determine the signed source coefficient matrix. -/
def Earlier.PalomarChallenge.Part9Draft.sourceCoefficients : (Fin 4 → Fin 4 → Superoperator WindowIndex) → EventMatrix :=
    @_root_.PalomarChallenge.Part9Draft.sourceCoefficients
/-- The source normalization compares the measured spatial amplitude with the positive sector scale. -/
def Earlier.PalomarChallenge.Part9Draft.sourceNormalization : ℝ := @_root_.PalomarChallenge.Part9Draft.sourceNormalization
/-- For the swap family the field identity holds exactly at trace coefficient ½ and source coefficient one. -/
theorem Earlier.PalomarChallenge.Part9Draft.swap_field_coefficients : ∀ (a κ : ℝ), (∀ (k : ℕ) (j : Word k) (L : ℕ) (η : Word L), leafRicci
    SwapGeometry.geometry k j L η - (a * leafScalar SwapGeometry.geometry k j L η) • leafMetric SwapGeometry.geometry k j L η = κ • leafSource
    SwapGeometry.parent SwapGeometry.geometry k j L η) ↔ a = 1 / 2 ∧ κ = 1 := by sorry

/-! ## Earlier results on events, shared histories and retention -/

/-- The field identity passes to event numerators and snapshots with the same source normalization. -/
theorem Earlier.PalomarChallenge.Part9Draft.field_pushforward : ∀ (V : ParentDirections) (g : EventRepresentation) (hfield : FieldIdentity V g) (k :
    ℕ) (j : Word k) (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (α β : Fin 4), einsteinRecord g k j L α β =
    (_root_.PalomarChallenge.Part9Draft.sourceNormalization : ℂ) • sourceRecord V g k j L α β ∧ (∀ M : Set EventPoint, eventNumerator L m R (g.events
    k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) M = (_root_.PalomarChallenge.Part9Draft.sourceNormalization : ℂ) * eventNumerator L m R
    (g.events k j L) (fun η => (leafSource V g k j L η α β : ℂ)) M) ∧ ∀ p : EventPoint, snapshotValue L m R (g.events k j L) (fun η => (leafEinstein g
    k j L η α β : ℂ)) p = (_root_.PalomarChallenge.Part9Draft.sourceNormalization : ℂ) * snapshotValue L m R (g.events k j L) (fun η => (leafSource V
    g k j L η α β : ℂ)) p := by sorry
/-- Each event numerator sums the weighted record values over the region’s preimage. -/
theorem Earlier.PalomarChallenge.Part9Draft.event_pushforward : ∀ (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L) (o :
    Word L → ℂ) (M : Set EventPoint), eventNumerator L m R x o M = eventPushforward L x (fun (η : Word L) ↦ (R * recordLift L m (E η η)).trace * o η)
    M := by sorry
/-- At positive event weight the numerator determines the snapshot value uniquely. -/
theorem Earlier.PalomarChallenge.Part9Draft.snapshot_unique : ∀ (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L) (o : Word
    L → ℂ) (p : EventPoint), 0 < (eventWeight L m R x {p}).re → eventWeight L m R x {p} * snapshotValue L m R x o p = eventNumerator L m R x o {p} ∧
    ∃! z : ℂ, eventWeight L m R x {p} * z = eventNumerator L m R x o {p} := by sorry
/-- The change in tree distance recovers the displacement while retaining the entire shared prefix. -/
theorem Earlier.PalomarChallenge.MeasuredIntervals.shared_tree_reading : ∀ {U : WindowOperator}, IsMatrixUnitary U → ∀ (j : BoundaryV2.BranchWord) (n
    : ℕ) (μ : Fin 4) (ξ : Word n) (i : Fin 4), have η := wordList (n + 1) (firstWord n μ ξ); MeasuredIntervals.displacement (closedColumn U) μ i = (1
    - (↑↑(BoundaryV2.treeEdgeDistance (j ++ [i]) (j ++ η)) - ↑↑(BoundaryV2.treeEdgeDistance j (j ++ η)))) / 2 := by sorry
/-- On a generated complete space, retained questions characterize existence of a whole-frame step. -/
theorem Earlier.BoundaryV2.InheritedAction.questions_iff_step.{u_1, u_2} : ∀ {H : Type u_1} {ι : Type u_2} [NormedAddCommGroup H] [InnerProductSpace ℂ
    H] [CompleteSpace H] {S : Submodule ℂ H} {V : H ≃ₗᵢ[ℂ] H} [Fintype ι] [FiniteDimensional ℂ ↥S] (b : OrthonormalBasis ι ℂ ↥S),
    BoundaryV2.InheritedAction.Generated S V → (BoundaryV2.InheritedAction.RetainedQuestions b V ↔ Nonempty (BoundaryV2.WholeFrameStep S V)) := by
    sorry
/-- On the generated space retained questions force unique inheritance, and nonzero innovation doubles the support dimension. -/
theorem Earlier.BoundaryV2.InheritedAction.forced_by_answers.{u_1, u_2} : ∀ {H : Type u_1} {ι : Type u_2} [NormedAddCommGroup H] [InnerProductSpace ℂ
    H] [CompleteSpace H] {S : Submodule ℂ H} {V : H ≃ₗᵢ[ℂ] H} [Fintype ι] [FiniteDimensional ℂ ↥S] (b : OrthonormalBasis ι ℂ ↥S),
    BoundaryV2.InheritedAction.Generated S V → BoundaryV2.InheritedAction.RetainedQuestions b V → (∃! ρ : (↥S →L[ℂ] ↥S) →⋆ₐ[ℂ] H →L[ℂ] H, ∀ (A : ↥S
    →L[ℂ] ↥S), BoundaryV2.InheritedAction.Carries ρ V A) ∧ (BoundaryV2.continuousInnovation S V ≠ 0 → Module.finrank ℂ ↥(BoundaryV2.forwardSupport S
    V) = 2 * Module.finrank ℂ ↥S) := by sorry
end

/-! ## Universality and uniqueness of the algebraic representation of quantum-state transitions -/

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
section
open ResponseHistory TransitionLift
/-- The original representation theorem covers every answer type. Substitute all normalized positive functionals on the given algebra. For a fixed
history, reachable and separated realizations agree up to unique relabelling. No dimension bound is used. -/
theorem functional_history_representation {A R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R] (S : Type*) (f : List A → {φ : R →ₗ[ℂ] ℂ
    // φ 1 = 1 ∧ ∀ x : R, 0 ≤ φ (star x * x)}) : (canonical f).answer (point f []) = f ∧ (canonical f).Reachable (point f []) ∧ (canonical
    f).Separated ∧ ∀ (M : Machine A {φ : R →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ x : R, 0 ≤ φ (star x * x)} S) (r : S), M.Reachable r → M.Separated → (M.answer r = f
    ↔ ∃! e, M.Relabels (canonical f) r (point f []) e) := by sorry
/-- A finite complex matrix is the reduced density of a closed snapshot exactly when it is positive semidefinite with trace one. A Gram factor
supplies the snapshot, including for mixed states and matrices with off-diagonal entries. The assertion concerns existence of a witness. -/
theorem density_snapshot_iff {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ) : (∃ s : BoundaryV2.ClosedGlobalSnapshot ι ι, s.reducedDensity
    = ρ) ↔ ρ.PosSemidef ∧ ρ.trace = 1 := by sorry
/-- Every finite density history has a closed snapshot at each word, a canonical response realization and a unique formal update for each letter.
Linear evolution of the observed matrices through visible input labels exists exactly when relations are preserved and identical visible labels give
identical successor densities. The snapshot witnesses are chosen separately at each word. -/
theorem density_history_representation {A B ι : Type} [Fintype ι] [DecidableEq ι] (S : Type*) (ρ : List A → {m : Operator ι // m.PosSemidef ∧ m.trace = 1}) (input : A → B) : let X : ResponseHistory.State ρ → Operator ι := fun s => (s.val []).val;
    (∀ j, ∃ s : BoundaryV2.ClosedGlobalSnapshot ι ι, s.reducedDensity = (ρ j).val) ∧ (canonical ρ).answer (point ρ []) = ρ ∧ (canonical ρ).Reachable (point ρ []) ∧ (canonical ρ).Separated ∧ (∀ (M : Machine A {m : Operator ι // m.PosSemidef ∧ m.trace = 1} S) (r : S), M.Reachable r → M.Separated → (M.answer r = ρ ↔ ∃! e, M.Relabels (canonical ρ) r (point ρ []) e)) ∧ (∀ a : A, ∃! L : Formal (ResponseHistory.State ρ) →ₗ[ℂ] Formal (ResponseHistory.State ρ), ∀ j, L (label (point ρ j)) = label (point ρ (j ++ [a]))) ∧ ((∃ D : B → Superoperator ι, ∀ j w : List A, act (product D (w.map input)) (ρ j).val = (ρ (j ++ w)).val) ↔ (∀ a, PreservesRelations X (fun s => X ((canonical ρ).step s a))) ∧ (∀ a b, input a = input b → ∀ j, (ρ (j ++ [a])).val = (ρ (j ++ [b])).val)) := by sorry
/-- Fix a frame and a family of positive trace-one joint matrices indexed by arbitrary histories. Exactly one family of record densities assembles to
these matrices precisely when the inclusion projection has expectation one at each index. Compression recovers the full record matrices, including
their off-diagonal entries. -/
theorem record_history_iff {A : Type*} {k L : ℕ} (j : Word k) (Y : A → Operator (FutureIndex k L)) (hy : ∀ a, (Y a).PosSemidef ∧ (Y a).trace = 1) :
    (∃! R : A → Operator (Word L), ∀ a, (R a).PosSemidef ∧ (R a).trace = 1 ∧ futureAssembly k j L (R a) = Y a) ↔ ∀ a, Matrix.trace ((futureInclusion k
    j L * (futureInclusion k j L)ᴴ) * Y a) = 1 := by sorry
end
section
open ResponseHistory TransitionLift
/-- For the present density as encoding, each letter must preserve all linear relations and the observed densities must span the matrix space. These
tests are also sufficient for uniqueness over every past and continuation. -/
theorem density_updates_unique_iff {A ι : Type} [Fintype ι] [DecidableEq ι] (ρ : List A → {m : Operator ι // m.PosSemidef ∧ m.trace = 1}) : let X : ResponseHistory.State ρ → Operator ι := fun s => (s.val []).val;
    (∃! D : A → Superoperator ι, ∀ j w : List A, act (product D w) (ρ j).val = (ρ (j ++ w)).val) ↔ ∀ a, PreservesRelations X (fun s => X ((canonical ρ).step s a)) ∧ Submodule.span ℂ (Set.range (fun j => (ρ j).val)) = ⊤ := by sorry
end
section
section Histories
open TransitionLift
/-- Fix any state encoding by finite matrices and a transition for each input letter. Exactly one family of linear operators realizes every word
precisely when, for each letter, the update preserves all complex linear relations and the encoded states span the matrix space. The letter quantifier
includes the case of an empty alphabet. -/
theorem histories_unique_iff {A S ι : Type} [Fintype ι] [DecidableEq ι] (X : S → Operator ι) (step : A → S → S) : (∃! D : A → Superoperator ι, ∀ w s,
    act (product D w) (X s) = X (run step w s)) ↔ ∀ a, PreservesRelations X (X ∘ step a) ∧ Submodule.span ℂ (Set.range X) = ⊤ := by sorry
open ResponseHistory
/-- Start with arbitrary answers to finite words and encode the resulting continuation tables as matrices. A unique family of linear updates for every
past and future word exists exactly when each letter passes the relation and span tests. Reachability lets the proof check all canonical states
through their histories. -/
theorem canonical_histories_unique_iff {A O ι : Type} [Fintype ι] [DecidableEq ι] (f : List A → O) (X : ResponseHistory.State f → Operator ι) : (∃! D
    : A → Superoperator ι, ∀ j w : List A, act (product D w) (X (point f j)) = X (point f (j ++ w))) ↔ ∀ a, PreservesRelations X (fun s => X
    ((canonical f).step s a)) ∧ Submodule.span ℂ (Set.range X) = ⊤ := by sorry
end Histories
end
section
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
/-- Fix a state ω. Exactly the histories with empty-word value ω arise by some transition with the past as memory. This proves coverage. The update
can vary, while the earlier representation theorem fixes the minimal realization. -/
theorem state_history_iff {A B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (ω : {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) (f : List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) : let Ω := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)};
    f [] = ω ↔ ∃ step : (List A × Ω) → A → (List A × Ω), (Machine.mk Prod.snd step).answer ([],ω) = f := by sorry
end
namespace Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
open AdmissionAudit WindowExhaustion
/-- State representation. Every normalized positive state history with the stated initial value has a transition implementation with memory. All
reachable separated implementations of the same history are uniquely related. This is the arbitrary-answer theorem of 9600968 specialized to states.
-/
theorem state_representation {A B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] (S : Type*) (ω : {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) (f : List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) : let Ω := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)};
    f [] = ω ↔ (∃ step : (List A × Ω) → A → (List A × Ω), (Machine.mk Prod.snd step).answer ([],ω) = f) ∧ (canonical f).answer (point f []) = f ∧ (canonical f).Reachable (point f []) ∧ (canonical f).Separated ∧ ∀ (M : Machine A Ω S) (r : S), M.Reachable r → M.Separated → (M.answer r = f ↔ ∃! e, M.Relabels (canonical f) r (point f []) e) := by sorry
end Joint
end PalomarChallenge.Uniqueness
end

namespace PalomarChallenge.Uniqueness.Joint
open WindowExhaustion ResponseHistory TransitionLift Part9Draft Part9Draft.ArcFamily Part9Draft.ParentRecovery
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
variable {A B : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
/-- Universality and uniqueness of the algebraic representation of quantum-state transitions.
Start with a positive normalized functional after each finite input word. The alphabet and algebra may be infinite.
A1. state_history_iff realizes the answers by a transition with memory. The initial state is the empty-word answer.
A2. ResponseHistory.representation works for arbitrary answers. functional_history_representation specializes it to
states. The reachable, separated realization is determined up to the unique relabelling preserving the initial state,
updates and answers to every continuation. Two histories can have the same present state and different futures.
A3. unique_lift extends labelled transitions linearly. canonical_formal_update applies this to continuation states.
A4. canonical_histories_unique_iff tests whether a chosen finite matrix encoding admits one update on the whole
matrix space for each letter. Relations must descend and the input matrices must span. The formal update always exists.
The first conjunct supplies a transition to the main comparison. The last conjunct classifies encodings separately. -/
theorem representation_chain (S : Type*) (f : List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) : let Ω := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)};
    (∃ step : List A × Ω → A → List A × Ω, (Machine.mk Prod.snd step).answer ([],f []) = f) ∧ (canonical f).answer (point f []) = f ∧ (canonical f).Reachable (point f []) ∧ (canonical f).Separated ∧ (∀ (N : Machine A Ω S) (r : S), N.Reachable r → N.Separated → (N.answer r = f ↔ ∃! e, N.Relabels (canonical f) r (point f []) e)) ∧ (∀ a : A, ∃! L : Formal (ResponseHistory.State f) →ₗ[ℂ] Formal (ResponseHistory.State f), ∀ j, L (label (point f j)) = label (point f (j ++ [a]))) ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ResponseHistory.State f → Operator ι), (∃! D : A → Superoperator ι, ∀ j w : List A, act (product D w) (X (point f j)) = X (point f (j ++ w))) ↔ ∀ a, PreservesRelations X (fun s => X ((canonical f).step s a)) ∧ Submodule.span ℂ (Set.range X) = ⊤ := by sorry

end
end PalomarChallenge.Uniqueness.Joint

/-! ## Necessity and uniqueness of the coupled gravitational and particle construction -/

noncomputable section
open scoped Classical
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! ## Event probes, parameter tables and the measured loop -/

section
open Part8Draft Part9Draft Part10Draft Part9Draft.ArcFamily Part9Draft.ParentRecovery
open Part9Draft.RecordGeometry MeasuredIntervals AdmissionAudit
/-- Compare unitary parents and ordered readings on the same complete column. -/
def Matches (C : Column) (W : ParentDirections × EventRepresentation) : Prop := UnitaryDirections W.1 ∧ (∀ k j, closedColumn (W.1 k j) = C) ∧ Reads C
    W.2
end
section
variable {L : ℕ}
/-- Compare tensor records at every positive-weight event using the same normalized joint state on both sides. Quantifying over all probes permits
recovery of individual labels even at a common event. -/
def AgreeOnEvents (x : EventQuery L) (F G : Word L → EventMatrix) : Prop := ∀ (m : ℕ) (ρ : Operator (Word L × Copies SourceIndex m)), ρ.PosSemidef →
    ρ.trace = 1 → ∀ p : EventPoint, 0 < (eventWeight L m ρ x {p}).re → ∀ α β : Fin 4, snapshotValue L m ρ x (fun η => (F η α β : ℂ)) p = snapshotValue
    L m ρ x (fun η => (G η α β : ℂ)) p
end
section
open Part8Draft Part9Draft Part10Draft GaugeStatements Part9Draft.ArcFamily
open Part9Draft.ExclusionChain Part9Draft.MeasurementRecovery Part9Draft.ParentRecovery
open Part9Draft.RecordGeometry
variable (P : (k : ℕ) → Word k → Arc)
/-- Select the parent determined by each history’s measured parameter. -/
def rowParents : ParentDirections := fun k j => parent (P k j) k j
/-- Assemble the measured transports and tangents in one rooted geometry. -/
def rowGeometry : EventRepresentation := rootedRepresentation (fun k j => transport (P k j)) (fun k j => tangent (P k j))
/-- Compare the successive child action with the measured tangent loop at every history and pair of letters. The test uses only the parameter table,
so it can precede the field equation. -/
def LoopTest : Prop := ∀ k j μ ν v, act (barred (successiveWindowLoop (rowParents P) k j μ ν)) (tangent (P k j) v) = tangent (P k j) (tangentLoop
    (rowGeometry P) k j μ ν *ᵥ v)
end
section
variable {L : ℕ}
/-- For a fixed event map, two tensor tables agree at all positive-weight events for every normalized positive joint input exactly when the tables
agree record by record. Varying the input separates labels that a single event reduction can merge. -/
theorem agreeOnEvents_iff (x : EventQuery L) (F G : Word L → EventMatrix) : AgreeOnEvents x F G ↔ F = G := by sorry
/-- Assume the two tensor tables pass the full family of positive-weight event comparisons. Their unnormalized component sums then agree for every
region and arbitrary joint matrix, including regions of zero weight. -/
theorem region_agreement {x : EventQuery L} {F G : Word L → EventMatrix} (h : AgreeOnEvents x F G) (m : ℕ) (ρ : Operator (Word L × Copies SourceIndex
    m)) (M : Set EventPoint) (α β : Fin 4) : eventNumerator L m ρ x (fun η => (F η α β : ℂ)) M = eventNumerator L m ρ x (fun η => (G η α β : ℂ)) M :=
    by sorry
end
section
open Part8Draft Part9Draft Part10Draft GaugeStatements AdmissionAudit
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.RecordGeometry MeasuredIntervals
/-- Fix a complete complex recording column from the specified arc. A unitary parent family and an event representation pass the column and ordered
reading tests exactly when they equal the constructed pair. This identifies the pair before checking a field law. -/
theorem matches_iff (p : Arc) (W : ParentDirections × EventRepresentation) : Matches (column p) W ↔ W = (parent p, geometry p) := by sorry
/-- Express the measured phase of an arc column by its reciprocal and use the inverse map to decode it. A pair matches an arc with that reciprocal
reading exactly when it equals the original parent and geometry. This proves invariance under the change of coordinate. -/
theorem reciprocal_chart_iff (p : Arc) (W : ParentDirections × EventRepresentation) : (∃ q : Arc, (phaseReading (column q))⁻¹ = (phaseReading (column
    p))⁻¹ ∧ Matches (column q) W) ↔ W = (parent p, geometry p) := by sorry
end
section
open Part8Draft Part9Draft Part10Draft GaugeStatements Part9Draft.ArcFamily
open Part9Draft.ExclusionChain Part9Draft.MeasurementRecovery Part9Draft.ParentRecovery
open Part9Draft.RecordGeometry
variable (P : (k : ℕ) → Word k → Arc)
/-- The specified constant arc supplies a witness for the loop test. -/
theorem constant_loop (p : Arc) : LoopTest (fun _ _ => p) := by sorry
/-- An ordered fit requires the measured table to satisfy the loop test. -/
theorem loop_of_fit {V : ParentDirections} {g : EventRepresentation} (h : Fits (columns (rowParents P)) V g) : LoopTest P := by sorry
/-- The loop test suffices for the measured rows to realize the specified geometry. -/
theorem geometry_from_loop (hl : LoopTest P) : RealizesGeometry (rowParents P) (rowGeometry P) := by sorry
/-- The loop test supplies an ordered fit of the measured parent and geometry. -/
theorem fit_from_loop (hl : LoopTest P) : Fits (columns (rowParents P)) (rowParents P) (rowGeometry P) := by sorry
/-- For the specified table of arc columns, the loop test holds exactly when one parent family and event representation fit the data. Existence
follows by construction and the earlier column uniqueness result excludes a second pair. -/
theorem loop_iff_unique : LoopTest P ↔ ∃! W : ParentDirections × EventRepresentation, Fits (columns (rowParents P)) W.1 W.2 := by sorry
/-- Compatible rows force the field identity and marked sector and generator tests. -/
theorem law_from_loop (hl : LoopTest P) : FieldIdentity (rowParents P) (rowGeometry P) ∧ CanonicalDefectDecomposition (rowParents P) ∧
    Matched.DetectsAction (rowParents P) ∧ Moving.DetectsGenerators (rowParents P) := by sorry
end

/-! ## Field coefficients and the sector action of a common parent -/

section
open Part8Draft Part9Draft Part10Draft GaugeStatements Part9Draft.ArcFamily
open Part9Draft.ExclusionChain Part9Draft.MeasurementRecovery Part9Draft.ParentRecovery
variable {C : Data} {V : ParentDirections} {g : EventRepresentation}
/-- At a history whose column matches an arc, use the recovered parent and ordered tangent axes. They fix the local transport, defect source and
sector support together, so all three use the same parent. -/
theorem local_transfer (h : Fits C V g) (k : ℕ) (j : Word k) {p : Arc} (e : C k j = column p) : g.transport k j = transport p ∧ intrinsicSource V k j
    = intrinsicSource (parent p) k j ∧ typeSupport V k j = typeSupport (parent p) k j := by sorry
/-- In a fitting realization, require only the terminal column of the chosen record to come from the arc. The equation at that record holds exactly
for trace coefficient one half and source coefficient one. -/
theorem terminal_column_iff (h : Fits C V g) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) {p : Arc} (e : C (k+L) (appendWord j L η) = column p) (a κ : ℝ)
    : leafRicci g k j L η - (a * leafScalar g k j L η) • leafMetric g k j L η = κ • leafSource V g k j L η ↔ a = 1/2 ∧ κ = 1 := by sorry
/-- Assume the ordered realization fits its table and each column comes from some arc parameter. The same parent family supplies the field identity,
defect sectors and action tests. Agreement for all positive-weight event probes forces both coefficients at every label, even if they are allowed to
vary by record. -/
theorem variable_joint_law (h : Fits C V g) (hc : ∀ k j, ∃ p : Arc, C k j = column p) : FieldIdentity V g ∧ CanonicalDefectDecomposition V ∧
    Matched.DetectsAction V ∧ Moving.DetectsGenerators V ∧ ∀ k j L (a κ : Word L → ℝ), (AgreeOnEvents (g.events k j L) (fun η => leafRicci g k j L η -
    (a η * leafScalar g k j L η) • leafMetric g k j L η) (fun η => κ η • leafSource V g k j L η) ↔ ∀ η, a η = 1/2 ∧ κ η = 1) := by sorry
end

/-! ## Recovery from the four child inputs -/

section
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion AdmissionAudit
/-- The first two tests on a rival in candidate_law_iff. A pair consists of a parent family and an event representation. The same parent must match
both the sampled transitions and the ordered reading at every history. -/
def FitsResponses {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)] (X Y : (k : ℕ) → (j : Word k) → Records k (J k j)) (W : ParentDirections ×
    EventRepresentation) : Prop := (∀ k j, PalomarChallenge.liftWindow k (W.1 k j) * X k j = Y k j) ∧ Fits (columns W.1) W.1 W.2
/-- Add the same all-probe source comparison as in candidate_law_iff. The tensor F is arbitrary. No particular curvature expression occurs here. -/
def PassesReadout {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)] (X Y : (k : ℕ) → (j : Word k) → Records k (J k j)) (W : ParentDirections ×
    EventRepresentation) (F : (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) : Prop := FitsResponses X Y W ∧ ∀ k j L, AgreeOnEvents (W.2.events k
    j L) (F k j L) (leafSource W.1 W.2 k j L)
/-- Reindex the original array. Each pair of an inherited address and a recorded column supplies one four-component vector. -/
def windowTable {J : Type} (k : ℕ) (X : Records k J) : Matrix WindowIndex (Address k × J) ℂ := Matrix.of fun i q => X ((operatorStepIndex k).symm
    (q.1, i)) q.2
/-- For every recorded column and every inherited address, retain its four new coordinates. The resulting vectors span the common window space. -/
def WindowSpan {J : Type} (k : ℕ) (X : Records k J) : Prop := CompleteData (windowTable k X)
/-- In marked Pauli coordinates, test three real parts for saturation and the signs of both quadratures at row 2, column 1. The ordering and phase
convention are part of the test. No arc parameter or field data are supplied. -/
def MarkedTest (U : WindowOperator) : Prop := let M := markedPauliCoordinates U;
    (M 0 0).re = 1 ∧ (M 1 2).re = 1 ∧ (M 3 3).re = 1 ∧ 0 < (M 2 1).re ∧ 0 < (M 2 1).im
/-- For a unitary window the four-entry test is equivalent to matching one and only one complete arc column. This decides membership at a frame.
Consistency of different frames is the separate loop test. -/
theorem marked_test_iff (U : WindowOperator) (hu : IsMatrixUnitary U) : MarkedTest U ↔ ∃! p : Arc, closedColumn U = column p := by sorry
end
section
open Part8Draft Part9Draft Part10Draft GaugeStatements AdmissionAudit
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
/-- The inputs are the four D032 child operators at the next grade, written as columns in the original operator coordinates. -/
def childInputs (k : ℕ) (j : Word k) : Records k (Fin 4) := fun a μ => vec (Q (k+1) (j,μ)) a
/-- G012. Apply the actual completed comparison for branch μ to all four children. The branch index and the column index have separate roles. -/
def childOutputs (V : ParentDirections) (μ : Fin 4) (k : ℕ) (j : Word k) : Records k (Fin 4) := alignedChild V k j μ * childInputs k j
/-- C033. A nonzero entry of the parent multiplies every Pauli vector by the same nonzero scalar. Those four slices span at every grade, including the
empty parent. No full span of the enlarged space is required. -/
theorem child_inputs_span (k : ℕ) (j : Word k) : WindowSpan k (childInputs k j) := by sorry
/-- In the temporal branch the Pauli left action is the identity. The lifted parent equation follows from cancellation of the aligned endpoint,
including the root step. -/
theorem child_outputs_zero (V : ParentDirections) (hv : UnitaryDirections V) (k : ℕ) (j : Word k) : childOutputs V 0 k j = PalomarChallenge.liftWindow
    k (V k j) * childInputs k j := by sorry
/-- Fix any one branch at a parent. Equality of its completed action on the four actual child inputs is equivalent to equality of the parents there,
even if the two earlier endpoint histories differ. -/
theorem child_outputs_iff (V U : ParentDirections) (hv : UnitaryDirections V) (hu : UnitaryDirections U) (μ : Fin 4) (k : ℕ) (j : Word k) :
    childOutputs V μ k j = childOutputs U μ k j ↔ V k j = U k j := by sorry
/-- Every branch of every unitary parent family passes the Gram test, and the unique recovered unitary is its original G012 child. -/
theorem child_gram (V : ParentDirections) (hv : UnitaryDirections V) (μ : Fin 4) (k : ℕ) (j : Word k) : (windowTable k (childInputs k j))ᴴ *
    windowTable k (childInputs k j) = (windowTable k (childOutputs V μ k j))ᴴ * windowTable k (childOutputs V μ k j) := by sorry
/-- For any unitary reference family, the response test on the actual four children together with the ordered reading is equivalent to the original
full coherent column test. No arc or field enters. -/
theorem child_fit_iff (V : ParentDirections) (hv : UnitaryDirections V) (W : ParentDirections × EventRepresentation) : FitsResponses childInputs
    (childOutputs V 0) W ↔ Fits (columns V) W.1 W.2 := by sorry
end

/-! ## Refinement, reciprocal coordinates and event reduction -/

namespace Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
open AdmissionAudit WindowExhaustion
/-- Inverse decoding at every history determines one whole parameter table. Equality transports every event map, marked sector and fibre sum. No
inverse of the map from words to events is taken. -/
theorem reciprocal_table_iff (P Q : (k : ℕ) → Word k → Arc) : (∀ k j, (phaseReading (column (Q k j)))⁻¹ = (phaseReading (column (P k j)))⁻¹) ↔ Q = P
    := by sorry
/-- Test a consistently decoded reciprocal description of the same complete records, allowing a different parameter at every history. The original
stationary chart is used at each node. -/
theorem decoded_pair_iff (P : (k : ℕ) → Word k → Arc) (U : ParentDirections × EventRepresentation) : (∃ Q : (k : ℕ) → Word k → Arc, LoopTest Q ∧ (∀ k
    j, (phaseReading (column (Q k j)))⁻¹ = (phaseReading (column (P k j)))⁻¹) ∧ Fits (columns (rowParents Q)) U.1 U.2) ↔ LoopTest P ∧ U = (rowParents
    P,rowGeometry P) := by sorry
/-- The transition retains the same support and direction at every grade. The advance is a conclusion about the supplied map, which starts as an
arbitrary function. The initial line and forward span are explicit. -/
def Advances {I : Type} [Infinite I] (S : ℕ → FiniteSupport I) (move : ℕ → positionHilbert I → positionHilbert I) : Prop := (S 0).space =
    initialSupport I ∧ ∃ r : ∀ k, SupportAdvance (S k), (∀ k x, (r k).direction x = move k x) ∧ ∀ k, (S (k+1)).space = forwardSupport (S k).space (r
    k).direction
/-- For generated unitary moves the earlier retention and innovation criterion supplies a test for the existence of the advances. No copy action or
support rank is an input to this equivalence. -/
theorem advances_iff {I : Type} [Infinite I] (S : ℕ → FiniteSupport I) (U : ℕ → positionHilbert I ≃ₗᵢ[ℂ] positionHilbert I) (hg : ∀ k,
    BoundaryV2.InheritedAction.Generated (S k).space (U k)) : Advances S (fun k => U k) ↔ (S 0).space = initialSupport I ∧ (∀ k, (S (k+1)).space =
    forwardSupport (S k).space (U k)) ∧ ∀ k, BoundaryV2.InheritedAction.RetainedQuestions (stdOrthonormalBasis ℂ (S k).space) (U k) ∧ innovation (S
    k).space (U k) ≠ 0 := by sorry
/-- The refinement conclusion at a decoded family. The same measured direction acts on the given chain. All four children use the common parent. -/
def FourWay {I : Type} [Infinite I] (S : ℕ → FiniteSupport I) (move : ℕ → positionHilbert I → positionHilbert I) (V : ParentDirections) : Prop :=
    Advances S move ∧ (∀ k, Module.finrank ℂ (S k).space = 2^k ∧ Module.finrank ℂ (Module.End ℂ (S k).space) = 4^k) ∧ AmbientWindowRealization I S V ∧
    Matched.AllRecordUnitaries I S ∧ ∀ k j μ, alignedChild V k j μ = PalomarChallenge.liftWindow k (childWindow V k j μ)
/-- The earlier chain induction and recursive factorization work on the same implementation, including the empty word. -/
theorem four_way {I : Type} [Infinite I] (S : ℕ → FiniteSupport I)
    (move : ℕ → positionHilbert I → positionHilbert I) (h : Advances S move)
    (V : ParentDirections) (hv : UnitaryDirections V) : FourWay S move V := by sorry
/-- One recorded output comprises the parent, event geometry and full tensor table. The particle data are derived from this very parent. -/
abbrev Output := (ParentDirections × EventRepresentation) × ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)
/-- This comparison is made after one common gauge convention and inverse coordinate decoding. The formal comparison retains every ordered column. -/
def decoded (P : (k : ℕ) → Word k → Arc) : Output := ((rowParents P,rowGeometry P),leafEinstein (rowGeometry P))
/-- The coupled conclusion includes a test of each coefficient using all joint event probes. Each probe sums over the actual event fibres. -/
def Coupled (P : (k : ℕ) → Word k → Arc) : Prop :=
  let V := rowParents P;
    let g := rowGeometry P;
    LoopTest P ∧ FieldIdentity V g ∧ CanonicalDefectDecomposition V ∧ Matched.DetectsAction V ∧ Moving.DetectsGenerators V ∧
  (∀ k j L (a κ : Word L → ℝ), AgreeOnEvents (g.events k j L) (fun η => leafRicci g k j L η - (a η * leafScalar g k j L η) • leafMetric g k j L η) (fun η => κ η • leafSource V g k j L η) ↔ ∀ η, a η = 1/2 ∧ κ η = 1) ∧
  (∀ k j L m (ρ : Operator (Word L × Copies SourceIndex m)) (D : Set EventPoint) (α β : Fin 4), eventNumerator L m ρ (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) D = eventNumerator L m ρ (g.events k j L) (fun η => (leafSource V g k j L η α β : ℂ)) D)
/-- The original loop and variable-column results produce the field and marked action. Pushforward then transports the identity to every region. -/
theorem coupled_of_loop (P : (k : ℕ) → Word k → Arc) (hl : LoopTest P) : Coupled P := by sorry
/-- The passive reciprocal is admissible across all grades. Substitution preserves the complete decoded output and its coupled tests. -/
theorem reciprocal_decoding (P Q : (k : ℕ) → Word k → Arc) : (∀ k j, (phaseReading (column (Q k j)))⁻¹ = (phaseReading (column (P k j)))⁻¹) ↔ decoded
    Q = decoded P := by sorry
end Joint
end PalomarChallenge.Uniqueness
end
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
open AdmissionAudit WindowExhaustion BoundaryV2.InheritedAction BoundaryV2.OrbitUniqueness
open scoped Matrix BigOperators ComplexOrder InnerProductSpace
noncomputable section
set_option maxHeartbeats 3000000

/-! ## Advancing the support -/

/-- In a generated infinite ambient space the only response test left after the initial line and the forward spans is retention of the basis and its
sum. The earlier admission criterion constructs the inherited action. -/
theorem advances_iff_retention {I : Type} [Infinite I] (S : ℕ → FiniteSupport I) (U : ℕ → positionHilbert I ≃ₗᵢ[ℂ] positionHilbert I) (hg : ∀ k,
    Generated (S k).space (U k)) : Advances S (fun k => U k) ↔ (S 0).space = initialSupport I ∧ (∀ k, (S (k+1)).space = forwardSupport (S k).space (U
    k)) ∧ ∀ k, RetainedQuestions (stdOrthonormalBasis ℂ (S k).space) (U k) := by sorry
/-- Exact test without an advancing reference. On total stationary records with the initial line and least-span updates, there is an advance at every
grade iff each forward response matrix is scalar times its age-zero Gram matrix. The scalar can depend on the grade and age. -/
theorem advances_iff_stationary_answers {J : Type} [Infinite J] (T : ℕ → FiniteSupport J) (F : ℕ → positionHilbert J → positionHilbert J) (h0 : (T
    0).space = initialSupport J) (next : ∀ k (M : Submodule ℂ (positionHilbert J)), (T (k+1)).space ≤ M ↔ (T k).space ≤ M ∧ ∀ x ∈ (T k).space, F k x ∈
    M) {ι : ℕ → Type} (w : ∀ k, ι k → (T k).space) (hw : ∀ k, Total (w k)) (a : ∀ k, ℤ → ι k → positionHilbert J) (ha : ∀ k i, a k 0 i = (w k i :
    positionHilbert J)) (ht : ∀ k, Total (fun p : ℤ × ι k => a k p.1 p.2)) (hshift : ∀ k n i, F k (a k n i) = a k (n+1) i) (hresp : ∀ k n i x, inner ℂ
    (a k (n+1) i) (F k x) = inner ℂ (a k n i) x) : Advances T F ↔ ∀ k (n : ℕ), ∃ c : ℂ, ∀ i j, inner ℂ (a k 0 i) (a k n j) = c * inner ℂ (a k 0 i) (a
    k 0 j) := by sorry

/-! ## Reconstruction and tests on complete histories -/

/-- A quantum state on any unital complex star algebra, in the notation of representation_chain. -/
abbrev QState (B : Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}
/-- Four records per node. The child label and the inherited address play different roles. -/
abbrev ChildTable := (k : ℕ) → Word k → Records k (Fin 4)
/-- Numerical tests on the measured rows. The right inverse belongs to the known input. The recovered entries and the loop of the recorded comparisons
are tested before any field is read. -/
def Tested (Y : ChildTable) : Prop := (∀ k j, (windowTable k (childInputs k j))ᴴ * windowTable k (childInputs k j) = (windowTable k (Y k j))ᴴ * windowTable k (Y k j)) ∧ ∃ Z : (k : ℕ) → Word k → Matrix (Address k × Fin 4) WindowIndex ℂ, (∀ k j, windowTable k (childInputs k j) * Z k j = 1) ∧ let V : ParentDirections := fun k j => windowTable k (Y k j) * Z k j;
    (∀ k j, MarkedTest (V k j)) ∧ (∀ P : (k : ℕ) → Word k → Arc, (∀ k j, columns V k j = column (P k j)) → LoopTest P)
/-- One measured realization suffices. The reverse direction recovers all the numerical tests. This uses the four actual child operators, including
the empty word. -/
theorem tested_iff (Y : ChildTable) : Tested Y ↔ ∃ W, FitsResponses childInputs Y W ∧ ∀ k j, MarkedTest (W.1 k j) := by sorry
/-- Every original arc supplies tested data without assuming any equations on proposed outputs. -/
theorem tested_original (p : Arc) : Tested (childOutputs (parent p) 0) := by sorry
/-- The complete measured response fixes every unitary competitor even before it supplies a geometry. There is exactly one ordered geometry for the
recovered parent. -/
theorem measured_parent (Y : ChildTable) (hy : Tested Y) : ∃! V : ParentDirections, UnitaryDirections V ∧ childOutputs V 0 = Y ∧ (∀ U,
    UnitaryDirections U → (childOutputs U 0 = Y ↔ U = V)) ∧ ∃! g, Fits (columns V) V g := by sorry
variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Infinite I]
/-- A competitor may use any memory type and need not be minimal. Its raw data contain no tensor. -/
abbrev Trial (A B I : Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] := (Σ H : Type, Machine A (QState B) H × H) × (ℕ → FiniteSupport I) ×
    (ℕ → positionHilbert I → positionHilbert I) × (ParentDirections × EventRepresentation)
/-- Read the intrinsic source from the fitted pair. Equality to the curvature tensor is a conclusion. -/
def intrinsicRead (t : Trial A B I) : Option Output := let W := t.2.2.2; some (W,leafSource W.1 W.2)
/-- A fixed rule samples the history of the implementation. The trial must reproduce the measured action and ordered event readings. Neither marked
entries nor a field equation are required of the rival. -/
def Replays (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (t : Trial A B I) : Prop := let ans := t.1.2.1.answer t.1.2.2;
    let W := t.2.2.2;
    ans = f ∧ Advances t.2.1 t.2.2.1 ∧ Fits (columns W.1) W.1 W.2 ∧ childOutputs W.1 0 = Y ans
/-- Matching responses at fixed queries transports the child comparisons through arbitrary memory realizations. -/
theorem replay_iff (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (t : Trial A B I) : Replays Y f t ↔ t.1.2.1.answer t.1.2.2 = f ∧
    Advances t.2.1 t.2.2.1 ∧ FitsResponses childInputs (Y f) t.2.2.2 := by sorry
/-- Construct a trial on any infinite ambient index type for every tested history. Use the canonical response realization and the submitted inductive
support construction. -/
theorem replay_exists (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (hy : Tested (Y f)) : ∃ t : Trial A B I,
    Replays Y f t := by sorry
/-- A competitor need only provide its implementation, moving support and unitary comparison. If it reproduces the child action, the entire ordered
geometry exists and is unique. -/
theorem complete_trial (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (hy : Tested (Y f)) {H : Type} (M : Machine A (QState B) H) (s :
    H) (hs : M.answer s = f) (T : ℕ → FiniteSupport I) (F : ℕ → positionHilbert I → positionHilbert I) (ht : Advances T F) (V : ParentDirections) (hv
    : UnitaryDirections V) : (∃! g, Replays Y f (⟨H,M,s⟩,T,F,V,g)) ↔ childOutputs V 0 = Y (M.answer s) := by sorry
/-- On total stationary records, the raw competitor starts as a function. The initial support, least forward spans and scalar return test derive its
advances. Matching four measured columns then forces its geometry. The statement needs no field tensor, target parent or advance witness. -/
theorem stationary_trial (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (hy : Tested (Y f)) {H : Type} (M : Machine A (QState B) H) (s
    : H) (hs : M.answer s = f) (T : ℕ → FiniteSupport I) (F : ℕ → positionHilbert I → positionHilbert I) (h0 : (T 0).space = initialSupport I) (next :
    ∀ k (N : Submodule ℂ (positionHilbert I)), (T (k+1)).space ≤ N ↔ (T k).space ≤ N ∧ ∀ x ∈ (T k).space, F k x ∈ N) {ι : ℕ → Type} (w : ∀ k, ι k → (T
    k).space) (hw : ∀ k, Total (w k)) (a : ∀ k, ℤ → ι k → positionHilbert I) (ha : ∀ k i, a k 0 i = (w k i : positionHilbert I)) (ht : ∀ k, Total (fun
    p : ℤ × ι k => a k p.1 p.2)) (hshift : ∀ k n i, F k (a k n i) = a k (n+1) i) (hresp : ∀ k n i x, inner ℂ (a k (n+1) i) (F k x) = inner ℂ (a k n i)
    x) (V : ParentDirections) (hv : UnitaryDirections V) : (∃! g, Replays Y f (⟨H,M,s⟩,T,F,V,g)) ↔ (∀ k (n : ℕ), ∃ c : ℂ, ∀ i j, inner ℂ (a k 0 i) (a
    k n j) = c * inner ℂ (a k 0 i) (a k 0 j)) ∧ childOutputs V 0 = Y (M.answer s) := by sorry
/-- A different tensor prediction fails a concrete positive event probe with weight one. The event is the image of a word. Its fibre can contain many
other words. -/
theorem separating_probe (V : ParentDirections) (g : EventRepresentation) (h : FieldIdentity V g) (F : (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) (diff : F ≠ leafEinstein g) : ∃ (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (ρ : Operator (Word L × Copies SourceIndex 0)) (α β : Fin 4), let x := g.events k j L;
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ eventWeight L 0 ρ x {x η} = 1 ∧ snapshotValue L 0 ρ x (fun u => (F k j L u α β : ℂ)) (x η) ≠ snapshotValue L 0 ρ x (fun u => (leafSource V g k j L u α β : ℂ)) (x η) := by sorry
/-! ## Transport the marked actions and conjugate sectors along the same histories. -/
section
open GaugeStatements.Moving
/-- The actual defect compression has the rectangular pairing. In any such coordinates the action implementing the left and right transformations is
unique. Its image is the faithful group, with the six-element kernel measured on the special-unitary cover. -/
def MarkedRepresentation (D : Submodule ℂ WindowOperator) : Prop := (∃ e : D ≃ₗ[ℂ] Matrix32, ∀ X Y, pairing X.val Y.val = pairing32 (e X) (e Y)) ∧ ∀ e
    : D ≃ₗ[ℂ] Matrix32, ∃ ρ : Unit32 →* (D ≃ₗ[ℂ] D), (∀ G X, e (ρ G X) = action32 G (e X)) ∧ (∀ σ : Unit32 →* (D ≃ₗ[ℂ] D), (∀ G X, e (σ G X) =
    action32 G (e X)) → σ = ρ) ∧ ρ.ker = representation32.ker ∧ Nonempty (ρ.range ≃* (SMProduct ⧸ smRepresentation.ker))
/-- One group element acts in both orientations and on every recorded history. The closed unitary uses the parent at that node. The same generator
curve works simultaneously at all nodes and for all three spatial marks. -/
def ActionsAlongHistories (V : ParentDirections) (hV : UnitaryDirections V) (g : EventRepresentation) : Prop := (∀ (s : Fin 4) (hs : s ≠ 0) (G : Unit32), let T := (pairHom s hs G).val;
    (∀ X, act (barred T) (linkUpper (markedMatrix s X)) = linkUpper (markedMatrix s (action32 G X))) ∧ (∀ X, act (barred T) (linkLower (markedMatrix s X)ᴴ) = linkLower (markedMatrix s (action32 G X))ᴴ) ∧ ∀ k j, let B := fun i => adjointAction T (doubleWindow (childWindow V k j i));
    let C := linkRecordInclusion (V k j);
    let S := applyRecord (V k j) (hV k j) s hs G;
    S.val * C = C * barred T ∧ (∀ d (l : Word d) n, GaugeHistory.RecordedMatch V hV k j S (barred T) (g.events d l n)) ∧ (∀ X, S.val *ᵥ matrixRecord (V k j) s X = matrixRecord (V k j) s (action32 G X)) ∧ ∀ μ ν X, C *ᵥ vec (act (plaquetteDefect (B μ) (B ν)) (linkUpper (markedMatrix s (action32 G X)))) = S.val *ᵥ (C *ᵥ vec (linkUpper (act (windowDefect V k j μ ν) (markedMatrix s X))))) ∧ ∀ h : Generators32, ∃ γ : Multiplicative ℝ →* Unit32, ∀ k j (s : Fin 4) (hs : s ≠ 0) (X : Matrix32), HasDerivAt (fun t : ℝ => (applyRecord (V k j) (hV k j) s hs (γ (Multiplicative.ofAdd t))).val *ᵥ matrixRecord (V k j) s X) (matrixRecord (V k j) s (generatorAction32 h X)) 0
/-- The relative circle commutes with each recorded advance. Its Hermitian generator resolves every sector. Adjunction reverses charge and takes a
sector to its unique conjugate with the same quadratic operator. -/
def ChargeAlongHistories (V : ParentDirections) : Prop := (∀ k j u, relativeRecordAction u * linkRecordInclusion (V k j) = linkRecordInclusion (V k j)
    * relativeLinkAction u) ∧ (∀ k j μ u, Commute (relativeLinkAction u) (linkStep V k j μ)) ∧ (∀ k j u, IsNeutral V k j (relativeLinkAction u) ∧ ∀ N,
    IsNeutral V k j N → Commute (relativeLinkAction u) N) ∧ (∀ u X, act (relativeLinkAction u) (linkUpper X) = linkUpper ((u : ℂ) • X) ∧ act
    (relativeLinkAction u) (linkLower Xᴴ) = linkLower (((u : ℂ) • X)ᴴ)) ∧ HasDerivAt (fun t : ℝ => relativeLinkAction (GaugeStatements.phase t))
    (Complex.I • relativeLinkCharge) 0 ∧ relativeLinkCharge.IsHermitian ∧ ∀ k j (c : TypeAt V k j), Commute relativeLinkCharge (linkedType c.val) ∧ (∀
    y : ℝ, ∃! P : LinkAction, IsProjection P ∧ ∀ x : (LinkIndex × LinkIndex) → ℂ, P *ᵥ x = x ↔ linkedType c.val *ᵥ x = x ∧ relativeLinkCharge *ᵥ x =
    (y : ℂ) • x) ∧ ∃! d : TypeAt V k j, d.val = conjugateProjection c.val ∧ c.val = conjugateProjection d.val ∧ sectorQuadratic V k j d =
    sectorQuadratic V k j c ∧ ∀ X (y : ℝ), act (linkedType c.val) X = X → act relativeLinkCharge X = (y : ℂ) • X → act (linkedType d.val) Xᴴ = Xᴴ ∧
    act relativeLinkCharge Xᴴ = (-y : ℂ) • Xᴴ
/-- The same parent table supplies the complete marked spaces, group image, 8 + 3 + 1 generators, detected kernels, canonical sectors, spectra and
conjugates. All claims refer to the recovered records, including at the root. -/
def ParticlePackage (P : (k : ℕ) → Word k → Arc) : Prop :=
  let V := rowParents P
  CanonicalDefectDecomposition V ∧ Matched.DetectsAction V ∧ DetectsGenerators V ∧ (∀ k j, defectSpace V k j = ⊤ ∧ ∀ s : Fin 4, s ≠ 0 → MarkedComplete V k j s ∧ MarkedRepresentation (markedCompression (defectSpace V k j) s)) ∧ Nonempty (Faithful32 ≃* (SMProduct ⧸ smRepresentation.ker)) ∧
  Nonempty (smRepresentation.ker ≃* Multiplicative (ZMod 6)) ∧ Module.finrank ℝ (hermitianTrace (ι := Fin 3)).ker = 8 ∧ Module.finrank ℝ (hermitianTrace (ι := Fin 2)).ker = 3 ∧ Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1 ∧ ChargeAlongHistories V ∧
  ∃ hV : UnitaryDirections V, ActionsAlongHistories V hV (rowGeometry P)
/-- Transfer G017, G030, G031, G033 and G034 to the very histories supplying the field law. The earlier arc result about the defect space is local in
the parent, so applying it here requires no stationarity of the whole table. -/
theorem particles_of_coupled (P : (k : ℕ) → Word k → Arc) (h : Coupled P) : ParticlePackage P := by sorry
end
/-- The field identity holds on the actual competitor's own parent and event map. A competing tensor table with any different component has a
weight-one event witness. -/
theorem replay_field (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (hy : Tested (Y f)) (t : Trial A B I) (ht : Replays Y f t) : let V := t.2.2.2.1;
    let g := t.2.2.2.2;
    FieldIdentity V g ∧ ∀ F : (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix, F ≠ leafEinstein g → ∃ (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (ρ : Operator (Word L × Copies SourceIndex 0)) (α β : Fin 4), let x := g.events k j L;
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ eventWeight L 0 ρ x {x η} = 1 ∧ snapshotValue L 0 ρ x (fun u => (F k j L u α β : ℂ)) (x η) ≠ snapshotValue L 0 ρ x (fun u => (leafSource V g k j L u α β : ℂ)) (x η) := by sorry
/-- Necessity and uniqueness on one history. Existence, all levels, coupled sectors and reciprocal decoding refer to one table. Any nonempty solution
relation, including a PDE, has that same image when its solutions reproduce the measured experiment. -/
def JointConclusion.{v} (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable) (f : List A → QState B) : Prop :=
  (∃ t : Trial A B I, Replays Y f t) ∧ ∃! P, Coupled P ∧ ParticlePackage P ∧
    (∀ t : Trial A B I, Replays Y f t → FourWay t.2.1 t.2.2.1 (rowParents P) ∧ intrinsicRead t = some (decoded P) ∧ FieldIdentity t.2.2.2.1 t.2.2.2.2) ∧
    (∀ Q, (∀ k j, (phaseReading (column (Q k j)))⁻¹ = (phaseReading (column (P k j)))⁻¹) ↔ decoded Q = decoded P) ∧
    ∀ (D : Type v) (Solves : D → Prop) (present : D → Trial A B I), (∃ d, Solves d) → (∀ d, Solves d → Replays Y f (present d)) → ∀ v, (∃ d, Solves d ∧ intrinsicRead (present d) = v) ↔ v = some (decoded P)
/-- The measured data characterize the joint conclusion. The converse uses existence. An empty candidate class cannot certify uniqueness. -/
theorem joint_iff (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable)
    (f : List A → QState B) : JointConclusion I Y f ↔ Tested (Y f) := by sorry
/-! ## One compatible direction per parent supplies all four branches. D034 is the local frame advance and appended outcome. -/
/-- The original compatible ensemble realizes the entire parent family in a single stationary update. The unused column belongs to the window
representation. At each history one completion supplies the parent before the four outcomes are taken. The same parent supplies the blank blocks and
the recursive frames. -/
def EnsembleOrigin (V : ParentDirections) : Prop := ∃ hV : UnitaryDirections V, BoundaryV2.ClosedEnsembleFrameFamily (recursiveBranchFrames V hV) ∧ (∀
    k j, IsMatrixUnitary (closedDilation (V k j)) ∧ (∑ μ, measurementEffect (V k j) μ) = 1 ∧ ∀ μ, dilationBlock (closedDilation (V k j)) μ 0 =
    recordedBlock (V k j) μ ∧ BoundaryV2.frameWindowAlignment (recursiveBranchFrames V hV) (k+1) (wordSourceEquiv (k+1) (j,μ)) = childWindow V k j μ)
    ∧ ∀ (S : Submodule ℂ (positionHilbert WindowIndex)) (i : WindowIndex), (∀ y ∈ S, y i = 0) → ∀ U : HSColumns WindowIndex ≃ₗᵢ[ℂ] HSColumns
    WindowIndex, ∃ direction : BoundaryV2.CompatibleCompletion S U → positionHilbert WindowIndex ≃ₗᵢ[ℂ] positionHilbert WindowIndex, (∀ X,
    (BoundaryV2.ensembleAction direction).symm (BoundaryV2.ensembleAction direction X) = X) ∧ ∀ k j, ∃ s, direction s =
    BoundaryV2.matrixUnitaryDirection (V k j) (hV k j) ∧ (∀ X, (U.symm (s.val X)) i = direction s (X i)) ∧ ∀ μ, BoundaryV2.derivedChildWindow
    (sourceWindowFamily V hV) k (wordSourceEquiv k j) μ = childWindow V k j μ
/-- S.II.2 and S.IV.0 apply to every unitary parent family, including grade zero. Reuse the compatible completion theorem and its recursively aligned
endpoints. -/
theorem ensemble_origin (V : ParentDirections) (hV : UnitaryDirections V) : EnsembleOrigin V := by sorry
/-- D033. Every coherent history block lies in the receiving unit corner. The off-diagonal coefficients retain history coherence. At length zero the
corner is the initial projection of trace one. -/
theorem record_corner (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (n : ℕ) (η ξ : Word n) : omegaBlock V k j n η ξ =
    (omegaBlock V k j n η ξ).trace • pauliLine 0 := by sorry
/-- D033–D034. At every root and length the coherent record has rank one. The nonnegative weights sum to one and adding a final branch preserves each
prefix after summation. Every diagonal block is fixed even at weight zero. Only a positive-weight label is normalized as a conditional state. -/
theorem conditional_measurement (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (n : ℕ) : (Omega V k j n).PosSemidef ∧ (Omega V
    k j n).trace = 1 ∧ (Omega V k j n).rank = 1 ∧ (∑ η, historyWeight V k j n η) = 1 ∧ ∀ η : Word n, 0 ≤ historyWeight V k j n η ∧ (∑ μ : Fin 4,
    historyWeight V k j (n+1) (η,μ)) = historyWeight V k j n η ∧ omegaBlock V k j n η η = (historyWeight V k j n η : ℂ) • pauliLine 0 ∧ (0 <
    historyWeight V k j n η → conditionalRecord V k j n η = pauliLine 0) := by sorry
/-- D033 in the same positive functional definition as representation_chain. Both continuation indices enter the expectation, including off-diagonal
records. -/
def recordState (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) : QState (Operator (Word n × WindowIndex)) :=
  ⟨{ toFun := fun X => Matrix.trace (X * Omega V k j n)
     map_add' := fun X Y => by rw [Matrix.add_mul, Matrix.trace_add]
     map_smul' := fun c X => by rw [Matrix.smul_mul, Matrix.trace_smul]; rfl },
   by simpa using Omega_trace V hv k j n,
   fun X => by
     change 0 ≤ Matrix.trace (Xᴴ * X * Omega V k j n)
     rw [Matrix.trace_mul_cycle,Matrix.trace_mul_cycle]
     exact ((Omega_positive V hv k j n).mul_mul_conjTranspose_same X).trace_nonneg⟩
/-- Equality on the entire record algebra is equivalent to equality of the coherent density. A single matrix unit reads each entry, including those
between distinct histories. -/
theorem recordState_iff (V W : ParentDirections) (hv : UnitaryDirections V) (hw : UnitaryDirections W) (k : ℕ) (j : Word k) (n : ℕ) : recordState V hv
    k j n = recordState W hw k j n ↔ Omega V k j n = Omega W k j n := by sorry
/-- G008 to G012. Read all four blank-register blocks from the parent's one dilation. Reassemble their complex amplitudes before applying the
comparison to the four D032 inputs. -/
def fromDilation (V : ParentDirections) : ChildTable := fun k j => PalomarChallenge.liftWindow k (assemble (fun μ => dilationBlock (closedDilation (V
    k j)) μ 0)) * childInputs k j
/-- All unitary parent families supply the D019 dilation, the C028 complete effects and the same aligned comparison on the four children. No
adjustable algebra queries occur. -/
theorem dilation_forces (V : ParentDirections) (hv : UnitaryDirections V) : (∀ k j, IsMatrixUnitary (closedDilation (V k j)) ∧ (∀ μ, dilationBlock
    (closedDilation (V k j)) μ 0 = recordedBlock (V k j) μ) ∧ (∀ μ, measurementEffect (V k j) μ = (V k j)ᴴ * pauliLine μ * V k j ∧ (measurementEffect
    (V k j) μ).PosSemidef ∧ IsProjection (measurementEffect (V k j) μ)) ∧ (∑ μ, measurementEffect (V k j) μ) = 1) ∧ fromDilation V = childOutputs V 0
    := by sorry
/-- The measured test has an exact meaning for the original dilation. The Gram and right-inverse requirements are discharged by the child resolution.
An ordered event realization supplies the loop, leaving only the marked entries to check. -/
theorem dilation_test_iff (V : ParentDirections) (hv : UnitaryDirections V) : Tested (fromDilation V) ↔ (∃ g, Fits (columns V) V g) ∧ ∀ k j,
    MarkedTest (V k j) := by sorry
/-! ## Recover the closed measurement from the unitary parent family. -/
/-- The closed ensemble, all four recording effects and D033–D034 at every grade. The input includes the operation, including its complex blocks. No
marked entry, curvature, spectral value or coupling coefficient is included. -/
def ClosedMeasurement (V : ParentDirections) : Prop := EnsembleOrigin V ∧ (∀ k j μ, measurementEffect (V k j) μ = (V k j)ᴴ * pauliLine μ * V k j ∧
    (measurementEffect (V k j) μ).PosSemidef ∧ IsProjection (measurementEffect (V k j) μ)) ∧ ∀ k j n, (Omega V k j n).PosSemidef ∧ (Omega V k j
    n).trace = 1 ∧ (Omega V k j n).rank = 1 ∧ (∑ η, historyWeight V k j n η) = 1 ∧ ∀ η : Word n, 0 ≤ historyWeight V k j n η ∧ (∑ μ : Fin 4,
    historyWeight V k j (n+1) (η,μ)) = historyWeight V k j n η ∧ omegaBlock V k j n η η = (historyWeight V k j n η : ℂ) • pauliLine 0 ∧ (0 <
    historyWeight V k j n η → conditionalRecord V k j n η = pauliLine 0)
/-- Measurement follows from the compatible unitary parent construction. The converse reads the parent unitarity carried by EnsembleOrigin. -/
theorem closed_measurement_iff (V : ParentDirections) : ClosedMeasurement V ↔ UnitaryDirections V := by sorry
/-! ## Test a free tensor prediction against every event probe on the histories actually represented. -/
section
variable {D : Type*} (Y : (List A → QState B) → ChildTable) (Solves : (List A → QState B) → D → Prop) (Presents : (List A → QState B) → D → Trial A B
    I → Prop) (F : (List A → QState B) → D → Trial A B I → (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)
/-- On each tested replay, a prediction differs from the Einstein table iff a positive trace-one probe separates it from the intrinsic source at an
event of weight one. The witness uses the same history, solution and presentation. -/
theorem law_counterprediction_iff : ∀ f d t, Solves f d → Presents f d t → Tested (Y f) → Replays Y f t → let V := t.2.2.2.1;
    let g := t.2.2.2.2;
    F f d t ≠ leafEinstein g ↔ ∃ (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (ρ : Operator (Word L × Copies SourceIndex 0)) (α β : Fin 4), let x := g.events k j L;
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ eventWeight L 0 ρ x {x η} = 1 ∧ snapshotValue L 0 ρ x (fun u => (F f d t k j L u α β : ℂ)) (x η) ≠ snapshotValue L 0 ρ x (fun u => (leafSource V g k j L u α β : ℂ)) (x η) := by sorry
/-- An arbitrary solution relation, including one defined by PDEs, can have many solutions per history and many presentations per solution. On its
tested replays, passing every positive-weight source comparison is equivalent to predicting each trial's own Einstein table. Solutions without such a
presentation are outside both tests. With no tested replay both universal statements are vacuous. -/
theorem law_predictions_iff : (∀ f d t, Solves f d → Presents f d t → Tested (Y f) → Replays Y f t → ∀ k j L, AgreeOnEvents (t.2.2.2.2.events k j L)
    (F f d t k j L) (leafSource t.2.2.2.1 t.2.2.2.2 k j L)) ↔ ∀ f d t, Solves f d → Presents f d t → Tested (Y f) → Replays Y f t → F f d t =
    leafEinstein t.2.2.2.2 := by sorry
end
/-! ## Require a solution and test every solution on the supplied state history and G008 columns. -/
section
variable {D : Type*} (f : List A → QState B) (C : ExclusionChain.Data)
variable (Solves : D → Prop) (present : D → Trial A B I) (F : D → (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)
/-- An implementation supplies the state history, advances, and ordered readings of the complex G008 blocks. The blocks are data of the measuring
operation. -/
def ImplementsColumns (t : Trial A B I) : Prop := t.1.2.1.answer t.1.2.2 = f ∧ Advances t.2.1 t.2.2.1 ∧ Fits C t.2.2.2.1 t.2.2.2.2
/-- Fixed coherent records force the child responses on every implementation. The measurement itself supplies the comparison, without choosing a
sampling schedule. -/
theorem replay_of_columns (t : Trial A B I) (h : ImplementsColumns f C t) : Replays (fun _ => fromDilation (ExclusionChain.decoded C)) f t := by sorry
/-- Acceptance at one input requires a solution and checks every solution of a candidate law, including a PDE. The marked amplitudes are a separate
test on the recording. The tensor prediction is free and is compared with the independently defined source. -/
def LawAccepted : Prop := (∃ d, Solves d) ∧ (∀ k j, MarkedTest (ExclusionChain.decoded C k j)) ∧ ∀ d, Solves d → ImplementsColumns f C (present d) ∧ ∀
    k j L, AgreeOnEvents ((present d).2.2.2.2.events k j L) (F d k j L) (leafSource (present d).2.2.2.1 (present d).2.2.2.2 k j L)
/-- The output includes the law's own predicted tensor on every solution. One table of ordered parents supplies the geometry, coupled sectors and
reciprocal reading for all of them. -/
def LawImage : Prop := (∃ d, Solves d) ∧ ∃! P, Coupled P ∧ ParticlePackage P ∧ (∀ Q, (∀ k j, (phaseReading (column (Q k j)))⁻¹ = (phaseReading (column
    (P k j)))⁻¹) ↔ decoded Q = decoded P) ∧ ∀ d, Solves d → ImplementsColumns f C (present d) ∧ FourWay (present d).2.1 (present d).2.2.1 (rowParents
    P) ∧ ((present d).2.2.2,F d) = decoded P
/-- A nonempty law passes the measured tests iff all its solutions have the one coupled image. No field equation, particle list, agreed prediction or
solvability is assumed. This equivalence does not assert that every history has a marked recording. -/
theorem measured_law_iff : LawAccepted f C Solves present F ↔ LawImage f C Solves present F := by sorry
end
/-! ## Four unitary inputs determine the complete recording channel and the ordered representative. -/
/-- Four incoming unitary directions. Each spatial direction has nonzero overlap with the identity, linking its phase to the same reference. -/
def probeInput (μ : Fin 4) : Operator (Fin 2) := if μ = 0 then 1 else ((Real.sqrt 2 : ℂ)⁻¹) • (1 + Complex.I • pauli μ)
/-- All four comparisons use directions in the original two-copy unitary group. -/
theorem probeInput_unitary (μ : Fin 4) : IsMatrixUnitary (probeInput μ) := by sorry
/-- The identity overlaps every input. Consequently a comparison of output rays cannot choose a different scalar for each incoming direction. -/
theorem probeInput_overlap (μ : Fin 4) : star (vec (probeInput 0)) ⬝ᵥ vec (probeInput μ) ≠ 0 := by sorry
/-- Agreement on the four inputs implies agreement on every incoming operator, by the original Pauli span theorem. -/
theorem probeInput_ext {X Y : Matrix (Fin 4 × WindowIndex) WindowIndex ℂ} (h : ∀ μ, X *ᵥ vec (probeInput μ) = Y *ᵥ vec (probeInput μ)) : X = Y := by
    sorry
/-- Four probes with nonzero overlap against the first fix a single common phase. The two recording isometries can have arbitrary input and output
dimensions. -/
theorem shared_phase {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] (C D : Matrix κ ι ℂ) (hc : Cᴴ * C = 1) (hd : Dᴴ * D = 1) (v : Fin 4 → ι → ℂ)
    (hn : ∀ μ, star (v 0) ⬝ᵥ v μ ≠ 0) (h : ∀ μ, Matrix.vecMulVec (C *ᵥ v μ) (star (C *ᵥ v μ)) = Matrix.vecMulVec (D *ᵥ v μ) (star (D *ᵥ v μ))) : ∃ c :
    ℂ, star c * c = 1 ∧ ∀ μ, C *ᵥ v μ = c • (D *ᵥ v μ) := by sorry
/-- Trace duality and polarization identify equality of the full matrix actions with equality of every output expectation for every normalized
positive input state. -/
theorem state_channel_iff {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (C D : Matrix κ ι ℂ) : (∀ (ρ : Operator ι), C * ρ * Cᴴ
    = D * ρ * Dᴴ) ↔ ∀ (ω : QState (Operator ι)) (X : Operator κ), ω.val (Cᴴ * X * C) = ω.val (Dᴴ * X * D) := by sorry
/-- The ordered four-block column is the blank-input restriction of the unitary dilation. -/
theorem closedColumn_isometry (V : WindowOperator) (hv : IsMatrixUnitary V) : (closedColumn V)ᴴ * closedColumn V = 1 := by sorry
/-- Compare the complete joint outputs of the four normalized input corners, retaining off-diagonal entries between different recording labels. -/
def SameProbes (V W : WindowOperator) : Prop := ∀ μ, closedColumn V * normalizedCorner (probeInput μ) * (closedColumn V)ᴴ = closedColumn W *
    normalizedCorner (probeInput μ) * (closedColumn W)ᴴ
/-- On unitary windows the four output states determine exactly one common scalar phase relating the two operators. The four branches remain part of a
single column. -/
theorem probe_phase_iff (V W : WindowOperator) (hv : IsMatrixUnitary V) (hw : IsMatrixUnitary W) : SameProbes V W ↔ ∃ c : ℂ, star c * c = 1 ∧ V = c •
    W := by sorry
/-- Four coherent inputs are equivalent to testing the joint recording against every normalized positive functional on the input algebra and every
output observable. -/
theorem probe_states_iff (V W : WindowOperator) (hv : IsMatrixUnitary V) (hw : IsMatrixUnitary W) : SameProbes V W ↔ ∀ (ω : QState (Operator
    WindowIndex)) (X : Operator (Fin 4 × WindowIndex)), ω.val ((closedColumn V)ᴴ * X * closedColumn V) = ω.val ((closedColumn W)ᴴ * X * closedColumn
    W) := by sorry
/-- The temporal entry supplies the phase correction on the orbit of an original parent. -/
def alignedParent (V : WindowOperator) : WindowOperator := star (markedPauliCoordinates V 0 0) • V
/-- Comparison with an original parent recovers its representative. The competing window has no supplied phase, signs or arc parameter. -/
theorem probe_recovery (p : Arc) (V : WindowOperator) (hv : IsMatrixUnitary V) : SameProbes V (parent p 0 ()) ↔ alignedParent V = parent p 0 () := by
    sorry
/-- The phase correction is invariant under replacement by any unitary representative of the same recording channel, including before the ordered
entries are checked. -/
theorem aligned_invariant (V W : WindowOperator) (hv : IsMatrixUnitary V) (hw : IsMatrixUnitary W) (h : SameProbes V W) : alignedParent V =
    alignedParent W := by sorry
/-- These products compare recording amplitudes with the temporal amplitude. They can be tested on any representative, without specifying a parent
parameter. -/
def RecordingPattern (V : WindowOperator) : Prop := let M := markedPauliCoordinates V;
    let r := fun i j => star (M 0 0) * M i j;
    (r 0 0).re = 1 ∧ (r 1 2).re = 1 ∧ (r 3 3).re = 1 ∧ 0 < (r 2 1).re ∧ 0 < (r 2 1).im
/-- Relative products recover the original entry criterion after the temporal correction. -/
theorem pattern_iff (V : WindowOperator) : RecordingPattern V ↔ MarkedTest (alignedParent V) := by sorry
/-- Relative entry data characterize the recording channels of the original parents. Existence and uniqueness of the parameter follow together. -/
theorem recording_pattern_iff (V : WindowOperator) (hv : IsMatrixUnitary V) : RecordingPattern V ↔ ∃! p : Arc, SameProbes V (parent p 0 ()) := by
    sorry
/-- When the ordered representative is unitary, its equality is a complete comparison of the recording channels. No entry or quadrant condition is
needed for this step. -/
theorem aligned_complete (V W : WindowOperator) (hv : IsMatrixUnitary V) (hw : IsMatrixUnitary W) (hu : IsMatrixUnitary (alignedParent V)) (e :
    alignedParent V = alignedParent W) : SameProbes V W := by sorry
/-- Linear reconstruction commutes with the temporal correction before any entry test. -/
theorem decode_aligned (V : WindowOperator) (hv : IsMatrixUnitary V) : decode (closedColumn (alignedParent V)) = alignedParent V := by sorry
/-- Correct the representative at each configuration before reading the ordered entries. The underlying words and suffix levels are unchanged. -/
def alignedDirections (V : ParentDirections) : ParentDirections := fun k j => alignedParent (V k j)
/-- The linear parent decoder recovers the corrected directions at every level. -/
theorem decode_directions (W : ParentDirections) (hw : UnitaryDirections W) : ExclusionChain.decoded (columns (alignedDirections W)) =
    alignedDirections W := by sorry
/-- Only the parent representatives change. The state realization, supports, advances and event map remain those of the given solution. -/
def alignedTrial (t : Trial A B I) : Trial A B I := (t.1,t.2.1,t.2.2.1,alignedDirections t.2.2.2.1,t.2.2.2.2)
/-! ## One coupled construction for all solutions of every passing law. -/
variable {D : Type*} (f : List A → QState B) (W : ParentDirections)
/-- A candidate gives its own windows. Compare the four output states at every parent and test the ordered geometry of its corrected representatives.
-/
def ProbeImplementation (t : Trial A B I) : Prop := let V := t.2.2.2.1;
    t.1.2.1.answer t.1.2.2 = f ∧ Advances t.2.1 t.2.2.1 ∧ UnitaryDirections V ∧ (∀ k j, SameProbes (V k j) (W k j)) ∧ Fits (columns (alignedDirections V)) (alignedDirections V) t.2.2.2.2
/-- The four joint recordings recover exactly the complex columns needed by the existing geometric reconstruction. The rival supplies no arc
parameter. -/
theorem probe_implementation_iff (hw : UnitaryDirections W) (t : Trial A B I) : ProbeImplementation f W t ↔ UnitaryDirections t.2.2.2.1 ∧
    ImplementsColumns f (columns (alignedDirections W)) (alignedTrial t) := by sorry
variable (Solves : D → Prop) (present : D → Trial A B I) (F : D → (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)
/-- A law is any solution predicate, including one given by PDEs. Require existence, the relative products of the input recording, and agreement on
every solution at every event of positive weight. Both the geometry and the prediction are tested. -/
def RecordingAccepted : Prop := (∃ d, Solves d) ∧ UnitaryDirections W ∧ (∀ k j, RecordingPattern (W k j)) ∧ ∀ d, Solves d → ProbeImplementation f W
    (present d) ∧ ∀ k j L, AgreeOnEvents ((present d).2.2.2.2.events k j L) (F d k j L) (leafSource (alignedDirections (present d).2.2.2.1) (present
    d).2.2.2.2 k j L)
/-- Necessity and uniqueness for the given history and recorded transition. All solutions have the same coupled image and reciprocal decoding. No
candidate is given the recovered columns, field coefficients or particle representations. -/
theorem recording_law_iff : RecordingAccepted f W Solves present F ↔ ClosedMeasurement W ∧ (∀ d, Solves d → ClosedMeasurement (present d).2.2.2.1) ∧
    LawImage f (columns (alignedDirections W)) Solves (fun d => alignedTrial (present d)) F := by sorry
/-- Input criteria use unitary windows, relative recording data and the existence of ordered event readings. All parents are tested, starting at the
empty word. -/
def RecordingDomain : Prop := UnitaryDirections W ∧ (∀ k j, RecordingPattern (W k j)) ∧ ∃ g, Fits (columns (alignedDirections W)) (alignedDirections
    W) g
/-- Equivalently, one table matches the complete probe states and passes the successive-window loop. The table is unique across all histories and all
candidate laws. -/
theorem recording_table_iff : RecordingDomain W ↔ ClosedMeasurement W ∧ ∃! P, (∀ k j, SameProbes (W k j) (rowParents P k j)) ∧ LoopTest P := by sorry
/-- Every original arc gives the required recording, including the root. The successive loop follows from the original geometry theorem. -/
theorem original_recording (p : Arc) : RecordingDomain (parent p) := by sorry
/-- Equivalent recording channels give identical law tests. Replacing representatives can vary from parent to parent without changing the ordered
event comparison. -/
theorem recording_invariance (V : ParentDirections) (hv : UnitaryDirections V) (hw : UnitaryDirections W) (h : ∀ k j, SameProbes (V k j) (W k j)) :
    RecordingAccepted f V Solves present F ↔ RecordingAccepted f W Solves present F := by sorry
/-- The state history is arbitrary. Combining its canonical realization with the support advances constructs a trial for every recording in the
domain. -/
theorem domain_implementation (I : Type) [Infinite I] (h : RecordingDomain W) :
    ∃ t : Trial A B I, ProbeImplementation f W t := by sorry
/-- One parameter table serves every solution predicate, including PDEs. Existence of trials prevents vacuity. Each law must admit a solution and
every solution must realize the recording and predict the same decoded tensor and coupled sectors. -/
def CommonImage.{v} (I : Type) [Infinite I] (P : (k : ℕ) → Word k → Arc) : Prop :=
  (∀ k j (ω : QState (Operator WindowIndex)) (X : Operator (Fin 4 × WindowIndex)),
    ω.val ((closedColumn (W k j))ᴴ * X * closedColumn (W k j)) =
    ω.val ((closedColumn (rowParents P k j))ᴴ * X * closedColumn (rowParents P k j))) ∧
  Coupled P ∧ ParticlePackage P ∧
  (∀ Q, (∀ k j, (phaseReading (column (Q k j)))⁻¹ =
      (phaseReading (column (P k j)))⁻¹) ↔ decoded Q = decoded P) ∧
  (∃ t : Trial A B I, ProbeImplementation f W t) ∧
  ∀ (E : Type v) (S : E → Prop) (t : E → Trial A B I)
    (G : E → (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix),
    RecordingAccepted f W S t G ↔ (∃ d, S d) ∧ ∀ d, S d →
      ProbeImplementation f W (t d) ∧
      FourWay (t d).2.1 (t d).2.2.1 (rowParents P) ∧
      ((alignedTrial (t d)).2.2.2,G d) = decoded P
/-- Main challenge. Starting with any history of quantum states, the input tests are equivalent to existence of one common coupled image for all
passing laws. The parameter is recovered before quantifying over those laws. -/
theorem recording_uniqueness.{v} (I : Type) [Infinite I] :
    RecordingDomain W ↔ ClosedMeasurement W ∧ ∃! P, CommonImage.{v} f W I P := by sorry
end
end PalomarChallenge.Uniqueness.Joint
