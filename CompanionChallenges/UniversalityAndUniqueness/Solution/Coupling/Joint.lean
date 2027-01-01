module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.OrderedCoupling
@[expose] public section

/-!
# Criterion for the joint conclusion

FullQuestion separates two proof obligations. Each qualifying history must admit a
realization. Every realization must have the four-way refinement and the same coupled
output under consistent decoding. The criterion full_question_iff identifies the tests
needed to prove this for a specified class of realizations.

Theorem coupled_law_criterion in Solution/PriorResults.lean relates this
classification to the four child responses and the solutions of arbitrary laws.
Theorem joint_iff in JointCriterion.lean tests the concrete construction.
-/

namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
open AdmissionAudit WindowExhaustion
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- State representation. Every normalized positive state history with the stated
initial value has a transition implementation with memory. All reachable
separated implementations of the same history are uniquely related.
This is the arbitrary-answer theorem of 9600968 specialized to states. -/
theorem state_representation {A B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] (S : Type*)
    (ω : {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)})
    (f : List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) :
    let Ω := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}
    f [] = ω ↔
      (∃ step : (List A × Ω) → A → (List A × Ω),
        (Machine.mk Prod.snd step).answer ([],ω) = f) ∧
      (canonical f).answer (point f []) = f ∧
      (canonical f).Reachable (point f []) ∧ (canonical f).Separated ∧
      ∀ (M : Machine A Ω S) (r : S), M.Reachable r → M.Separated →
        (M.answer r = f ↔ ∃! e, M.Relabels (canonical f) r (point f []) e) := by
  intro Ω
  exact ⟨fun h => ⟨(state_history_iff ω f).mp h,functional_history_representation S f⟩,
    fun h => (state_history_iff ω f).mpr h.1⟩

/-- Inverse decoding at every history determines one whole parameter
table. Equality transports every event map, marked sector and fibre sum.
No inverse of the map from words to events is taken. -/
theorem reciprocal_table_iff (P Q : (k : ℕ) → Word k → Arc) :
    (∀ k j, (phaseReading (column (Q k j)))⁻¹ =
      (phaseReading (column (P k j)))⁻¹) ↔ Q = P := by
  constructor
  · intro h
    funext k j
    have atNode := (reciprocal_chart_iff (P k j) (parent (Q k j),geometry (Q k j))).mp
      ⟨Q k j,h k j,(matches_iff _ _).mpr rfl⟩
    apply parameter_unique
    exact congrArg (fun U : ParentDirections × EventRepresentation => columns U.1 0 ()) atNode
  · rintro rfl k j
    rfl

/-- Test a consistently decoded reciprocal description of the same
complete records, allowing a different parameter at every history.
The original stationary chart is used at each node. -/
theorem decoded_pair_iff (P : (k : ℕ) → Word k → Arc)
    (U : ParentDirections × EventRepresentation) :
    (∃ Q : (k : ℕ) → Word k → Arc, LoopTest Q ∧
      (∀ k j, (phaseReading (column (Q k j)))⁻¹ =
        (phaseReading (column (P k j)))⁻¹) ∧ Fits (columns (rowParents Q)) U.1 U.2) ↔
      LoopTest P ∧ U = (rowParents P,rowGeometry P) := by
  constructor
  · rintro ⟨Q,hq,he,hfit⟩
    have ep := (reciprocal_table_iff P Q).mp he
    subst Q
    obtain ⟨a,b⟩ := ExclusionChain.unique hfit (fit_from_loop P hq)
    exact ⟨hq,Prod.ext a b⟩
  · rintro ⟨hp,rfl⟩
    exact ⟨P,hp,fun _ _ => rfl,fit_from_loop P hp⟩

/-- The transition retains the same support and direction at every grade.
The advance is a conclusion about the supplied map, which starts as an
arbitrary function. The initial line and forward span are explicit. -/
def Advances {I : Type} [Infinite I] (S : ℕ → FiniteSupport I)
    (move : ℕ → positionHilbert I → positionHilbert I) : Prop :=
  (S 0).space = initialSupport I ∧
  ∃ r : ∀ k, SupportAdvance (S k),
    (∀ k x, (r k).direction x = move k x) ∧
    ∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction

/-- For generated unitary moves the earlier retention and innovation
criterion supplies a test for the existence of the advances. No copy
action or support rank is an input to this equivalence. -/
theorem advances_iff {I : Type} [Infinite I] (S : ℕ → FiniteSupport I)
    (U : ℕ → positionHilbert I ≃ₗᵢ[ℂ] positionHilbert I)
    (hg : ∀ k, BoundaryV2.InheritedAction.Generated (S k).space (U k)) :
    Advances S (fun k => U k) ↔
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (U k)) ∧
      ∀ k, BoundaryV2.InheritedAction.RetainedQuestions
        (stdOrthonormalBasis ℂ (S k).space) (U k) ∧ innovation (S k).space (U k) ≠ 0 := by
  have criterion (k : ℕ) := admitted_iff (S k).space
    (stdOrthonormalBasis ℂ (S k).space) (U k) (hg k)
  constructor
  · rintro ⟨h,r,e,n⟩
    have eq (k : ℕ) : (r k).direction = U k := by ext x : 1; exact e k x
    exact ⟨h,fun k => by rw [n k,eq k],fun k => (criterion k).mp ⟨r k,eq k⟩⟩
  · rintro ⟨h,n,t⟩
    choose r e using fun k => (criterion k).mpr (t k)
    exact ⟨h,r,fun k x => by rw [e k],fun k => by rw [e k,n k]⟩

/-- The refinement conclusion at a decoded family. The same measured
direction acts on the given chain. All four children use the common parent. -/
def FourWay {I : Type} [Infinite I] (S : ℕ → FiniteSupport I)
    (move : ℕ → positionHilbert I → positionHilbert I) (V : ParentDirections) : Prop :=
  Advances S move ∧
  (∀ k, Module.finrank ℂ (S k).space = 2^k ∧
        Module.finrank ℂ (Module.End ℂ (S k).space) = 4^k) ∧
  AmbientWindowRealization I S V ∧ Matched.AllRecordUnitaries I S ∧
  ∀ k j μ, alignedChild V k j μ = PalomarChallenge.liftWindow k (childWindow V k j μ)

/-- The earlier chain induction and recursive factorization work on the
same implementation, including the empty word. -/
theorem four_way {I : Type} [Infinite I] (S : ℕ → FiniteSupport I)
    (move : ℕ → positionHilbert I → positionHilbert I) (h : Advances S move)
    (V : ParentDirections) (hv : UnitaryDirections V) : FourWay S move V := by
  refine ⟨h,?_⟩
  obtain ⟨b,r,_,n⟩ := h
  exact ⟨every_admitted_chain I S r b n, every_window S r b n V hv, every_record S r b n,
    alignedChild_eq_lift V hv⟩

/-- One recorded output comprises the parent, event geometry and full
tensor table. The particle data are derived from this very parent. -/
abbrev Output := (ParentDirections × EventRepresentation) ×
    ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)

/-- This comparison is made after one common gauge convention and inverse
coordinate decoding. The formal comparison retains every ordered column. -/
def decoded (P : (k : ℕ) → Word k → Arc) : Output :=
  ((rowParents P,rowGeometry P),leafEinstein (rowGeometry P))

/-- The coupled conclusion includes a test of each coefficient using
all joint event probes. Each probe sums over the actual event fibres. -/
def Coupled (P : (k : ℕ) → Word k → Arc) : Prop :=
  let V := rowParents P
  let g := rowGeometry P
  LoopTest P ∧ FieldIdentity V g ∧ CanonicalDefectDecomposition V ∧
  Matched.DetectsAction V ∧ Moving.DetectsGenerators V ∧
  (∀ k j L (a κ : Word L → ℝ),
    AgreeOnEvents (g.events k j L)
      (fun η => leafRicci g k j L η - (a η * leafScalar g k j L η) • leafMetric g k j L η)
      (fun η => κ η • leafSource V g k j L η) ↔
      ∀ η, a η = 1/2 ∧ κ η = 1) ∧
  (∀ k j L m (ρ : Operator (Word L × Copies SourceIndex m)) (D : Set EventPoint) (α β : Fin 4),
    eventNumerator L m ρ (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) D =
    eventNumerator L m ρ (g.events k j L) (fun η => (leafSource V g k j L η α β : ℂ)) D)

/-- The original loop and variable-column results produce the field and
marked action. Pushforward then transports the identity to every region. -/
theorem coupled_of_loop (P : (k : ℕ) → Word k → Arc) (hl : LoopTest P) : Coupled P := by
  obtain ⟨hf,hd,ha,hg,hc⟩ := variable_joint_law (fit_from_loop P hl) (fun k j => ⟨P k j,rfl⟩)
  refine ⟨hl,hf,hd,ha,hg,hc,?_⟩
  intro k j L m ρ D α β
  simpa only [sourceNormalization_eq_one,Complex.ofReal_one,one_mul] using
    (field_pushforward _ _ hf k j L m ρ α β).2.1 D

/-- Test the same labelled measurement and independently computed source
at every frame. No field identity or coupling sign occurs in the test. -/
def EntryTests (u : Output) : Prop :=
  let V := u.1.1
  let g := u.1.2
  Fits (columns V) V g ∧ (∀ k j, MarkedTest (V k j)) ∧
    ∀ k j L, AgreeOnEvents (g.events k j L) (u.2 k j L) (leafSource V g k j L)

/-- Exact recognition of the original coupled output. The forward proof
uses marked_output_iff. The converse also certifies the measured entries. -/
theorem output_iff (u : Output) :
    EntryTests u ↔ ∃ P, Coupled P ∧ u = decoded P := by
  rcases u with ⟨⟨V,g⟩,F⟩
  constructor
  · intro h
    obtain ⟨P,⟨hl,ev,eg,ef,_⟩,_⟩ := (marked_output_iff V g F).mp h
    exact ⟨P,coupled_of_loop P hl,by rw [ev,ef,eg]; rfl⟩
  · rintro ⟨P,hp,e⟩
    rw [e]
    have hfit := fit_from_loop P hp.1
    refine ⟨hfit,?_,?_⟩
    · intro k j
      exact (marked_test_iff _ (hfit.unitary k j)).mpr
        ⟨P k j,rfl,fun _ h => parameter_unique h.symm⟩
    · intro k j L
      apply (agreeOnEvents_iff _ _ _).mpr
      funext η
      simpa only [decoded,sourceNormalization_eq_one,one_smul] using hp.2.1.2 k j L η

/-- Faithful recording retains a full column at each history. Once that
column is known, parameter_unique fixes the table. The joint probes
fix the tensor even if a single pushforward merges several labels. -/
theorem same_output_iff (u v : Output) (hu : EntryTests u) (hv : EntryTests v) :
    u = v ↔ columns u.1.1 = columns v.1.1 := by
  constructor
  · rintro rfl
    rfl
  · intro e
    obtain ⟨P,_,rfl⟩ := (output_iff u).mp hu
    obtain ⟨Q,_,rfl⟩ := (output_iff v).mp hv
    have hp : P = Q := by
      funext k j
      exact parameter_unique (congrFun (congrFun e k) j)
    rw [hp]

/-- The passive reciprocal is admissible across all grades. Substitution
preserves the complete decoded output and its coupled tests. -/
theorem reciprocal_decoding (P Q : (k : ℕ) → Word k → Arc) :
    (∀ k j, (phaseReading (column (Q k j)))⁻¹ = (phaseReading (column (P k j)))⁻¹) ↔
    decoded Q = decoded P := by
  rw [reciprocal_table_iff]
  constructor
  · rintro rfl
    rfl
  · intro e
    funext k j
    exact parameter_unique (congrArg (fun u : Output => columns u.1.1 k j) e)

section Implementations
variable {R : Type*} {I : Type} [Infinite I]
    (models : R → Prop) (S : R → ℕ → FiniteSupport I)
    (move : R → ℕ → positionHilbert I → positionHilbert I)
    (read : R → Option Output)

/-- The main conclusion for one fixed input. It requires existence and
covers every implementation. One table works for them all. The same
table in reciprocal coordinates decodes to the same output. Comparison
is made on all histories simultaneously, never by inverting an event fibre. -/
def Classified : Prop :=
  (∃ t, models t) ∧ ∃! P, Coupled P ∧
    (∀ t, models t → FourWay (S t) (move t) (rowParents P) ∧ read t = some (decoded P)) ∧
    ∀ Q, (∀ k j, (phaseReading (column (Q k j)))⁻¹ =
      (phaseReading (column (P k j)))⁻¹) ↔ decoded Q = decoded P

/-- Independent tests for one input. No assumed refinement rank, field
equation, coupling coefficient or particle list occurs here. The coherent
column agreement and the entry tests are obligations on all realizations.
A decoder which fails on a candidate cannot silently exclude it. -/
def InputTests : Prop :=
  (∃ t, models t) ∧
  (∀ t, models t → Advances (S t) (move t) ∧ ∃ u, read t = some u ∧ EntryTests u) ∧
  ∀ t s u v, models t → models s → read t = some u → read s = some v →
    columns u.1.1 = columns v.1.1

/-- Fixed-input lemma. The coupled conclusion is
equivalent to the advance, recording and coherence tests. In particular,
checking one chosen construction cannot establish the last quantifier. -/
theorem classified_iff :
    Classified models S move read ↔ InputTests models S move read := by
  constructor
  · rintro ⟨ex,P,⟨cp,all,_⟩,_⟩
    refine ⟨ex,fun t ht =>
      ⟨(all t ht).1.1,decoded P,(all t ht).2,(output_iff _).mpr ⟨P,cp,rfl⟩⟩,?_⟩
    intro t s u v ht hs eu ev
    have e := Option.some.inj (eu.symm.trans
      ((all t ht).2.trans ((all s hs).2.symm.trans ev)))
    rw [e]
  · rintro ⟨⟨t,ht⟩,all,common⟩
    obtain ⟨_,u,eu,hu⟩ := all t ht
    obtain ⟨P,cp,rfl⟩ := (output_iff u).mp hu
    refine ⟨⟨t,ht⟩,P,⟨cp,?_,reciprocal_decoding P⟩,?_⟩
    · intro s hs
      obtain ⟨ha,v,ev,hv⟩ := all s hs
      have eq := (same_output_iff v _ hv hu).mpr (common s t _ _ hs ht ev eu)
      exact ⟨four_way _ _ ha _ (fit_from_loop P cp.1).unitary,by rw [ev,eq]⟩
    · rintro Q ⟨_,hQ,_⟩
      have e := Option.some.inj (((hQ t ht).2).symm.trans eu)
      exact (reciprocal_table_iff P Q).mp ((reciprocal_decoding P Q).mpr e)

/-- All laws on raw candidates, including arbitrary PDE solution
predicates, are compared by a common reading. Every admitted solution must
give the same answer, even if many different solutions have that answer. -/
theorem law_image {D : Type*} (h : Classified models S move read)
    (Solves : D → Prop) (present : D → R)
    (existsSolution : ∃ d, Solves d) (valid : ∀ d, Solves d → models (present d)) :
    ∃! P, Coupled P ∧ ∀ v : Option Output,
      (∃ d, Solves d ∧ read (present d) = v) ↔ v = some (decoded P) := by
  obtain ⟨_,P,⟨cp,hall,_⟩,_⟩ := h
  obtain ⟨d₀,hd₀⟩ := existsSolution
  have e (d) (hd : Solves d) := (hall (present d) (valid d hd)).2
  refine ⟨P,⟨cp,?_⟩,?_⟩
  · intro v
    exact ⟨by rintro ⟨d,hd,rfl⟩; exact e d hd, by rintro rfl; exact ⟨d₀,hd₀,e d₀ hd₀⟩⟩
  · rintro Q ⟨_,hQ⟩
    have ee := (hQ _).mp ⟨d₀,hd₀,e d₀ hd₀⟩
    exact (reciprocal_table_iff P Q).mp ((reciprocal_decoding P Q).mpr (Option.some.inj ee.symm))

end Implementations

section Question
variable {A B R : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    {I : Type} [Infinite I]

/-- Main challenge. The alphabet, algebra, raw realizations and
closure rule are supplied independently. Closed and Presents must describe
the original domain before selecting a form of the answer. The readout
uses a single faithful gauge convention and consistent inverse decoding.
A concrete application must justify that convention and its coverage.
The proposition asks for the full conclusion on every history in that domain.
The equivalence below does not assert that the tests follow from closure. -/
def FullQuestion
    (Closed : (List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) → Prop)
    (Presents : (List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) → R → Prop)
    (S : R → ℕ → FiniteSupport I) (move : R → ℕ → positionHilbert I → positionHilbert I)
    (read : R → Option Output) : Prop :=
  ∀ (ω : {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) f,
    f [] = ω → Closed f → Classified (Presents f) S move read

/-- Reduction of the main challenge. state_representation supplies steps
with memory. The fixed-input lemma converts the conclusion for each such
history to tests on its realizations. Neither direction assumes the field
equation as an input test. -/
theorem full_question_iff
    (Closed : (List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) → Prop)
    (Presents : (List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) → R → Prop)
    (S : R → ℕ → FiniteSupport I) (move : R → ℕ → positionHilbert I → positionHilbert I)
    (read : R → Option Output) :
    FullQuestion Closed Presents S move read ↔
      let Ω := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}
      ∀ (ω : Ω) (step : List A × Ω → A → List A × Ω),
        let f := (Machine.mk Prod.snd step).answer ([],ω)
        Closed f → InputTests (Presents f) S move read := by
  constructor
  · intro h Ω ω step f hc
    exact (classified_iff _ _ _ _).mp (h ω f rfl hc)
  · intro h ω f init hc
    obtain ⟨⟨step,e⟩,_⟩ := (state_representation R ω f).mp init
    have t := h ω step
    dsimp only at t
    rw [e] at t
    exact (classified_iff _ _ _ _).mpr (t hc)
end Question

/-- A sufficient response criterion for the main conclusion at one history.
One fit passes the marked test. Competitors only have to match the same
spanning data, ordered reading and source probes. No marked hypothesis
is imposed on a second implementation. -/
theorem classified_from_responses {R : Type*} {I : Type} [Infinite I]
    (models : R → Prop) (S : R → ℕ → FiniteSupport I)
    (move : R → ℕ → positionHilbert I → positionHilbert I)
    (read : R → Option Output) {J : (k : ℕ) → Word k → Type}
    [∀ k j, Fintype (J k j)] (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (hx : ∀ k j, WindowSpan k (X k j))
    (ref : ParentDirections × EventRepresentation) (hr : FitsResponses X Y ref)
    (hm : ∀ k j, MarkedTest (ref.1 k j))
    (ex : ∃ t, models t)
    (h : ∀ t, models t → Advances (S t) (move t) ∧
      ∃ u, read t = some u ∧ PassesReadout X Y u.1 u.2) :
    Classified models S move read := by
  apply (classified_iff _ _ _ _).mpr
  refine ⟨ex,?_,?_⟩
  · intro t ht
    obtain ⟨ha,u,e,hu⟩ := h t ht
    have eq := pair_unique_of_window_span X Y hx ref u.1 hr hu.1
    refine ⟨ha,u,e,hu.1.2,?_,hu.2⟩
    rw [eq]
    exact hm
  · intro t s u v ht hs eu ev
    obtain ⟨_,u',e,hu⟩ := h t ht
    obtain ⟨_,v',f,hv⟩ := h s hs
    obtain rfl := Option.some.inj (eu.symm.trans e)
    obtain rfl := Option.some.inj (ev.symm.trans f)
    rw [pair_unique_of_window_span X Y hx u.1 v.1 hu.1 hv.1]

/-- Use the four actual inputs from the submitted refinement. A match to
a common table implies the full conclusion on the given implementations.
The existence of that common measured table is a condition to prove. -/
theorem classified_on_children {R I : Type} [Infinite I]
    (models : R → Prop) (S : R → ℕ → FiniteSupport I)
    (move : R → ℕ → positionHilbert I → positionHilbert I)
    (read : R → Option Output) (P : (k : ℕ) → Word k → Arc) (hl : LoopTest P)
    (ex : ∃ t, models t)
    (h : ∀ t, models t → Advances (S t) (move t) ∧
      ∃ u, read t = some u ∧ PassesReadout childInputs (childOutputs (rowParents P) 0) u.1 u.2) :
    Classified models S move read := by
  have fit := fit_from_loop P hl
  exact classified_from_responses models S move read _ _ child_inputs_span
    (rowParents P,rowGeometry P) ((child_fit_iff _ fit.unitary _).mpr fit)
    (fun k j => (marked_test_iff _ (fit.unitary k j)).mpr
      ⟨P k j,rfl,fun _ eq => parameter_unique eq.symm⟩) ex h

/-- Scope of the original stationary result and the earlier reciprocal
pair. A change of coordinates preserves the decoded pair. Changing the parent
instead fails the original child table, despite preserving every individual
branch action, the generated history density and the retained projections.
Thus this example cannot give two passing solutions on that coherent input. -/
theorem reciprocal_scope (p : Arc) :
    (∃! U, Matches (column p) U) ∧
    (∀ U, (∃ q : Arc, (phaseReading (column q))⁻¹ = (phaseReading (column p))⁻¹ ∧
      Matches (column q) U) ↔ U = (parent p,geometry p)) ∧
    (∀ k j, phaseReading (columns (RelativePhase.W p) k j) = phaseReading (column p)) ∧
    (∀ k j L η X, adjointAction (continuation (RelativePhase.W p) k j L η) X =
      adjointAction (continuation (parent p) k j L η) X) ∧
    (∀ k j L, Omega (RelativePhase.W p) k j L = Omega (parent p) k j L) ∧
    (∀ k j, retainedTypes (RelativePhase.W p) k j = retainedTypes (parent p) k j) ∧
    (∀ μ k j, childOutputs (RelativePhase.W p) μ k j ≠ childOutputs (parent p) μ k j) ∧
    ¬ FitsResponses childInputs (childOutputs (parent p) 0)
        (RelativePhase.W p,RelativePhase.G p) ∧
    (∀ F, ¬ EntryTests ((RelativePhase.W p,RelativePhase.G p),F)) := by
  obtain ⟨chart,reading,_,diff,tables,_⟩ := RelativePhase.chart_and_partner p
  have legacy := stationary_scope.1 (column p) ⟨p,rfl⟩
  exact ⟨legacy.1,chart,reading,RelativePhase.same_operations p,RelativePhase.same_density p,
    RelativePhase.type_equality p,tables,
    fun h => diff ((child_fit_iff (parent p) (parent_unitary p) _).mp h),
    fun _ h => RelativePhase.fails_marked p 0 () (h.2.1 0 ())⟩

section ChildCriterion
variable {A B R : Type*} {I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
    [Infinite I]

/-- The main challenge is equivalent to requiring a common table of four
child responses per history with one marked witness. Every
realization must advance and pass the ordered and event tests. The table
may depend on the input history. It cannot depend on which realization of
that history is used. No particular parent or field equation is supplied. -/
theorem full_question_on_children_iff
    (Closed : (List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) → Prop)
    (Presents : (List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) → R → Prop)
    (S : R → ℕ → FiniteSupport I) (move : R → ℕ → positionHilbert I → positionHilbert I)
    (read : R → Option Output) :
    FullQuestion Closed Presents S move read ↔
      let Ω := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}
      ∀ (ω : Ω) (step : List A × Ω → A → List A × Ω),
        let f := (Machine.mk Prod.snd step).answer ([],ω)
        Closed f → ∃ Y : (k : ℕ) → Word k → Records k (Fin 4),
          (∃ t u, Presents f t ∧ read t = some u ∧ ∀ k j, MarkedTest (u.1.1 k j)) ∧
          ∀ t, Presents f t → Advances (S t) (move t) ∧
            ∃ u, read t = some u ∧ PassesReadout childInputs Y u.1 u.2 := by
  rw [full_question_iff]
  constructor
  · intro h Ω ω step f hc
    obtain ⟨⟨t,ht⟩,P,⟨cp,all,_⟩,_⟩ :=
      (classified_iff (Presents f) S move read).mpr (h ω step hc)
    have entry := (output_iff (decoded P)).mpr ⟨P,cp,rfl⟩
    have fit := fit_from_loop P cp.1
    refine ⟨childOutputs (rowParents P) 0,⟨t,decoded P,ht,(all t ht).2,entry.2.1⟩,?_⟩
    intro s hs
    exact ⟨(all s hs).1.1,decoded P,(all s hs).2,
      (child_fit_iff _ fit.unitary _).mpr fit,entry.2.2⟩
  · intro h Ω ω step f hc
    obtain ⟨Y,⟨t,u,ht,eu,hm⟩,all⟩ := h ω step hc
    obtain ⟨_,v,ev,hv⟩ := all t ht
    obtain rfl := Option.some.inj (eu.symm.trans ev)
    exact (classified_iff _ _ _ _).mp
      (classified_from_responses (Presents f) S move read childInputs Y child_inputs_span
        u.1 hv.1 hm ⟨t,ht⟩ all)

end ChildCriterion

end
end PalomarChallenge.Uniqueness.Joint
