module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.RecordingProbes
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.ClosedMeasurement
@[expose] public section

/-!
# Universality and uniqueness for coherent recordings

For an arbitrary state history f and a fixed recording family W, recording_uniqueness
characterizes when there is a common coupled prediction. The proof first constructs
an implementation. It then uses all four coherent outputs to recover the parent up
to phase. Event probes test the proposed tensor on each represented history.

The prior results are collected in Solution/PriorResults.lean. The proof of recording_law_iff
links the recording tests to the measured comparison. Equality of the predictions concerns
solutions presented on these data. Different systems of equations may have the same image.
-/

namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
open AdmissionAudit WindowExhaustion
open scoped Matrix BigOperators ComplexOrder InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

/-- Correct the representative at each configuration before reading the ordered
entries. The underlying words and suffix levels are unchanged. -/
def alignedDirections (V : ParentDirections) : ParentDirections :=
  fun k j => alignedParent (V k j)

/-- The linear parent decoder recovers the corrected directions at every level. -/
theorem decode_directions (W : ParentDirections) (hw : UnitaryDirections W) :
    ExclusionChain.decoded (columns (alignedDirections W)) = alignedDirections W := by
  funext k j
  exact decode_aligned _ (hw k j)

variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]

/-- Only the parent representatives change. The state realization, supports,
advances and event map remain those of the given solution. -/
def alignedTrial (t : Trial A B I) : Trial A B I :=
  (t.1,t.2.1,t.2.2.1,alignedDirections t.2.2.2.1,t.2.2.2.2)

variable [Infinite I] {D : Type*} (f : List A → QState B) (W : ParentDirections)

/-- A candidate gives its own windows. Compare the four output states at every
parent and test the ordered geometry of its corrected representatives. -/
def ProbeImplementation (t : Trial A B I) : Prop :=
  let V := t.2.2.2.1
  t.1.2.1.answer t.1.2.2 = f ∧ Advances t.2.1 t.2.2.1 ∧ UnitaryDirections V ∧
  (∀ k j, SameProbes (V k j) (W k j)) ∧
  Fits (columns (alignedDirections V)) (alignedDirections V) t.2.2.2.2

/-- The four joint recordings recover exactly the complex columns needed by
the existing geometric reconstruction. The rival supplies no arc parameter. -/
theorem probe_implementation_iff (hw : UnitaryDirections W) (t : Trial A B I) :
    ProbeImplementation f W t ↔ UnitaryDirections t.2.2.2.1 ∧
    ImplementsColumns f (columns (alignedDirections W)) (alignedTrial t) := by
  constructor
  · rintro ⟨hs,ha,hv,hc,hg⟩
    have e : alignedDirections t.2.2.2.1 = alignedDirections W := by
      funext k j
      exact aligned_invariant _ _ (hv k j) (hw k j) (hc k j)
    exact ⟨hv,hs,ha,by rw [← e]; exact hg⟩
  · rintro ⟨hv,hs,ha,hg⟩
    have e : alignedDirections t.2.2.2.1 = alignedDirections W :=
      hg.decode.symm.trans (decode_directions _ hw)
    refine ⟨hs,ha,hv,?_,?_⟩
    swap
    ·
      change Fits _ (alignedDirections t.2.2.2.1) _ at hg
      rw [← e] at hg
      exact hg
    intro k j
    have hu := hg.unitary k j
    change IsMatrixUnitary (alignedParent (t.2.2.2.1 k j)) at hu
    have eq : alignedParent (t.2.2.2.1 k j) = alignedParent (W k j) :=
      congrArg (fun V => V k j) e
    exact aligned_complete _ _ (hv k j) (hw k j) hu eq

variable (Solves : D → Prop) (present : D → Trial A B I)
  (F : D → (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)

/-- A law is any solution predicate, including one given by PDEs. Require existence,
the relative products of the input recording, and agreement on every solution
at every event of positive weight. Both the geometry and the prediction are tested. -/
def RecordingAccepted : Prop :=
  (∃ d, Solves d) ∧ UnitaryDirections W ∧ (∀ k j, RecordingPattern (W k j)) ∧
  ∀ d, Solves d → ProbeImplementation f W (present d) ∧
    ∀ k j L, AgreeOnEvents ((present d).2.2.2.2.events k j L) (F d k j L)
      (leafSource (alignedDirections (present d).2.2.2.1) (present d).2.2.2.2 k j L)

/-- Necessity and uniqueness for the given history and recorded transition.
All solutions have the same coupled image and reciprocal decoding. No candidate
is given the recovered columns, field coefficients or particle representations. -/
theorem recording_law_iff :
    RecordingAccepted f W Solves present F ↔
    ClosedMeasurement W ∧ (∀ d, Solves d → ClosedMeasurement (present d).2.2.2.1) ∧
    LawImage f (columns (alignedDirections W)) Solves (fun d => alignedTrial (present d)) F := by
  rw [← measured_law_iff, closed_measurement_iff]
  constructor
  · rintro ⟨ex,hw,pattern,h⟩
    have ht := fun d hd => (probe_implementation_iff f W hw _).mp (h d hd).1
    refine ⟨hw,fun d hd => (closed_measurement_iff _).mpr (ht d hd).1,ex,?_,
      fun d hd => ⟨(ht d hd).2,(h d hd).2⟩⟩
    rw [decode_directions _ hw]
    exact fun k j => (pattern_iff _).mp (pattern k j)
  · rintro ⟨hw,closed,ex,marks,h⟩
    rw [decode_directions _ hw] at marks
    refine ⟨ex,hw,fun k j => (pattern_iff _).mpr (marks k j),fun d hd => ⟨?_,(h d hd).2⟩⟩
    exact (probe_implementation_iff f W hw _).mpr
      ⟨(closed_measurement_iff _).mp (closed d hd),(h d hd).1⟩

/-- Input criteria use unitary windows, relative recording data and the existence
of ordered event readings. All parents are tested, starting at the empty word. -/
def RecordingDomain : Prop :=
  UnitaryDirections W ∧ (∀ k j, RecordingPattern (W k j)) ∧
  ∃ g, Fits (columns (alignedDirections W)) (alignedDirections W) g

/-- Equivalently, one table matches the complete probe states and passes the
successive-window loop. The table is unique across all histories and all candidate laws. -/
theorem recording_table_iff :
    RecordingDomain W ↔ ClosedMeasurement W ∧
    ∃! P, (∀ k j, SameProbes (W k j) (rowParents P k j)) ∧ LoopTest P := by
  rw [closed_measurement_iff]
  constructor
  · rintro ⟨hw,hp,g,hg⟩
    have one := fun k j => (recording_pattern_iff _ (hw k j)).mp (hp k j)
    choose P hP using fun k j => (one k j).exists
    have eq : alignedDirections W = rowParents P := by
      funext k j
      exact (probe_recovery (P k j) _ (hw k j)).mp (hP k j)
    rw [eq] at hg
    refine ⟨hw,P,⟨hP,loop_of_fit P hg⟩,?_⟩
    rintro Q ⟨hQ,_⟩
    funext k j
    exact (one k j).unique (hQ k j) (hP k j)
  · rintro ⟨hw,P,⟨hP,hl⟩,_⟩
    have eq : alignedDirections W = rowParents P := by
      funext k j
      exact (probe_recovery (P k j) _ (hw k j)).mp (hP k j)
    refine ⟨hw,?_,rowGeometry P,by rw [eq]; exact fit_from_loop P hl⟩
    rw [show (∀ k j, RecordingPattern (W k j)) ↔
        (∀ k j, MarkedTest (alignedDirections W k j)) from
        forall_congr' (fun k => forall_congr' (fun j => pattern_iff _)),eq]
    exact fun k j => (marked_test_iff _ (parent_unitary (P k j) k j)).mpr
      ⟨P k j,rfl,fun _ e => parameter_unique e.symm⟩

/-- Every original arc gives the required recording, including the root.
The successive loop follows from the original geometry theorem. -/
theorem original_recording (p : Arc) : RecordingDomain (parent p) := by
  apply (recording_table_iff _).mpr
  refine ⟨(closed_measurement_iff _).mpr (parent_unitary p),
    (fun _ _ => p),⟨fun _ _ _ => rfl, constant_loop p⟩,?_⟩
  rintro Q ⟨hq,_⟩
  funext k j
  have ht := (probe_recovery (Q k j) _ (parent_unitary p k j)).mp (hq k j)
  have hs := (probe_recovery p _ (parent_unitary p k j)).mp (fun _ => rfl)
  exact parameter_unique (p := Q k j) (q := p) (congrArg closedColumn (ht.symm.trans hs))

/-- Equivalent recording channels give identical law tests. Replacing representatives
can vary from parent to parent without changing the ordered event comparison. -/
theorem recording_invariance (V : ParentDirections) (hv : UnitaryDirections V)
    (hw : UnitaryDirections W) (h : ∀ k j, SameProbes (V k j) (W k j)) :
    RecordingAccepted f V Solves present F ↔ RecordingAccepted f W Solves present F := by
  have e : alignedDirections V = alignedDirections W := by
    funext k j
    exact aligned_invariant _ _ (hv k j) (hw k j) (h k j)
  rw [recording_law_iff,recording_law_iff,e,closed_measurement_iff,closed_measurement_iff,
    and_iff_right hv,and_iff_right hw]

/-- The state history is arbitrary. Combining its canonical realization with the
support advances constructs a trial for every recording in the domain. -/
theorem domain_implementation (I : Type) [Infinite I] (h : RecordingDomain W) :
    ∃ t : Trial A B I, ProbeImplementation f W t := by
  obtain ⟨hw,_,g,hg⟩ := h
  obtain ⟨S,r,b,n,_⟩ := ambient_support_realization I
  exact ⟨(⟨ResponseHistory.State f,canonical f,point f []⟩,S,fun k => (r k).direction,W,g),
    (representation_chain Unit f).2.1,⟨b,r,fun _ _ => rfl,n⟩,hw,fun _ _ _ => rfl,hg⟩

/-- One parameter table serves every solution predicate, including PDEs. Existence
of trials prevents vacuity. Each law must admit a solution and every solution must
realize the recording and predict the same decoded tensor and coupled sectors. -/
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

/-- Main challenge. Starting with any history of quantum states, the input tests
are equivalent to existence of one common coupled image for all passing laws.
The parameter is recovered before quantifying over those laws. -/
theorem recording_uniqueness.{v} (I : Type) [Infinite I] :
    RecordingDomain W ↔ ClosedMeasurement W ∧ ∃! P, CommonImage.{v} f W I P := by
  constructor
  · intro h
    obtain ⟨hw,pattern,g,hg⟩ := h
    have domain : RecordingDomain W := ⟨hw,pattern,g,hg⟩
    have ex := domain_implementation f W I domain
    let T := ProbeImplementation (I := I) f W
    let source := fun t : Trial A B I => leafSource (alignedDirections t.2.2.2.1) t.2.2.2.2
    have all : RecordingAccepted f W T id source :=
      ⟨ex,hw,pattern,fun _ ht => ⟨ht,fun _ _ _ => (agreeOnEvents_iff _ _ _).mpr rfl⟩⟩
    obtain ⟨closed,_,_,P,⟨cp,pp,recip,hall⟩,_⟩ := (recording_law_iff f W T id source).mp all
    obtain ⟨t₀,h₀⟩ := ex
    have ht := hall t₀ h₀
    have eq : alignedDirections W = rowParents P :=
      ((decode_directions W hw).symm.trans ht.1.2.2.decode).trans
        (congrArg Prod.fst (congrArg Prod.fst ht.2.2))
    have hp : ∀ k j, SameProbes (W k j) (rowParents P k j) :=
      fun k j => (probe_recovery (P k j) _ (hw k j)).mpr (congrArg (fun U => U k j) eq)
    refine ⟨closed,P,⟨?_,cp,pp,recip,⟨t₀,h₀⟩,?_⟩,?_⟩
    · exact fun k j => (probe_states_iff _ _ (hw k j) (parent_unitary (P k j) k j)).mp (hp k j)
    · intro E S t G
      constructor
      · rintro ⟨ex',_,_,valid⟩
        refine ⟨ex',?_⟩
        intro d hd
        obtain ⟨impl,test⟩ := valid d hd
        have ef : G d = source (t d) := by
          funext k j L
          exact (agreeOnEvents_iff _ _ _).mp (test k j L)
        rw [ef]
        exact ⟨impl,(hall (t d) impl).2⟩
      · rintro ⟨ex',valid⟩
        refine ⟨ex',hw,pattern,?_⟩
        intro d hd
        obtain ⟨impl,_,image⟩ := valid d hd
        have ef : G d = source (t d) :=
          congrArg Prod.snd (image.trans (hall (t d) impl).2.2.symm)
        exact ⟨impl,fun k j L => (agreeOnEvents_iff _ _ _).mpr (congrFun
          (congrFun (congrFun ef k) j) L)⟩
    · rintro Q ⟨hq,cq,_⟩
      exact ((recording_table_iff W).mp domain).2.unique ⟨fun k j =>
        (probe_states_iff _ _ (hw k j) (parent_unitary (Q k j) k j)).mpr (hq k j),cq.1⟩ ⟨hp,cp.1⟩
  · rintro ⟨closed,P,⟨states,cp,_⟩,_⟩
    have hw := (closed_measurement_iff W).mp closed
    have hp : ∀ k j, SameProbes (W k j) (rowParents P k j) := fun k j =>
      (probe_states_iff _ _ (hw k j) (parent_unitary (P k j) k j)).mpr (states k j)
    apply (recording_table_iff W).mpr
    refine ⟨closed,P,⟨hp,cp.1⟩,?_⟩
    rintro Q ⟨hq,_⟩
    funext k j
    exact parameter_unique (p := Q k j) (q := P k j) (congrArg closedColumn
      (((probe_recovery (Q k j) _ (hw k j)).mp (hq k j)).symm.trans
        ((probe_recovery (P k j) _ (hw k j)).mp (hp k j))))

end
end PalomarChallenge.Uniqueness.Joint

namespace PalomarChallenge.GaugeStatements.Moving
open scoped Matrix
/-- The recording map is fixed on every matrix, including before restriction to any sector. -/
theorem matrixRecord_apply (P : WindowOperator) (s : Fin 4) (X : Matrix32) :
    matrixRecord P s X = linkRecordInclusion P *ᵥ vec (linkUpper (markedMatrix s X)) := rfl
end PalomarChallenge.GaugeStatements.Moving
