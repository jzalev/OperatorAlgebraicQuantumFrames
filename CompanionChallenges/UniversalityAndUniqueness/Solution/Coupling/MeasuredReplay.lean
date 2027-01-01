module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.PriorResults
@[expose] public section
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
open AdmissionAudit WindowExhaustion BoundaryV2.InheritedAction
open scoped Matrix BigOperators ComplexOrder InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- A quantum state on any unital complex star algebra, in the notation of representation_chain. -/
abbrev QState (B : Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] :=
  {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}

/-- Four records per node. The child label and the inherited address play different roles. -/
abbrev ChildTable := (k : ℕ) → Word k → Records k (Fin 4)

/-- Numerical tests on the measured rows. The right inverse belongs to the known input.
The recovered entries and the loop of the recorded comparisons are tested before any field is read. -/
def Tested (Y : ChildTable) : Prop :=
  (∀ k j, (windowTable k (childInputs k j))ᴴ * windowTable k (childInputs k j) =
    (windowTable k (Y k j))ᴴ * windowTable k (Y k j)) ∧
  ∃ Z : (k : ℕ) → Word k → Matrix (Address k × Fin 4) WindowIndex ℂ,
    (∀ k j, windowTable k (childInputs k j) * Z k j = 1) ∧
    let V : ParentDirections := fun k j => windowTable k (Y k j) * Z k j
    (∀ k j, MarkedTest (V k j)) ∧
    (∀ P : (k : ℕ) → Word k → Arc, (∀ k j, columns V k j = column (P k j)) → LoopTest P)

/-- One measured realization suffices. The reverse direction recovers all the numerical tests.
This uses the four actual child operators, including the empty word. -/
theorem tested_iff (Y : ChildTable) :
    Tested Y ↔ ∃ W, FitsResponses childInputs Y W ∧ ∀ k j, MarkedTest (W.1 k j) := by
  constructor
  · rintro ⟨hg,Z,hz,h⟩
    exact (measured_fit_iff childInputs Y child_inputs_span hg Z hz).mp h
  · rintro ⟨W,hw,hm⟩
    have e : childOutputs W.1 0 = Y := by
      funext k j
      exact (child_outputs_zero _ hw.2.unitary k j).trans (hw.1 k j)
    have hg := child_gram _ hw.2.unitary 0
    rw [e] at hg
    choose Z hz using fun k j => right_inverse (X := windowTable k (childInputs k j))
      (child_inputs_span k j)
    exact ⟨hg,Z,hz,(measured_fit_iff childInputs Y child_inputs_span hg Z hz).mpr ⟨W,hw,hm⟩⟩

/-- Every original arc supplies tested data without assuming any equations on proposed outputs. -/
theorem tested_original (p : Arc) : Tested (childOutputs (parent p) 0) :=
  (prescribed_measurements p).2

/-- The complete measured response fixes every unitary competitor even before it supplies a geometry.
There is exactly one ordered geometry for the recovered parent. -/
theorem measured_parent (Y : ChildTable) (hy : Tested Y) :
    ∃! V : ParentDirections, UnitaryDirections V ∧ childOutputs V 0 = Y ∧
      (∀ U, UnitaryDirections U → (childOutputs U 0 = Y ↔ U = V)) ∧
      ∃! g, Fits (columns V) V g := by
  obtain ⟨⟨V,g⟩,hw,_⟩ := (tested_iff Y).mp hy
  have e : childOutputs V 0 = Y := by
    funext k j
    exact (child_outputs_zero V hw.2.unitary k j).trans (hw.1 k j)
  have one (U) (hu : UnitaryDirections U) (a : childOutputs U 0 = Y) : U = V := by
    funext k j
    apply (child_outputs_iff U V hu hw.2.unitary 0 k j).mp
    rw [a,e]
  exact ⟨V,⟨hw.2.unitary,e,fun U hu => ⟨one U hu,by rintro rfl; exact e⟩,
    g,hw.2,fun _ h => (ExclusionChain.unique h hw.2).2⟩,fun U h => one U h.1 h.2.1⟩

variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Infinite I]

/-- A competitor may use any memory type and need not be minimal. Its raw data contain no tensor. -/
abbrev Trial (A B I : Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] :=
  (Σ H : Type, Machine A (QState B) H × H) × (ℕ → FiniteSupport I) ×
    (ℕ → positionHilbert I → positionHilbert I) × (ParentDirections × EventRepresentation)

/-- Read the intrinsic source from the fitted pair. Equality to the curvature tensor is a conclusion. -/
def intrinsicRead (t : Trial A B I) : Option Output :=
  let W := t.2.2.2
  some (W,leafSource W.1 W.2)

/-- A fixed rule samples the history of the implementation. The trial must reproduce the measured
action and ordered event readings. Neither marked entries nor a field equation are required of the rival. -/
def Replays (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (t : Trial A B I) : Prop :=
  let ans := t.1.2.1.answer t.1.2.2
  let W := t.2.2.2
  ans = f ∧ Advances t.2.1 t.2.2.1 ∧ Fits (columns W.1) W.1 W.2 ∧ childOutputs W.1 0 = Y ans

/-- All memory realizations of one response function give the same sample. The complete event
comparison for the intrinsic reading follows without supplying a tensor or a source agreement. -/
theorem replay_iff (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (t : Trial A B I) :
    Replays Y f t ↔ t.1.2.1.answer t.1.2.2 = f ∧ Advances t.2.1 t.2.2.1 ∧
      FitsResponses childInputs (Y f) t.2.2.2 := by
  constructor
  · rintro ⟨eq,ha,hw,h⟩
    rw [eq] at h
    refine ⟨eq,ha,?_,hw⟩
    intro k j
    rw [← h,child_outputs_zero _ hw.unitary]
  · rintro ⟨eq,ha,h⟩
    refine ⟨eq,ha,h.2,?_⟩
    rw [eq]
    funext k j
    exact (child_outputs_zero _ h.2.unitary k j).trans (h.1 k j)

/-- Construct a trial on any infinite ambient index type for every tested history.
Use the canonical response realization and the submitted inductive support construction. -/
theorem replay_exists (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable)
    (f : List A → QState B) (hy : Tested (Y f)) : ∃ t : Trial A B I, Replays Y f t := by
  obtain ⟨W,hw,_⟩ := (tested_iff _).mp hy
  obtain ⟨S,r,b,n,_⟩ := ambient_support_realization I
  have ans := (representation_chain Unit f).2.1
  exact ⟨(⟨ResponseHistory.State f,canonical f,point f []⟩,S,fun k => (r k).direction,W),
    (replay_iff Y f _).mpr ⟨ans,⟨b,r,fun _ _ => rfl,n⟩,hw⟩⟩

/-- The main question holds for a fixed sampling rule on the domain defined by numerical tests.
A single tested history supplies existence and forces the same coupled result for every replay. -/
theorem measured_full_question (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable) :
    FullQuestion (fun f => Tested (Y f)) (Replays (I := I) Y)
      (fun t => t.2.1) (fun t => t.2.2.1) intrinsicRead := by
  intro _ f _ hy
  obtain ⟨W,hw,hm⟩ := (tested_iff _).mp hy
  apply classified_from_responses _ _ _ _ childInputs (Y f) child_inputs_span W hw hm
    (replay_exists I Y f hy)
  intro t ht
  have a := (replay_iff Y f t).mp ht
  exact ⟨a.2.1,(t.2.2.2,leafSource t.2.2.2.1 t.2.2.2.2),rfl,
    (readout_graph_iff _ _ _ _).mpr ⟨a.2.2,rfl⟩⟩

/-- Exact converse for this reading. A successful classification already certifies the measured tests.
The domain cannot be enlarged by keeping the same trials and ignoring a failed test. -/
theorem measured_classification_iff (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable)
    (f : List A → QState B) :
    Classified (Replays (I := I) Y f) (fun t => t.2.1) (fun t => t.2.2.1) intrinsicRead ↔
      Tested (Y f) := by
  refine ⟨?_,measured_full_question I Y (f []) f rfl⟩
  rintro ⟨⟨t,ht⟩,P,⟨cp,hall,_⟩,_⟩
  have eq : (t.2.2.2,leafSource t.2.2.2.1 t.2.2.2.2) = decoded P :=
    Option.some.inj (hall t ht).2
  have entry := (output_iff _).mpr ⟨P,cp,eq⟩
  exact (tested_iff _).mpr ⟨t.2.2.2,((replay_iff Y f t).mp ht).2.2,entry.2.1⟩

/-- For a fixed sampling rule the full question on any independent history domain is equivalent
to one numerical obligation on its histories. No hypotheses about all rival tensors remain. -/
theorem domain_iff (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable)
    (Closed : (List A → QState B) → Prop) :
    FullQuestion Closed (Replays (I := I) Y) (fun t => t.2.1) (fun t => t.2.2.1) intrinsicRead ↔
      ∀ f, Closed f → Tested (Y f) :=
  ⟨fun h f hf => (measured_classification_iff I Y f).mp (h (f []) f rfl hf),
   fun _h _ f _ hf => (measured_classification_iff I Y f).mpr (_h f hf)⟩

/-- Before and after one input, use the same algebra element at each address for all four children. -/
def samples (past : (k : ℕ) → Word k → Fin 4 → List A) (letter : (k : ℕ) → Word k → A)
    (query : (k : ℕ) → Word k → Address (k+1) → B) (f : List A → QState B) : ChildTable × ChildTable :=
  (fun k j i μ => (f (past k j μ)).val (query k j i),
   fun k j i μ => (f (past k j μ ++ [letter k j])).val (query k j i))

/-- The unchanged child table fails the ordered entry test at the root. This uses the recovered
window of the actual records. No independently chosen sibling windows enter the argument. -/
theorem unchanged_fails : ¬ Tested childInputs := by
  rintro ⟨_,Z,hz,hm,_⟩
  have h : MarkedTest 1 := (congrArg MarkedTest (hz 0 ())).mp (hm 0 ())
  have e : (markedPauliCoordinates 1 1 2).re = 1 := h.2.1
  simp at e

/-- Bare normalized state histories include constant ones. No fixed queries of this kind
give both the four calibrated input columns and a tested output on a constant history. -/
theorem constant_sampling_limit (ω : QState B) (past : (k : ℕ) → Word k → Fin 4 → List A)
    (letter : (k : ℕ) → Word k → A) (query : (k : ℕ) → Word k → Address (k+1) → B) :
    let data := samples past letter query (fun _ => ω)
    ¬ (data.1 = childInputs ∧ Tested data.2) := by
  intro data h
  have e : data.2 = childInputs := h.1
  exact unchanged_fails (e ▸ h.2 : Tested childInputs)

/-- Extend any history by the word length. Restriction to constant observables returns the
original state at every word. One extension realizes every pair of tables by varying the probes.
This is an encoding test. It does not infer a preferred probe from the bare state. -/
theorem extension_samples (a : A) (f : List A → QState B) :
    ∃ g : List A → QState (ℕ → B),
      (∀ w b, (g w).val (fun _ => b) = (f w).val b) ∧
      ∀ X Y : ChildTable, ∃ q : (k : ℕ) → Word k → Address (k+1) → ℕ → B,
        samples (fun _ _ μ => List.replicate (2 * μ.val) a) (fun _ _ => a) q g = (X,Y) := by
  let g : List A → QState (ℕ → B) := fun w =>
    ⟨(f w).val.comp (LinearMap.proj w.length), (f w).property.1,fun x => (f w).property.2 (x w.length)⟩
  refine ⟨g,fun _ _ => rfl,?_⟩
  intro X Y
  let slot := fun n : ℕ => (⟨n / 2 % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4)
  let q : (k : ℕ) → Word k → Address (k+1) → ℕ → B := fun k j i n =>
    (if n % 2 = 0 then X k j i (slot n) else Y k j i (slot n)) • (1 : B)
  have read (k) (j : Word k) (i : Address (k+1)) (w : List A) :
      (g w).val (q k j i) =
        if w.length % 2 = 0 then X k j i (slot w.length) else Y k j i (slot w.length) := by
    change (f w).val ((_ : ℂ) • (1 : B)) = _
    rw [map_smul,(f w).property.1,smul_eq_mul,mul_one]
  have before (μ : Fin 4) : slot (2*μ.val) = μ := by apply Fin.ext; dsimp [slot]; omega
  have after (μ : Fin 4) : slot (2*μ.val+1) = μ := by apply Fin.ext; dsimp [slot]; omega
  refine ⟨q, Prod.ext ?_ ?_⟩
  · funext k j i μ
    change (g _).val (q k j i) = _
    rw [read,List.length_replicate,ite_eq_left (by omega),before]
  · funext k j i μ
    change (g _).val (q k j i) = _
    rw [read,List.length_append,List.length_replicate,List.length_singleton,ite_eq_right (by omega),after]

end
end PalomarChallenge.Uniqueness.Joint
