module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.TrialBridge
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.ParticleTransport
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

variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Infinite I]

/-- The field identity holds on the actual competitor's own parent and event map.
A competing tensor table with any different component has a weight-one event witness. -/
theorem replay_field (Y : (List A → QState B) → ChildTable) (f : List A → QState B)
    (hy : Tested (Y f)) (t : Trial A B I) (ht : Replays Y f t) :
    let V := t.2.2.2.1
    let g := t.2.2.2.2
    FieldIdentity V g ∧
    ∀ F : (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix, F ≠ leafEinstein g →
      ∃ (k : ℕ) (j : Word k) (L : ℕ) (η : Word L)
        (ρ : Operator (Word L × Copies SourceIndex 0)) (α β : Fin 4),
        let x := g.events k j L
        ρ.PosSemidef ∧ ρ.trace = 1 ∧ eventWeight L 0 ρ x {x η} = 1 ∧
        snapshotValue L 0 ρ x (fun u => (F k j L u α β : ℂ)) (x η) ≠
        snapshotValue L 0 ρ x (fun u => (leafSource V g k j L u α β : ℂ)) (x η) := by
  obtain ⟨_,P,⟨cp,hall,_⟩,_⟩ := measured_full_question I Y (f []) f rfl hy
  have eq : t.2.2.2 = (rowParents P,rowGeometry P) :=
    congrArg Prod.fst (Option.some.inj (hall t ht).2)
  have field : FieldIdentity t.2.2.2.1 t.2.2.2.2 := by rw [eq]; exact cp.2.1
  exact ⟨field,separating_probe _ _ field⟩

/-- Necessity and uniqueness on one history. Existence, all levels, coupled sectors and
reciprocal decoding refer to one table. Any nonempty solution relation, including a PDE,
has that same image when its solutions reproduce the measured experiment. -/
def JointConclusion.{v} (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable)
    (f : List A → QState B) : Prop :=
  (∃ t : Trial A B I, Replays Y f t) ∧
  ∃! P, Coupled P ∧ ParticlePackage P ∧
    (∀ t : Trial A B I, Replays Y f t → FourWay t.2.1 t.2.2.1 (rowParents P) ∧
      intrinsicRead t = some (decoded P) ∧ FieldIdentity t.2.2.2.1 t.2.2.2.2) ∧
    (∀ Q, (∀ k j, (phaseReading (column (Q k j)))⁻¹ =
      (phaseReading (column (P k j)))⁻¹) ↔ decoded Q = decoded P) ∧
    ∀ (D : Type v) (Solves : D → Prop) (present : D → Trial A B I),
      (∃ d, Solves d) → (∀ d, Solves d → Replays Y f (present d)) →
      ∀ v, (∃ d, Solves d ∧ intrinsicRead (present d) = v) ↔ v = some (decoded P)

/-- The exact numerical boundary of the joint conclusion.
Combine measured_classification_iff, particles_of_coupled, replay_field and law_image.
The converse uses existence. An empty candidate class cannot certify uniqueness. -/
theorem joint_iff (I : Type) [Infinite I] (Y : (List A → QState B) → ChildTable)
    (f : List A → QState B) : JointConclusion I Y f ↔ Tested (Y f) := by
  constructor
  · rintro ⟨⟨t,ht⟩,P,⟨cp,_,all,_⟩,_⟩
    have eq : (t.2.2.2,leafSource t.2.2.2.1 t.2.2.2.2) = decoded P :=
      Option.some.inj (all t ht).2.1
    have entry := (output_iff _).mpr ⟨P,cp,eq⟩
    exact (tested_iff _).mpr ⟨t.2.2.2,((replay_iff Y f t).mp ht).2.2,entry.2.1⟩
  · intro hy
    have h := (measured_classification_iff I Y f).mpr hy
    obtain ⟨P,⟨cp,all,recip⟩,only⟩ := h.2
    refine ⟨h.1,P,⟨cp,particles_of_coupled P cp,?_,recip,?_⟩,?_⟩
    · intro t ht
      exact ⟨(all t ht).1,(all t ht).2,(replay_field Y f hy t ht).1⟩
    · intro D Solves present ex valid
      obtain ⟨Q,⟨_,im⟩,_⟩ := law_image _ _ _ _ h Solves present ex valid
      obtain ⟨d,hd⟩ := ex
      have e := (im _).mp ⟨d,hd,(all _ (valid d hd)).2⟩
      rw [e]
      exact im
    · rintro Q ⟨cq,_,aq,rq,_⟩
      exact only Q ⟨cq,fun t ht => ⟨(aq t ht).1,(aq t ht).2.1⟩,rq⟩

/-- For any normalized state history with an input letter, extend by word length once.
Every original arc occurs for suitable probes on this same extension. The unextended
history is recovered on constant observables. The existence of probes does not select them. -/
theorem joint_extension (I : Type) [Infinite I] (a : A) (f : List A → QState B) :
    ∃ g : List A → QState (ℕ → B), (∀ w b, (g w).val (fun _ => b) = (f w).val b) ∧
      ∀ p : Arc, ∃ q : (k : ℕ) → Word k → Address (k+1) → ℕ → B,
        let data := samples (fun _ _ μ => List.replicate (2 * μ.val) a) (fun _ _ => a) q
        (data g).1 = childInputs ∧ (data g).2 = childOutputs (parent p) 0 ∧
        JointConclusion I (fun h => (data h).2) g := by
  obtain ⟨g,keep,all⟩ := extension_samples a f
  refine ⟨g,keep,?_⟩
  intro p
  obtain ⟨q,eq⟩ := all childInputs (childOutputs (parent p) 0)
  refine ⟨q,congrArg Prod.fst eq,congrArg Prod.snd eq,?_⟩
  apply (joint_iff _ _ _).mpr
  exact (congrArg Tested (congrArg Prod.snd eq)).mpr (tested_original p)

end
end PalomarChallenge.Uniqueness.Joint
