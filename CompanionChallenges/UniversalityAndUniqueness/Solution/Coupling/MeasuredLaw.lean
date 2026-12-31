module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.MeasurementOrigin
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.EnsembleOrigin
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.LawPredictions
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
variable {D : Type*} (f : List A → QState B) (C : ExclusionChain.Data)

/-- An implementation supplies the state history, advances, and ordered readings of
the complex G008 blocks. The blocks are data of the measuring operation. -/
def ImplementsColumns (t : Trial A B I) : Prop :=
  t.1.2.1.answer t.1.2.2 = f ∧ Advances t.2.1 t.2.2.1 ∧
  Fits C t.2.2.2.1 t.2.2.2.2

/-- Fixed coherent records force the child responses on every implementation.
The measurement itself supplies the comparison, without choosing a sampling schedule. -/
theorem replay_of_columns (t : Trial A B I) (h : ImplementsColumns f C t) :
    Replays (fun _ => fromDilation (ExclusionChain.decoded C)) f t := by
  obtain ⟨hs,ha,hg⟩ := h
  exact ⟨hs,ha,by rw [hg.data]; exact hg,by rw [hg.decode,(dilation_forces _ hg.unitary).2]⟩

variable (Solves : D → Prop) (present : D → Trial A B I)
  (F : D → (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)

/-- Acceptance at one input requires a solution and checks every solution of a candidate
law, including a PDE. The marked amplitudes are a separate test on the recording.
The tensor prediction is free and is compared with the independently defined source. -/
def LawAccepted : Prop :=
  (∃ d, Solves d) ∧ (∀ k j, MarkedTest (ExclusionChain.decoded C k j)) ∧
  ∀ d, Solves d → ImplementsColumns f C (present d) ∧
    ∀ k j L, AgreeOnEvents ((present d).2.2.2.2.events k j L) (F d k j L)
      (leafSource (present d).2.2.2.1 (present d).2.2.2.2 k j L)

/-- The output includes the law's own predicted tensor on every solution. One table of
ordered parents supplies the geometry, coupled sectors and reciprocal reading for all of them. -/
def LawImage : Prop :=
  (∃ d, Solves d) ∧ ∃! P, Coupled P ∧ ParticlePackage P ∧
    (∀ Q, (∀ k j, (phaseReading (column (Q k j)))⁻¹ =
      (phaseReading (column (P k j)))⁻¹) ↔ decoded Q = decoded P) ∧
    ∀ d, Solves d → ImplementsColumns f C (present d) ∧
      FourWay (present d).2.1 (present d).2.2.1 (rowParents P) ∧
      ((present d).2.2.2,F d) = decoded P

/-- A nonempty law passes the measured tests iff all its solutions have the one coupled
image. No field equation, particle list, agreed prediction or solvability is assumed.
This equivalence does not assert that every history has a marked recording. -/
theorem measured_law_iff :
    LawAccepted f C Solves present F ↔ LawImage f C Solves present F := by
  constructor
  · rintro ⟨ex,marked,h⟩
    obtain ⟨d₀,h₀⟩ := ex
    have fit := (h d₀ h₀).1.2.2
    let Y : (List A → QState B) → ChildTable := fun _ => fromDilation (ExclusionChain.decoded C)
    have hy : Tested (Y f) := by
      unfold Y
      rw [fit.decode]
      apply (dilation_test_iff _ fit.unitary).mpr
      rw [fit.decode] at marked
      exact ⟨⟨_,by rw [fit.data]; exact fit⟩,marked⟩
    have replay (d) (hd : Solves d) : Replays Y f (present d) :=
      replay_of_columns f C _ (h d hd).1
    obtain ⟨_,P,⟨cp,pp,hall,recip,_⟩,_⟩ := (joint_iff.{0} I Y f).mpr hy
    refine ⟨⟨d₀,h₀⟩,P,⟨cp,pp,recip,?_⟩,?_⟩
    · intro d hd
      have same := hall _ (replay d hd)
      refine ⟨(h d hd).1,same.1,?_⟩
      have eq : F d = leafSource (present d).2.2.2.1 (present d).2.2.2.2 := by
        funext k j L
        exact (agreeOnEvents_iff _ _ _).mp ((h d hd).2 k j L)
      rw [eq]
      exact Option.some.inj same.2.1
    · rintro Q ⟨_,_,_,hq⟩
      have eq : rowParents Q = rowParents P :=
        (congrArg Prod.fst (congrArg Prod.fst ((hq d₀ h₀).2.2.symm))).trans
          (congrArg Prod.fst (congrArg Prod.fst (Option.some.inj (hall _ (replay d₀ h₀)).2.1)))
      funext k j
      exact parameter_unique (p := Q k j) (q := P k j)
        (congrArg (fun V => columns V k j) eq)
  · rintro ⟨⟨d₀,h₀⟩,P,⟨cp,_,_,hall⟩,_⟩
    have tests (d) (hd : Solves d) := (output_iff ((present d).2.2.2,F d)).mpr
      ⟨P,cp,(hall d hd).2.2⟩
    refine ⟨⟨d₀,h₀⟩,?_,fun d hd => ⟨(hall d hd).1,(tests d hd).2.2⟩⟩
    rw [(hall d₀ h₀).1.2.2.decode]
    exact (tests d₀ h₀).2.1

/-- Every original arc provides a nonempty law for any history. The solutions are all
implementations of its recorded column. This witnesses existence with that input fixed. -/
theorem arc_law (I : Type) [Infinite I] (p : Arc) :
    let C₀ := columns (parent p)
    let S := ImplementsColumns (I := I) f C₀
    let source := fun t : Trial A B I => leafSource t.2.2.2.1 t.2.2.2.2
    LawAccepted f C₀ S id source ∧ LawImage f C₀ S id source := by
  intro C₀ S source
  suffices good : LawAccepted f C₀ S id source from
    ⟨good,(measured_law_iff f C₀ S id source).mp good⟩
  let Y : (List A → QState B) → ChildTable := fun _ => childOutputs (parent p) 0
  obtain ⟨t,ht⟩ := replay_exists I Y f (tested_original p)
  obtain ⟨eq,adv,resp⟩ := (replay_iff Y f t).mp ht
  refine ⟨⟨t,eq,adv,(child_fit_iff _ (parent_unitary p) _).mp resp⟩,?_,?_⟩
  · dsimp only [C₀]
    rw [decode_columns (parent_unitary p)]
    have a : Tested (fromDilation (parent p)) := by
      rw [(dilation_forces _ (parent_unitary p)).2]
      exact tested_original p
    exact ((dilation_test_iff _ (parent_unitary p)).mp a).2
  · exact fun _ hd => ⟨hd,fun _ _ _ => (agreeOnEvents_iff _ _ _).mpr rfl⟩
end
end PalomarChallenge.Uniqueness.Joint
