module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.JointCriterion
@[expose] public section

namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part9Draft.ArcFamily
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false

variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Infinite I]
variable {D : Type*} (Y : (List A → QState B) → ChildTable)
  (Solves : (List A → QState B) → D → Prop)
  (Presents : (List A → QState B) → D → Trial A B I → Prop)
  (F : (List A → QState B) → D → Trial A B I →
    (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)

/-- On each tested replay, a prediction differs from the Einstein table iff a
positive trace-one probe separates it from the intrinsic source at an event of
weight one. The witness uses the same history, solution and presentation. -/
theorem law_counterprediction_iff :
    ∀ f d t, Solves f d → Presents f d t → Tested (Y f) → Replays Y f t →
    let V := t.2.2.2.1
    let g := t.2.2.2.2
    F f d t ≠ leafEinstein g ↔
      ∃ (k : ℕ) (j : Word k) (L : ℕ) (η : Word L)
        (ρ : Operator (Word L × Copies SourceIndex 0)) (α β : Fin 4),
        let x := g.events k j L
        ρ.PosSemidef ∧ ρ.trace = 1 ∧ eventWeight L 0 ρ x {x η} = 1 ∧
        snapshotValue L 0 ρ x (fun u => (F f d t k j L u α β : ℂ)) (x η) ≠
        snapshotValue L 0 ρ x (fun u => (leafSource V g k j L u α β : ℂ)) (x η) := by
  intro f d t _ _ hy ht V g
  obtain ⟨field,sep⟩ := replay_field Y f hy t ht
  refine ⟨sep (F f d t), ?_⟩
  rintro ⟨k,j,L,η,ρ,α,β,_,_,_,ne⟩ eq
  have e : leafEinstein g k j L = leafSource V g k j L := by
    funext u
    simpa only [sourceNormalization_eq_one,one_smul] using field.2 k j L u
  exact ne (by rw [eq,e])

/-- An arbitrary solution relation, including one defined by PDEs, can have
many solutions per history and many presentations per solution. On its tested
replays, passing every positive-weight source comparison is equivalent to
predicting each trial's own Einstein table. Solutions without such a presentation
are outside both tests. With no tested replay both universal statements are vacuous. -/
theorem law_predictions_iff :
    (∀ f d t, Solves f d → Presents f d t → Tested (Y f) → Replays Y f t →
      ∀ k j L, AgreeOnEvents (t.2.2.2.2.events k j L) (F f d t k j L)
        (leafSource t.2.2.2.1 t.2.2.2.2 k j L)) ↔
    ∀ f d t, Solves f d → Presents f d t → Tested (Y f) → Replays Y f t →
      F f d t = leafEinstein t.2.2.2.2 := by
  constructor
  · intro tests f d t hd hp hy ht
    by_contra diff
    obtain ⟨k,j,L,η,ρ,α,β,pos,tr,hw,ne⟩ :=
      (law_counterprediction_iff Y Solves Presents F f d t hd hp hy ht).mp diff
    exact ne (tests f d t hd hp hy ht k j L 0 ρ pos tr _ (by rw [hw]; simp) α β)
  · intro eq f d t hd hp hy ht k j L
    apply (agreeOnEvents_iff _ _ _).mpr
    rw [eq f d t hd hp hy ht]
    funext η
    simpa only [sourceNormalization_eq_one,one_smul] using
      (replay_field Y f hy t ht).1.2 k j L η

end
end PalomarChallenge.Uniqueness.Joint
