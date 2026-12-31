module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.Tests
@[expose] public section

/-!
# Two reductions before choosing a family of windows

The tests on a rival determine a graph over the pairs fitting the tables.
This separates uniqueness of the recorded output from identification of
that output with the curvature expression. Both reductions hold even for
incomplete response tables.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- E5. Over each fitting pair the complete event tests leave exactly the
source record. Recovering it uses all positive joint probes, even
when several words share an event. There is no assumption of an arc or span. -/
theorem readout_graph_iff {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (W : ParentDirections × EventRepresentation)
    (F : (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) :
    PassesReadout X Y W F ↔ FitsResponses X Y W ∧ F = leafSource W.1 W.2 := by
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    funext k j L
    exact (agreeOnEvents_iff _ _ _).mp (h k j L)
  · rintro rfl k j L
    exact (agreeOnEvents_iff _ _ _).mpr rfl

/-- F2. Given one fit, uniqueness of its ordered pair is equivalent to
exclusion of every nonempty law with a different passing image. The converse
tests the full relation of passing outputs. No preferred field law is assumed. -/
theorem exclusion_iff_pair_unique {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (W : ParentDirections × EventRepresentation) (hw : FitsResponses X Y W) :
    (∀ U, FitsResponses X Y U → U = W) ↔
      ∀ Law : (ParentDirections × EventRepresentation) →
        ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) → Prop,
        ((∃ U F, Law U F) ∧ ∀ U F, Law U F → PassesReadout X Y U F) ↔
        (∀ U F, Law U F ↔ U = W ∧ F = leafSource W.1 W.2) := by
  constructor
  · intro unique Law
    have forced (U F) (p : PassesReadout X Y U F) :
        U = W ∧ F = leafSource W.1 W.2 := by
      obtain ⟨hu,eq⟩ := (readout_graph_iff X Y U F).mp p
      obtain rfl := unique U hu
      exact ⟨rfl,eq⟩
    constructor
    · rintro ⟨⟨V,G,ex⟩,all⟩ U F
      obtain ⟨rfl,rfl⟩ := forced V G (all _ _ ex)
      exact ⟨fun l => forced _ _ (all _ _ l), by rintro ⟨rfl,rfl⟩; exact ex⟩
    · intro h
      refine ⟨⟨W, _, (h _ _).mpr ⟨rfl,rfl⟩⟩, ?_⟩
      intro U F hUF
      obtain ⟨rfl,rfl⟩ := (h U F).mp hUF
      exact (readout_graph_iff _ _ _ _).mpr ⟨hw,rfl⟩
  · intro e U hu
    have member (V) (hv : FitsResponses X Y V) :
        PassesReadout X Y V (leafSource V.1 V.2) :=
      (readout_graph_iff _ _ _ _).mpr ⟨hv,rfl⟩
    have a := (e (PassesReadout X Y)).mp ⟨⟨W, _, member W hw⟩, fun _ _ h => h⟩
    exact ((a _ _).mp (member U hu)).1

/-- D2. A non-Einstein passing record exists exactly when an ordered fit
violates the field identity. No uniqueness, column, span or loop hypothesis
is needed. This also covers empty data classes without inferring existence. -/
theorem contrary_output_iff {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j)) :
    (∃ W F, PassesReadout X Y W F ∧ F ≠ leafEinstein W.2) ↔
    (∃ W, FitsResponses X Y W ∧ ¬ FieldIdentity W.1 W.2) := by
  have link (W : ParentDirections × EventRepresentation) :
      FieldIdentity W.1 W.2 ↔ leafSource W.1 W.2 = leafEinstein W.2 := by
    unfold FieldIdentity
    rw [sourceNormalization_eq_one]
    simp only [one_smul]
    constructor
    · intro h
      funext k j L η
      exact (h.2 k j L η).symm
    · intro h
      refine ⟨one_ne_zero, ?_⟩
      intro k j L η
      rw [h]
  constructor
  · rintro ⟨W,F,p,h⟩
    obtain ⟨fit,rfl⟩ := (readout_graph_iff _ _ _ _).mp p
    exact ⟨W,fit,fun field => h ((link W).mp field)⟩
  · rintro ⟨W,hf,h⟩
    exact ⟨W,_,(readout_graph_iff _ _ _ _).mpr ⟨hf,rfl⟩,fun e => h ((link W).mpr e)⟩

end
end PalomarChallenge.Uniqueness
