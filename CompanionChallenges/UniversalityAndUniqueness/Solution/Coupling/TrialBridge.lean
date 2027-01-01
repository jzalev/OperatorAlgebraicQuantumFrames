module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.MeasuredReplay
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.AdvanceTransport
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recording.OrderedLabels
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

open BoundaryV2.OrbitUniqueness
variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Infinite I]

/-- A competitor need only provide its implementation, moving support and unitary comparison.
If it reproduces the child action, the entire ordered geometry exists and is unique. -/
theorem complete_trial (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (hy : Tested (Y f))
    {H : Type} (M : Machine A (QState B) H) (s : H) (hs : M.answer s = f)
    (T : ℕ → FiniteSupport I) (F : ℕ → positionHilbert I → positionHilbert I)
    (ht : Advances T F) (V : ParentDirections) (hv : UnitaryDirections V) :
    (∃! g, Replays Y f (⟨H,M,s⟩,T,F,V,g)) ↔ childOutputs V 0 = Y (M.answer s) := by
  constructor
  · rintro ⟨g,h,_⟩
    exact h.2.2.2
  · intro h
    obtain ⟨U,⟨_,_,hu,geom⟩,_⟩ := measured_parent _ hy
    have e := (hu V hv).mp (h.trans (congrArg Y hs))
    subst U
    obtain ⟨g,hg,only⟩ := geom
    exact ⟨g,⟨hs,ht,hg,h⟩,fun g' hg' => only g' hg'.2.2.1⟩

/-- On total stationary records, the raw competitor starts as a function. The initial support,
least forward spans and scalar return test derive its advances. Matching four measured columns
then forces its geometry. The statement needs no field tensor, target parent or advance witness. -/
theorem stationary_trial (Y : (List A → QState B) → ChildTable) (f : List A → QState B) (hy : Tested (Y f))
    {H : Type} (M : Machine A (QState B) H) (s : H) (hs : M.answer s = f)
    (T : ℕ → FiniteSupport I) (F : ℕ → positionHilbert I → positionHilbert I)
    (h0 : (T 0).space = initialSupport I)
    (next : ∀ k (N : Submodule ℂ (positionHilbert I)), (T (k+1)).space ≤ N ↔
      (T k).space ≤ N ∧ ∀ x ∈ (T k).space, F k x ∈ N)
    {ι : ℕ → Type} (w : ∀ k, ι k → (T k).space) (hw : ∀ k, Total (w k))
    (a : ∀ k, ℤ → ι k → positionHilbert I)
    (ha : ∀ k i, a k 0 i = (w k i : positionHilbert I))
    (ht : ∀ k, Total (fun p : ℤ × ι k => a k p.1 p.2))
    (hshift : ∀ k n i, F k (a k n i) = a k (n+1) i)
    (hresp : ∀ k n i x, inner ℂ (a k (n+1) i) (F k x) = inner ℂ (a k n i) x)
    (V : ParentDirections) (hv : UnitaryDirections V) :
    (∃! g, Replays Y f (⟨H,M,s⟩,T,F,V,g)) ↔
    (∀ k (n : ℕ), ∃ c : ℂ, ∀ i j, inner ℂ (a k 0 i) (a k n j) =
      c * inner ℂ (a k 0 i) (a k 0 j)) ∧ childOutputs V 0 = Y (M.answer s) := by
  have test := advances_iff_stationary_answers T F h0 next w hw a ha ht hshift hresp
  constructor
  · rintro ⟨g,h,_⟩
    exact ⟨test.mp h.2.1,h.2.2.2⟩
  · rintro ⟨ret,hit⟩
    exact (complete_trial Y f hy M s hs T F (test.mpr ret) V hv).mpr hit

/-- A different tensor prediction fails a concrete positive event probe with weight one.
The event is the image of a word. Its fibre can contain many other words. -/
theorem separating_probe (V : ParentDirections) (g : EventRepresentation) (h : FieldIdentity V g)
    (F : (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) (diff : F ≠ leafEinstein g) :
    ∃ (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (ρ : Operator (Word L × Copies SourceIndex 0)) (α β : Fin 4),
      let x := g.events k j L
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ eventWeight L 0 ρ x {x η} = 1 ∧
      snapshotValue L 0 ρ x (fun u => (F k j L u α β : ℂ)) (x η) ≠
      snapshotValue L 0 ρ x (fun u => (leafSource V g k j L u α β : ℂ)) (x η) := by
  classical
  by_contra bad
  apply diff
  funext k j L η
  ext α β
  let t : Copies SourceIndex 0 := ()
  let x := g.events k j L
  let ρ := E (η,t) (η,t)
  have hw : eventWeight L 0 ρ x {x η} = 1 := probe_reads_label 0 x η t (fun _ => 1)
  have hp := record_probe (η,t)
  have he : snapshotValue L 0 ρ x (fun u => (F k j L u α β : ℂ)) (x η) =
      snapshotValue L 0 ρ x (fun u => (leafSource V g k j L u α β : ℂ)) (x η) :=
    Classical.byContradiction fun ne => bad ⟨k,j,L,η,ρ,α,β,hp.1,hp.2,hw,ne⟩
  rw [snapshotValue,snapshotValue,hw,div_one,div_one] at he
  unfold ρ at he
  rw [probe_reads_label,probe_reads_label] at he
  have ef : leafEinstein g k j L η = leafSource V g k j L η := by
    simpa only [sourceNormalization_eq_one,one_smul] using h.2 k j L η
  rw [ef]
  exact Complex.ofReal_injective he

end
end PalomarChallenge.Uniqueness.Joint
