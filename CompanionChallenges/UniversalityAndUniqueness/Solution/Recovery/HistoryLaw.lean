module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.ShiftLevels
@[expose] public section

/-!
# From a general state to the exclusion of competing predictions

This version starts at the same functional, memory and sampling interface
as candidate_law_iff. The data tests use only the four-dimensional rows,
their overlaps, four marked entries and path consistency. Neither a
preselected parameter table nor existence of a geometry is a premise.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192


/-- C2. The recovered window is independent of the chosen right inverse.
In particular a marked entry test only needs to be made once at each frame. -/
theorem same_recovered_window {J : Type} [Fintype J] (k : ℕ) (X Y : Records k J)
    (hx : WindowSpan k X)
    (hg : (windowTable k X)ᴴ * windowTable k X = (windowTable k Y)ᴴ * windowTable k Y)
    (Z R : Matrix (Address k × J) WindowIndex ℂ)
    (hz : windowTable k X * Z = 1) (hr : windowTable k X * R = 1) :
    windowTable k Y * Z = windowTable k Y * R := by
  have h := (window_recovered k X Y hx hg).2
  exact window_eq_of_span k X hx _ _ ((h _ hz).2.trans (h _ hr).2.symm)

/-- A–F. From one state, a transition with memory and a fixed query schedule,
recover one ordered pair from the measured tests. Any rival can be an arbitrary
relation on recorded outputs. Only the common response, ordered and source
tests are imposed on the rival. The coefficients are fixed separately at each
record and the marked sector tests hold for this same pair. -/
theorem history_output_rigidity {A B H : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B]
    (ω : {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)})
    (h₀ : H) :
    let Ω := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}
    ∀ step : H × Ω → A → H × Ω,
    let f := (Machine.mk Prod.snd step).answer (h₀,ω)
    ∀ {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
      (past : (k : ℕ) → (j : Word k) → J k j → List A)
      (letter : (k : ℕ) → Word k → A)
      (query : (k : ℕ) → Word k → Address (k+1) → B),
    let X : (k : ℕ) → (j : Word k) → Records k (J k j) :=
      fun k j i r => (f (past k j r)).val (query k j i)
    let Y : (k : ℕ) → (j : Word k) → Records k (J k j) :=
      fun k j i r => (f (past k j r ++ [letter k j])).val (query k j i)
    (∀ k j, (windowTable k (X k j))ᴴ * windowTable k (X k j) =
      (windowTable k (Y k j))ᴴ * windowTable k (Y k j)) →
    (∃ Z : (k : ℕ) → (j : Word k) → Matrix (Address k × J k j) WindowIndex ℂ,
      (∀ k j, windowTable k (X k j) * Z k j = 1) ∧
      let V : ParentDirections := fun k j => windowTable k (Y k j) * Z k j
      (∀ k j, MarkedTest (V k j)) ∧
      (∀ P : (k : ℕ) → Word k → Arc,
        (∀ k j, columns V k j = column (P k j)) → LoopTest P)) →
    ∃ W : ParentDirections × EventRepresentation,
      (∀ U, FitsResponses X Y U ↔ U = W) ∧
      FieldIdentity W.1 W.2 ∧ CanonicalDefectDecomposition W.1 ∧
      Matched.DetectsAction W.1 ∧ Moving.DetectsGenerators W.1 ∧
      (∀ k j L (a κ : Word L → ℝ),
        AgreeOnEvents (W.2.events k j L)
          (fun η => leafRicci W.2 k j L η -
            (a η * leafScalar W.2 k j L η) • leafMetric W.2 k j L η)
          (fun η => κ η • leafSource W.1 W.2 k j L η) ↔
        ∀ η, a η = 1/2 ∧ κ η = 1) ∧
      ∀ Law : (ParentDirections × EventRepresentation) →
        ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix) → Prop,
        ((∃ U F, Law U F) ∧ ∀ U F, Law U F → PassesReadout X Y U F) ↔
        (∀ U F, Law U F ↔ U = W ∧ F = leafEinstein W.2) := by
  intro Ω step f J inst past letter query X Y hg cert
  obtain ⟨Z,hz,tests⟩ := cert
  have hx (k) (j : Word k) : WindowSpan k (X k j) := by
    unfold WindowSpan CompleteData
    rw [← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,hz k j⟩
  obtain ⟨W,hw,hm⟩ := (measured_fit_iff X Y hx hg Z hz).mp tests
  refine ⟨W,?_,one_marked_fit_excludes X Y hx W hw hm⟩
  intro U
  exact ⟨pair_unique_of_window_span X Y hx W U hw, by rintro rfl; exact hw⟩

end
end PalomarChallenge.Uniqueness
