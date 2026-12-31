module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Forward
@[expose] public section

/-!
# Start at one quantum state and compare arbitrary candidate laws

A law is represented by its allowed pairs of outputs at a fixed input.
This includes relations and projections of models with hidden variables.
No assumption of determinism, differentiability or a form of equation is
made for the law. The transition in each history can carry memory.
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

/-- A1. Fix a state ω. Exactly the histories with empty-word value ω arise
by some transition with the past as memory. This proves coverage. The update can
vary, while the earlier representation theorem fixes the minimal realization. -/
theorem state_history_iff {A B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B]
    (ω : {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)})
    (f : List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}) :
    let Ω := {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)}
    f [] = ω ↔ ∃ step : (List A × Ω) → A → (List A × Ω),
      (Machine.mk Prod.snd step).answer ([],ω) = f := by
  intro Ω
  constructor
  · intro h
    let step : (List A × Ω) → A → (List A × Ω) :=
      fun z a => (z.1 ++ [a], f (z.1 ++ [a]))
    let N : Machine A Ω (List A × Ω) := ⟨Prod.snd,step⟩
    have act (j w : List A) : N.reach (j, f j) w = (j ++ w, f (j ++ w)) := by
      induction w generalizing j with
      | nil => simp [Machine.reach]
      | cons a w ih =>
        change N.reach (j ++ [a], f (j ++ [a])) w = _
        rw [ih]
        simp
    refine ⟨step, ?_⟩
    funext w
    change (N.reach ([],ω) w).2 = f w
    rw [← h, act, List.nil_append]
  · rintro ⟨step,rfl⟩
    rfl

/-- F2. With the transition and query schedule fixed, use the second
conjunct of quantum_history_exclusion under its span, response, arc and loop
hypotheses. A nonempty relation passes the table, ordered and source tests on
every output iff its image is the constructed singleton. The parent determines
the marked sector tests. The law has no independent particle argument. -/
theorem candidate_law_iff {A B H : Type*} [Ring B] [StarRing B]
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
    (∀ k j, CompleteData (X k j)) →
    (∀ k j, SameResponses k (X k j) (Y k j)) →
    ∀ P : (k : ℕ) → Word k → Arc,
      (∀ k j, ∃ (Z : Matrix (J k j) (Address (k+1)) ℂ) (z : Address k),
        X k j * Z = 1 ∧
        closedColumn (sampledWindow k (Y k j * Z) z) = column (P k j)) →
      LoopTest P →
      let Outputs := (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix
      let W₀ := (rowParents P,rowGeometry P)
      let F₀ : Outputs := fun k j L => leafEinstein W₀.2 k j L
      FieldIdentity W₀.1 W₀.2 ∧ CanonicalDefectDecomposition W₀.1 ∧
      Matched.DetectsAction W₀.1 ∧ Moving.DetectsGenerators W₀.1 ∧
      (∀ k j L (a κ : Word L → ℝ),
        AgreeOnEvents (W₀.2.events k j L)
          (fun η => leafRicci W₀.2 k j L η -
            (a η * leafScalar W₀.2 k j L η) • leafMetric W₀.2 k j L η)
          (fun η => κ η • leafSource W₀.1 W₀.2 k j L η) ↔
        ∀ η, a η = 1/2 ∧ κ η = 1) ∧
      ∀ Law : (ParentDirections × EventRepresentation) → Outputs → Prop,
        ((∃ W F, Law W F) ∧
         (∀ W F, Law W F →
           (∀ k j, PalomarChallenge.liftWindow k (W.1 k j) * X k j = Y k j) ∧
           Fits (columns W.1) W.1 W.2 ∧
           ∀ k j L, AgreeOnEvents (W.2.events k j L) (F k j L)
             (leafSource W.1 W.2 k j L))) ↔
        (∀ W F, Law W F ↔ W = W₀ ∧ F = F₀) := by
  intro Ω step f J inst past letter query X Y hx hs P hc hl Outputs W₀ F₀
  obtain ⟨hu, hall⟩ :=
    (quantum_history_exclusion H f past letter query).2 hx hs P hc hl
  obtain ⟨V, hv⟩ := hu.exists
  have ev : V = W₀ := (hall V hv).1
  subst V
  obtain ⟨_,hf,hd,ha,hg,hout⟩ := hall W₀ hv
  refine ⟨hf,hd,ha,hg,fun k j L => (hout k j L).2, ?_⟩
  intro Law
  constructor
  · rintro ⟨⟨U,G,hu'⟩,tests⟩
    have forced (W F) (h : Law W F) : W = W₀ ∧ F = F₀ := by
      obtain ⟨he,hr,ht⟩ := tests W F h
      have e : W = W₀ := (hall W ⟨he,hr⟩).1
      subst W
      exact ⟨rfl, funext fun k => funext fun j => funext fun L =>
        ((hout k j L).1 _).mp (ht k j L)⟩
    intro W F
    refine ⟨forced W F, ?_⟩
    rintro ⟨rfl',rfl''⟩
    obtain ⟨eu,eg⟩ := forced U G hu'
    rwa [rfl',rfl'',← eu,← eg]
  · intro exactLaw
    refine ⟨⟨W₀,F₀,(exactLaw W₀ F₀).mpr ⟨rfl,rfl⟩⟩, ?_⟩
    intro W F h
    obtain ⟨e,t⟩ := (exactLaw W F).mp h
    subst W
    subst F
    exact ⟨hv.1,hv.2,fun k j L => ((hout k j L).1 _).mpr rfl⟩

/-- F1. Fix a common readout of PDE solutions or any solution predicate.
Its image is the specified singleton iff a solution exists and all solutions
have that output. Include any further history requirement in the predicate. -/
theorem solution_image_iff {U W F : Type*} (Solves : U → Prop)
    (read : U → W × F) (w₀ : W) (f₀ : F) :
    (∀ w f, (∃ u, Solves u ∧ read u = (w,f)) ↔ w = w₀ ∧ f = f₀) ↔
    (∃ u, Solves u) ∧ ∀ u, Solves u → read u = (w₀,f₀) := by
  constructor
  · intro h
    obtain ⟨u,hu,_⟩ := (h w₀ f₀).mpr ⟨rfl,rfl⟩
    refine ⟨⟨u,hu⟩,?_⟩
    intro v hv
    have p := (h (read v).1 (read v).2).mp ⟨v,hv,rfl⟩
    exact Prod.ext p.1 p.2
  · rintro ⟨⟨u,hu⟩,p⟩ w f
    constructor
    · rintro ⟨v,hv,e⟩
      exact Prod.mk.inj (e.symm.trans (p v hv))
    · rintro ⟨rfl,rfl⟩
      exact ⟨u,hu,p u hu⟩

end
end PalomarChallenge.Uniqueness
