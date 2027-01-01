module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Exclusion
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.IdentityTest
@[expose] public section

/-!
# From state answers to the exclusion test

The alphabet, state algebra and history law are arbitrary. The sampling
schedule and algebra elements used as queries are supplied data. The
response tests are properties of their answers. They do not mention a
field law or a spectrum. See IdentityTest for the limit of these tests.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- C2. Spanning gives XZ = I and forces any comparison to equal YZ.
Gram and inherited insertion tests give existence, unitarity and factorization
through one window. Its full recording column still needs a separate image test. -/
theorem comparison_from_responses {J : Type} [Fintype J]
    (k : ℕ) (X Y : Records k J) (hx : CompleteData X) (h : SameResponses k X Y) :
    (∃ Z : Matrix J (Address (k+1)) ℂ, X * Z = 1) ∧
    ∀ Z : Matrix J (Address (k+1)) ℂ, X * Z = 1 →
      IsMatrixUnitary (Y * Z) ∧ WindowExhaustion.Preserves k (Y * Z) ∧
      (Y * Z) * X = Y ∧
      ∀ M : Superoperator (FrameIndex (k+1)), M * X = Y → M = Y * Z := by
  refine ⟨right_inverse hx, ?_⟩
  intro Z hz
  obtain ⟨W, ⟨hw,he⟩,hu⟩ := (window_iff_responses k X Y hx).mp h
  have eq : Y * Z = PalomarChallenge.liftWindow k W := by
    rw [← he, Matrix.mul_assoc, hz, Matrix.mul_one]
  rw [eq]
  have hc := (unique_window_iff k _).mpr
    ⟨W, ⟨hw,rfl⟩, fun _ e => window_injective k e.2.symm⟩
  exact ⟨hc.1,hc.2,he,fun _ e => response_unique hx (e.trans he.symm)⟩

/-- A2 and C–E use the same history. The first conjunct specializes the
representation theorem. The second needs the response, complete column and loop
hypotheses. Its proof reconstructs the comparison independently of the first. -/
theorem quantum_history_exclusion {A B : Type*} [Ring B] [StarRing B]
    [Algebra ℂ B] [StarModule ℂ B] (S : Type*)
    (f : List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)})
    {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (past : (k : ℕ) → (j : Word k) → J k j → List A)
    (letter : (k : ℕ) → Word k → A)
    (query : (k : ℕ) → Word k → Address (k+1) → B) :
    (∀ (N : Machine A {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b : B, 0 ≤ φ (star b * b)} S)
      (r : S), N.Reachable r → N.Separated →
      (N.answer r = f ↔ ∃! e, N.Relabels (canonical f) r (point f []) e)) ∧
    (let X : (k : ℕ) → (j : Word k) → Records k (J k j) :=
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
       let fits := fun W : ParentDirections × EventRepresentation =>
         (∀ k j, PalomarChallenge.liftWindow k (W.1 k j) * X k j = Y k j) ∧
         Fits (columns W.1) W.1 W.2
       (∃! W, fits W) ∧ ∀ W, fits W →
         W = (rowParents P, rowGeometry P) ∧ FieldIdentity W.1 W.2 ∧
         CanonicalDefectDecomposition W.1 ∧ Matched.DetectsAction W.1 ∧
         Moving.DetectsGenerators W.1 ∧
         ∀ k j L,
           (∀ F : Word L → EventMatrix,
             AgreeOnEvents (W.2.events k j L) F (leafSource W.1 W.2 k j L) ↔
               F = leafEinstein W.2 k j L) ∧
           (∀ a κ : Word L → ℝ,
             AgreeOnEvents (W.2.events k j L)
               (fun η => leafRicci W.2 k j L η -
                 (a η * leafScalar W.2 k j L η) • leafMetric W.2 k j L η)
               (fun η => κ η • leafSource W.1 W.2 k j L η) ↔
               ∀ η, a η = 1/2 ∧ κ η = 1)) := by
  refine ⟨(functional_history_representation S f).2.2.2, ?_⟩
  intro X Y hx hs P hc hl fits
  choose Z z hr hz using hc
  let M := fun k j => Y k j * Z k j
  have recov := fun k j =>
    (comparison_from_responses k (X k j) (Y k j) (hx k j) (hs k j)).2 (Z k j) (hr k j)
  have hm : ∀ k j, IsMatrixUnitary (M k j) ∧ WindowExhaustion.Preserves k (M k j) :=
    fun k j => ⟨(recov k j).1,(recov k j).2.1⟩
  let viaM := fun W : ParentDirections × EventRepresentation =>
    (∀ k j, M k j = PalomarChallenge.liftWindow k (W.1 k j)) ∧ Fits (columns W.1) W.1 W.2
  have same (W) : viaM W ↔ fits W := by
    constructor
    · rintro ⟨e,h⟩
      refine ⟨?_,h⟩
      intro k j
      rw [← e k j]
      exact (recov k j).2.2.1
    · rintro ⟨e,h⟩
      exact ⟨fun k j => ((recov k j).2.2.2 _ (e k j)).symm,h⟩
  obtain ⟨unique, law⟩ := comparison_exclusion P M hm (fun k j => ⟨z k j,hz k j⟩) hl
  refine ⟨(existsUnique_congr same).mp unique, ?_⟩
  intro W h
  obtain ⟨eq, field, sectors, action, gens, output⟩ := law W ((same W).mpr h)
  exact ⟨eq,field,sectors,action,gens,fun k j L =>
    ⟨(output k j L).1, (output k j L).2.2.2⟩⟩

end
end PalomarChallenge.Uniqueness
