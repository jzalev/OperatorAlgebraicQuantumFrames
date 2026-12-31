module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.Unique
@[expose] public section

/-!
# Existence from measured data

At each frame recover U = flat(Y) Z from a right inverse of flat(X).
The entry test implies existence and uniqueness of the parameter table.
The remaining compatibility test is then necessary and sufficient. There
is no geometric witness in the data test.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- C3–C4. Under slice span and Gram agreement choose any right inverses.
The marked-entry tests and loop consistency on the recovered rows are
necessary and sufficient for existence of a marked ordered fit. The entries
force a parameter table, so the universal loop clause cannot pass vacuously. -/
theorem measured_fit_iff {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (hx : ∀ k j, WindowSpan k (X k j))
    (hg : ∀ k j, (windowTable k (X k j))ᴴ * windowTable k (X k j) =
      (windowTable k (Y k j))ᴴ * windowTable k (Y k j))
    (Z : (k : ℕ) → (j : Word k) → Matrix (Address k × J k j) WindowIndex ℂ)
    (hz : ∀ k j, windowTable k (X k j) * Z k j = 1) :
    let V : ParentDirections := fun k j => windowTable k (Y k j) * Z k j
    ((∀ k j, MarkedTest (V k j)) ∧
      (∀ P : (k : ℕ) → Word k → Arc,
        (∀ k j, columns V k j = column (P k j)) → LoopTest P)) ↔
      ∃ W, FitsResponses X Y W ∧ ∀ k j, MarkedTest (W.1 k j) := by
  intro V
  have r := fun k j =>
    (window_recovered k (X k j) (Y k j) (hx k j) (hg k j)).2 (Z k j) (hz k j)
  have hu : UnitaryDirections V := fun k j => (r k j).1
  have resp : ∀ k j, PalomarChallenge.liftWindow k (V k j) * X k j = Y k j :=
    fun k j => (r k j).2
  constructor
  · rintro ⟨hm,loops⟩
    choose P hp using fun k j => ((marked_test_iff _ (hu k j)).mp (hm k j)).exists
    have hl := loops P hp
    have ev : V = rowParents P := by
      funext k j
      exact parent_unique (hu k j) (parent_unitary (P k j) k j) (hp k j)
    refine ⟨(V,rowGeometry P),⟨resp,?_⟩,hm⟩
    change Fits (columns V) V (rowGeometry P)
    rw [ev]
    exact fit_from_loop P hl
  · rintro ⟨W,hw,hm⟩
    have eq : V = W.1 := by
      funext k j
      exact window_eq_of_span k _ (hx k j) _ _ ((resp k j).trans (hw.1 k j).symm)
    rw [eq]
    refine ⟨hm,?_⟩
    intro P hp
    have ec : columns W.1 = columns (rowParents P) := by funext k j; exact hp k j
    apply loop_of_fit P (V := W.1) (g := W.2)
    rw [← ec]
    exact hw.2

/-- F1–F3. Compare all solutions of any predicate, including a system of
PDEs, through the same readout. One forward marked fit suffices. The only
tests on each rival are the table, ordered reading and event tests. -/
theorem all_solutions_iff {J : (k : ℕ) → Word k → Type} [∀ k j, Fintype (J k j)]
    (X Y : (k : ℕ) → (j : Word k) → Records k (J k j))
    (hx : ∀ k j, WindowSpan k (X k j))
    (W : ParentDirections × EventRepresentation) (hw : FitsResponses X Y W)
    (hm : ∀ k j, MarkedTest (W.1 k j))
    {S : Type*} (Solves : S → Prop)
    (read : S → (ParentDirections × EventRepresentation) ×
       ((k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)) :
    (∃ u, Solves u) →
      ((∀ u, Solves u → PassesReadout X Y (read u).1 (read u).2) ↔
       (∀ u, Solves u → read u = (W,leafEinstein W.2))) := by
  intro he
  let Law := fun U F => ∃ u, Solves u ∧ read u = (U,F)
  have h := (one_marked_fit_excludes X Y hx W hw hm).2.2.2.2.2 Law
  have e := solution_image_iff Solves read W (leafEinstein W.2)
  constructor
  · intro tests
    have v : ∃ U F, Law U F := by
      obtain ⟨u,hu⟩ := he
      exact ⟨_,_,u,hu,rfl⟩
    apply (and_iff_right he).mp
    apply e.mp
    apply h.mp
    refine ⟨v, ?_⟩
    rintro U F ⟨u,hs,t⟩
    simpa only [t] using tests u hs
  · intro eq u hu
    exact ((h.mpr (e.mpr ⟨he,eq⟩)).2 _ _ ⟨u,hu,rfl⟩)

end
end PalomarChallenge.Uniqueness
