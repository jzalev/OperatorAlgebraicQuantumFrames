module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.Recovery
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Recovery.Sampling
@[expose] public section

/-!
# What fixing the state and transitions leaves free

In the general history interface the algebra queries are supplied separately.
This example only changes those queries. For each level it uses the stationary
parent, its ordered geometry and its prescribed descendants. It says nothing
about the freedom of a readout fixed by an independent measurement rule.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily Part9Draft.ExclusionChain Part9Draft.ParentRecovery
open WindowExhaustion AdmissionAudit
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

/-- B5. With a single evaluation history and fixed pasts, changing the
queries realizes every stationary scalar level of the original construction
in the response interface. Each chosen query schedule admits exactly one
ordered pair. Different levels already differ at the empty record. -/
theorem fixed_shift_stationary_levels :
    let B := ℤ → ℂ
    let past := fun (k : ℕ) (r : Address (k+1)) =>
      List.replicate (2 * (Fintype.equivFin (Address (k+1)) r).val) ()
    ∃ f : List Unit → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ x, 0 ≤ φ (star x * x)},
      (∀ w (b : B), (f w).val b = b (w.length : ℤ)) ∧
      (∀ w (b : B), (f (w ++ [()])).val b = (f w).val (fun n => b (n+1))) ∧
      ∀ c : Level, ∃ query : (k : ℕ) → Word k → Address (k+1) → B,
        let X : (k : ℕ) → Word k → Records k (Address (k+1)) :=
          fun k j i r => (f (past k r)).val (query k j i)
        let Y : (k : ℕ) → Word k → Records k (Address (k+1)) :=
          fun k j i r => (f (past k r ++ [()])).val (query k j i)
        let p := atLevel c
        (∀ k j, CompleteData (X k j) ∧ SameResponses k (X k j) (Y k j)) ∧
        (∀ W, FitsResponses X Y W ↔ W = (parent p,geometry p)) ∧
        (∀ k j, MarkedTest (parent p k j)) ∧
        OnEveryChain (parent p) (geometry p) c.val ∧
        (∀ k j L η, leafScalar (geometry p) k j L η = c.val) := by
  intro B past
  obtain ⟨f,he,hs,all⟩ := fixed_shift_arbitrary_tables
  refine ⟨f,he,hs,?_⟩
  intro c
  let p := atLevel c
  let A : (k : ℕ) → Word k → Records k (Address (k+1)) := fun _ _ => 1
  let D : (k : ℕ) → Word k → Records k (Address (k+1)) :=
    fun k j => PalomarChallenge.liftWindow k (parent p k j)
  obtain ⟨q,hq⟩ := all A D
  refine ⟨q,?_⟩
  intro X Y t
  have x : X = A := by funext k j i r; exact (hq k j i r).1
  have y : Y = D := by funext k j i r; exact (hq k j i r).2
  rw [x,y]
  have hA (k) (j : Word k) : CompleteData (A k j) := by
    rw [CompleteData, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨1, Matrix.one_mul _⟩
  have fit : FitsResponses A D (parent p,geometry p) :=
    ⟨fun _ _ => Matrix.mul_one _, ExclusionChain.actual p⟩
  refine ⟨?_,?_,?_,?_,invariant c⟩
  · intro k j
    refine ⟨hA k j, (window_iff_responses _ _ _ (hA k j)).mpr ?_⟩
    refine ⟨parent p k j, ⟨parent_unitary p k j,Matrix.mul_one _⟩, ?_⟩
    intro U hu
    exact window_injective k ((Matrix.mul_one _).symm.trans hu.2)
  · intro W
    exact ⟨pair_unique_of_window_span A D
      (fun k j => window_span_of_complete k _ (hA k j)) _ W fit, by rintro rfl; exact fit⟩
  · intro k j
    exact (marked_test_iff _ (parent_unitary p k j)).mpr
      ⟨p,rfl,fun _ h => parameter_unique h.symm⟩
  · exact (parameter c) ▸ arc_on_every_chain (atLevel c)

end
end PalomarChallenge.Uniqueness
