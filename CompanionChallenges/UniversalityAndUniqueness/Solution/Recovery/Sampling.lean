module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.StateInput
@[expose] public section

/-!
# Changing the questions while holding the history fixed

The algebra consists of complex functions on the integers. A single shift
advances the state through the evaluation functionals. Pasts are fixed
before the two tables are given. Queries are allowed to depend on the
tables, but each query must be the same before and after the step.
-/

namespace PalomarChallenge.Uniqueness
open WindowExhaustion
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- One fixed history, one shift and fixed even-length pasts admit any two
complex response tables by varying the algebra queries. The construction
uses one query per row for both readings and all columns. It does not give
two outputs for the same queries. -/
theorem fixed_shift_arbitrary_tables :
    let B := ℤ → ℂ
    let past := fun (k : ℕ) (r : Address (k+1)) =>
      List.replicate (2 * (Fintype.equivFin (Address (k+1)) r).val) ()
    ∃ f : List Unit → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ x, 0 ≤ φ (star x * x)},
      (∀ w (b : B), (f w).val b = b (w.length : ℤ)) ∧
      (∀ w (b : B), (f (w ++ [()])).val b = (f w).val (fun n => b (n+1))) ∧
      ∀ X Y : (k : ℕ) → Word k → Records k (Address (k+1)),
        ∃ query : (k : ℕ) → Word k → Address (k+1) → B,
          ∀ k j i r, (f (past k r)).val (query k j i) = X k j i r ∧
            (f (past k r ++ [()])).val (query k j i) = Y k j i r := by
  classical
  intro B past
  let read : ℤ → B →ₗ[ℂ] ℂ := fun n => LinearMap.proj n
  have pos (n : ℤ) (x : B) : 0 ≤ read n (star x * x) := by
    change 0 ≤ star (x n) * x n
    exact star_mul_self_nonneg _
  let f : List Unit → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ x, 0 ≤ φ (star x * x)} :=
    fun w => ⟨read (w.length : ℤ), rfl, pos _⟩
  refine ⟨f, fun _ _ => rfl, ?_, ?_⟩
  · intro w b
    change b ((w ++ [()]).length : ℤ) = b ((w.length : ℤ) + 1)
    simp
  intro X Y
  let slot (k : ℕ) (u : Address (k+1) × Bool) : ℤ :=
    ((2 * (Fintype.equivFin (Address (k+1)) u.1).val + if u.2 then 1 else 0 : ℕ) : ℤ)
  have distinct (k : ℕ) : Function.Injective (slot k) := by
    rintro ⟨r,t⟩ ⟨s,u⟩ h
    dsimp [slot] at h
    have hrs : r = s := by
      apply (Fintype.equivFin (Address (k+1))).injective
      apply Fin.ext
      split_ifs at h <;> omega
    subst s
    cases t <;> cases u <;> simp_all
  let entries (k : ℕ) (j : Word k) (i : Address (k+1)) (u : Address (k+1) × Bool) :=
    if u.2 then Y k j i u.1 else X k j i u.1
  let query (k : ℕ) (j : Word k) (i : Address (k+1)) : B :=
    Function.extend (slot k) (entries k j i) (fun _ => 0)
  refine ⟨query, ?_⟩
  intro k j i r
  change query k j i ((past k r).length : ℤ) = _ ∧
    query k j i ((past k r ++ [()]).length : ℤ) = _
  have data (t : Bool) : query k j i (slot k (r,t)) = entries k j i (r,t) :=
    (distinct k).extend_apply _ _ _
  constructor
  · simpa [past,slot,entries] using data false
  · simpa [past,slot,entries] using data true

end
end PalomarChallenge.Uniqueness
