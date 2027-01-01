module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Proofs
@[expose] public section

namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft WindowExhaustion
open Part9Draft.ExclusionChain
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- C5. Complete identity tables have one window family even on a growing
chain. Axis 3 vanishes at the root, so no ordered fit exists. This refutes the
sufficiency of the response tests without supplying a rival ordered solution. -/
theorem identity_response_boundary :
    let X : (k : ℕ) → Word k → Records k (Address (k+1)) := fun _ _ => 1
    let realizes := fun V : ParentDirections => UnitaryDirections V ∧
      ∀ k j, PalomarChallenge.liftWindow k (V k j) * X k j = X k j
    (∀ k j, CompleteData (X k j) ∧ SameResponses k (X k j) (X k j)) ∧
    (∃! V, realizes V) ∧
    ∀ V, realizes V →
      (∃ (S : ℕ → FiniteSupport ℕ) (r : ∀ k, SupportAdvance (S k)),
        (S 0).space = initialSupport ℕ ∧
        (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
        (∀ k, Module.finrank ℂ (Module.End ℂ (S k).space) = 4^k) ∧
        AmbientWindowRealization ℕ S V) ∧
      ∀ C g, ¬ Fits C V g := by
  intro X realizes
  have hx : ∀ k j, CompleteData (X k j) := by
    intro k j
    rw [CompleteData, ← Matrix.range_mulVecLin, LinearMap.range_eq_top]
    exact Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨1, Matrix.one_mul _⟩
  have hs : ∀ k j, SameResponses k (X k j) (X k j) := fun _ _ => ⟨rfl,fun _ _ => rfl⟩
  obtain ⟨V, hv, huniq⟩ := (family_iff_responses (I := fun k _ => Address (k+1)) X X hx).mp hs
  have unique : ∃! V, realizes V := by
    refine ⟨V, ⟨hv.1, hv.2.1⟩, ?_⟩
    intro W hw
    exact huniq W ⟨hw.1, hw.2, fun k j => closed_dilation _ (hw.1 k j)⟩
  refine ⟨fun k j => ⟨hx k j,hs k j⟩, unique, ?_⟩
  intro W hw
  obtain ⟨S,r,Z,h0,hn,hd,hu,ha,hl,hfail⟩ := admitted_comparison_without_reading
  have hz : realizes Z := ⟨hu, fun k j => by rw [hl, Matrix.one_mul]⟩
  rw [unique.unique hw hz]
  exact ⟨⟨S,r,h0,hn,hd,ha⟩,hfail⟩

/-- C5. Each word yields a positive normalized functional by evaluation
at its first letter, using a fixed default at the root. Coordinate projections
give identity tables for the stipulated pasts before and after any extension. -/
theorem evaluation_history_identity :
    let A := Σ k : ℕ, Address (k+1)
    let B := A → ℂ
    ∃ (f : List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ x, 0 ≤ φ (star x * x)})
      (Q : A → B),
      (∀ i, star (Q i) = Q i ∧ Q i * Q i = Q i) ∧
      ∀ k (r i : Address (k+1)) (w : List A),
        (f (⟨k,r⟩ :: w)).val (Q ⟨k,i⟩) = (1 : Records k (Address (k+1))) i r := by
  classical
  intro A B
  let root : A := ⟨0, origin 1, origin 1⟩
  let read : A → B →ₗ[ℂ] ℂ := fun a => LinearMap.proj a
  have pos (a : A) (x : B) : 0 ≤ read a (star x * x) := by
    change 0 ≤ star (x a) * x a
    exact star_mul_self_nonneg _
  let f : List A → {φ : B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ x, 0 ≤ φ (star x * x)} :=
    fun w => ⟨read (w.headD root), rfl, pos _⟩
  let Q : A → B := fun i a => if i = a then 1 else 0
  refine ⟨f, Q, ?_, ?_⟩
  · intro i
    constructor
    · funext a
      change star (Q i a) = Q i a
      by_cases h : i = a <;> simp [Q,h]
    · funext a
      change Q i a * Q i a = Q i a
      by_cases h : i = a <;> simp [Q,h]
  · intro k r i w
    change (if (⟨k,i⟩ : A) = ⟨k,r⟩ then (1 : ℂ) else 0) = _
    simp [Matrix.one_apply]

end
end PalomarChallenge.Uniqueness
