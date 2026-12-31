module
public import Solution.TransitionLift
public import Solution.PartialInnovation
@[expose] public section

/-!
# From response histories to whole-frame moves

The alphabet and state type are arbitrary. Linear representation of a
given update, compatibility with the inherited action, and preservation
of the complete ensemble are tested separately.
-/

namespace PalomarChallenge.Uniqueness
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

section Histories
open TransitionLift

/-- Fix any state encoding by finite matrices and a transition for each input
letter. Exactly one family of linear operators realizes every word precisely when,
for each letter, the update preserves all complex linear relations and the encoded
states span the matrix space. The letter quantifier includes the case of an empty
alphabet. -/
theorem histories_unique_iff {A S ι : Type} [Fintype ι] [DecidableEq ι]
    (X : S → Operator ι) (step : A → S → S) :
    (∃! D : A → Superoperator ι,
      ∀ w s, act (product D w) (X s) = X (run step w s)) ↔
    ∀ a, PreservesRelations X (X ∘ step a) ∧
      Submodule.span ℂ (Set.range X) = ⊤ := by
  classical
  have letters (D : A → Superoperator ι) :
      (∀ w s, act (product D w) (X s) = X (run step w s)) ↔
        ∀ a s, act (D a) (X s) = X (step a s) := by
    constructor
    · intro h a s
      simpa [product, run] using h [a] s
    · intro h w s
      induction w generalizing s with
      | nil => exact act_one (X s)
      | cons a w ih => rw [product, act_mul, h, run, Function.comp_apply, ih]
  constructor
  · rintro ⟨D, hd, unique⟩ a
    apply (unique_superoperator_iff X (X ∘ step a)).mp
    refine ⟨D a, (letters D).mp hd a, ?_⟩
    intro E he
    -- A competing operator on one letter extends to a competing family.
    refine Function.update_eq_self_iff.mp (unique (Function.update D a E) ?_)
    apply (letters _).mpr
    exact (Function.forall_update_iff D (fun b F => ∀ s, act F (X s) = X (step b s))).mpr
      ⟨he, fun b _ => (letters D).mp hd b⟩
  · intro h
    obtain ⟨D, hd⟩ := (history_superoperator_iff X step).mpr (fun a => (h a).1)
    refine ⟨D, hd, ?_⟩
    intro E he
    funext a
    exact ((unique_superoperator_iff X (X ∘ step a)).mpr (h a)).unique
      ((letters E).mp he a) ((letters D).mp hd a)

open ResponseHistory

/-- Start with arbitrary answers to finite words and encode the resulting
continuation tables as matrices. A unique family of linear updates for every past
and future word exists exactly when each letter passes the relation and span tests.
Reachability lets the proof check all canonical states through their histories. -/
theorem canonical_histories_unique_iff {A O ι : Type} [Fintype ι] [DecidableEq ι]
    (f : List A → O) (X : ResponseHistory.State f → Operator ι) :
    (∃! D : A → Superoperator ι, ∀ j w : List A,
      act (product D w) (X (point f j)) = X (point f (j ++ w))) ↔
    ∀ a, PreservesRelations X (fun s => X ((canonical f).step s a)) ∧
      Submodule.span ℂ (Set.range X) = ⊤ := by
  let step := fun (a : A) s => (canonical f).step s a
  -- Identify the two library conventions for running a word. The committed
  -- canonical_reach theorem then supplies the full residual-state calculation.
  have reach (w : List A) (s : ResponseHistory.State f) :
      run step w s = (canonical f).reach s w := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => exact ih (step a s)
  have onto : Function.Surjective (point f) := by
    simpa only [Function.Surjective, Machine.Reachable, canonical_reach, List.nil_append]
      using (representation (S := ResponseHistory.State f) f).2.1
  refine Iff.trans ?_ (histories_unique_iff X step)
  apply existsUnique_congr
  intro D
  rw [forall_comm]
  apply forall_congr'
  intro w
  rw [onto.forall]
  simp only [reach, canonical_reach]

end Histories

/-- On a nonempty finite support with two copies, a unitary comparison commutes
with the entire inherited matrix action exactly when it acts through a unique
unitary on the copy factor. Each nonzero Pauli component is a measured outcome in
the corresponding sector. -/
theorem two_copy_unique_iff {ι : Type} [Fintype ι] [DecidableEq ι]
    (base : ι) (M : Operator (ι × Fin 2)) :
    ((∀ A : Operator ι, M * (A ⊗ₖ (1 : Operator (Fin 2))) = (A ⊗ₖ 1) * M) ∧
      IsMatrixUnitary M) ↔
    ∃! W : Operator (Fin 2), IsMatrixUnitary W ∧ M = (1 : Operator ι) ⊗ₖ W ∧
      ∀ μ : Fin 4, BoundaryV2.act (BoundaryV2.pauliLine μ) W ≠ 0 →
        ∃ o : BoundaryV2.MeasuredOutcome, o.direction = W ∧
          o.component = BoundaryV2.act (BoundaryV2.pauliLine μ) W ∧ o.sector = μ := by
  constructor
  · rintro ⟨hc, hu⟩
    obtain ⟨W, hw, hM, ho⟩ :=
      BoundaryV2.compatible_two_copy_unitary_pauli_classification base M hc hu
    refine ⟨W, ⟨hw, hM, ho⟩, ?_⟩
    rintro Z ⟨_, hz, _⟩
    ext i j
    have e := congrArg (fun B : Operator (ι × Fin 2) => B (base,i) (base,j))
      (hz.symm.trans hM)
    simpa [Matrix.kroneckerMap_apply] using e
  · rintro ⟨W, ⟨hw, hM, _⟩, _⟩
    exact (BoundaryV2.two_copy_unitary_commutant base M).mpr ⟨W, hw, hM⟩

/-- The earlier stationary counterexample has successive support dimensions 1, 2
and 3. Its failure to retain the old action explains why it does not refute the
admitted-chain induction. -/
theorem stationary_without_inheritance :
    ∃ (S : Submodule ℂ (positionHilbert ℕ)) (V₀ : positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ),
      let R := BoundaryV2.forwardSupport S V₀
      Module.finrank ℂ S = 1 ∧ ∃ two : Module.finrank ℂ R = 2,
      letI : FiniteDimensional ℂ R := Module.finite_of_finrank_pos (by rw [two]; decide)
      ∀ U : HSColumns ℕ ≃ₗᵢ[ℂ] HSColumns ℕ,
        ∃ V : BoundaryV2.CompatibleCompletion R U → positionHilbert ℕ ≃ₗᵢ[ℂ] positionHilbert ℕ,
          let W := V (BoundaryV2.selfCompletion R U)
          let T := BoundaryV2.forwardSupport R W
          BoundaryV2.PartialInnovation.Preserves R U V ∧ innovation R W ≠ 0 ∧
          Module.finrank ℂ T = 3 ∧ Module.finrank ℂ (Module.End ℂ T) = 9 ∧
          ¬ ∃ r : RealizedAdvance R, r.direction = W := by
  obtain ⟨S, V₀, one, two, h⟩ := BoundaryV2.PartialInnovation.closed_counterexample
  let R := BoundaryV2.forwardSupport S V₀
  let _ : FiniteDimensional ℂ R := Module.finite_of_finrank_pos (by
    rw [show Module.finrank ℂ R = 2 from two]
    decide)
  refine ⟨S, V₀, one, two, ?_⟩
  intro U
  obtain ⟨V, _, hp, three, failure⟩ := h U (fun _ => V₀)
  let W := V (BoundaryV2.selfCompletion R U)
  let T := BoundaryV2.forwardSupport R W
  have h3 : Module.finrank ℂ T = 3 := three
  let _ : FiniteDimensional ℂ T := Module.finite_of_finrank_pos (by rw [h3]; decide)
  refine ⟨V, hp, failure.2.1, three, ?_, ?_⟩
  · change Module.finrank ℂ (Module.End ℂ T) = 9
    rw [Module.finrank_linearMap, h3]
  · rintro ⟨r, hr⟩
    apply failure.2.2.2.2.2
    rw [← hr]
    exact ⟨r.sourceStep⟩

end
end PalomarChallenge.Uniqueness
