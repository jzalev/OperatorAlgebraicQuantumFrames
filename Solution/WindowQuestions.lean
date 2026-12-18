module
public import Solution.SpanningResponses
@[expose] public section

/-!
# A small Hermitian family of questions for the inherited action

For spanning input columns, the diagonal questions and one coherent question
suffice. Each answer is a full matrix of inner products on record columns.
The hypotheses do not reduce to diagonal probabilities of one input.
The all-ones operator is the outer product of the constant vector with itself,
hence a rank-one projection up to the fixed scale |D|. We use the unscaled
operator to avoid a choice of normalization in the matrix-unit identity.
-/

namespace PalomarChallenge.WindowExhaustion
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {R D : Type} [Fintype R] [Fintype D] [DecidableEq D]

/-- The coherent question on the old factor. -/
def coherentQuestion (D : Type) : Operator D := fun _ _ => 1

theorem diagonal_question (i : D) : IsProjection (E i i) := by
  constructor
  · ext a b
    by_cases ha : i = a <;> by_cases hb : i = b <;>
      simp [E, Matrix.conjTranspose_apply, Matrix.single_apply, ha, hb]
  · simp [E]

omit [DecidableEq D] in
theorem coherent_question (d : D) :
    (coherentQuestion D)ᴴ = coherentQuestion D ∧
    (coherentQuestion D).rank = 1 ∧
    coherentQuestion D * coherentQuestion D =
      (Fintype.card D : ℂ) • coherentQuestion D := by
  refine ⟨?_,?_,?_⟩
  · ext a b
    simp [Matrix.conjTranspose_apply, coherentQuestion]
  · have hcol : Set.range (coherentQuestion D).col = {(fun _ : D => (1 : ℂ))} := by
      ext x
      constructor
      · rintro ⟨i,rfl⟩
        rfl
      · rintro rfl
        exact ⟨d,rfl⟩
    have hne : (fun _ : D => (1 : ℂ)) ≠ 0 := fun h => one_ne_zero (congrFun h d)
    rw [Matrix.rank, Matrix.range_mulVecLin, hcol]
    exact finrank_span_singleton hne
  · ext a b
    simp [Matrix.mul_apply, coherentQuestion, Matrix.smul_apply]

omit [DecidableEq D] in
theorem normalized_coherent_projection (d : D) :
    IsProjection ((Fintype.card D : ℂ)⁻¹ • coherentQuestion D) := by
  have : Nonempty D := ⟨d⟩
  have hn : (Fintype.card D : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · rw [Matrix.conjTranspose_smul, (coherent_question d).1]
    simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, (coherent_question d).2.2,
      inv_smul_smul₀ hn]

/-- This is a product identity, not a linear span claim. -/
theorem question_product (i j : D) :
    E i i * coherentQuestion D * E j j = E i j := by
  rw [E, E, Matrix.single_mul_mul_single]
  simp [coherentQuestion, E]

def AgreesOn (X Y : Matrix (D × WindowIndex) R ℂ) (A : Operator D) : Prop :=
  Xᴴ * (A ⊗ₖ (1 : WindowOperator)) * X =
    Yᴴ * (A ⊗ₖ (1 : WindowOperator)) * Y

/-- Equality of the full answer matrices for the |D| diagonal questions
and one coherent question suffices in place of all matrix units. -/
theorem tensor_response_questions (d : D) (X Y : Matrix (D × WindowIndex) R ℂ)
    (hx : CompleteData X) :
    (Xᴴ * X = Yᴴ * Y ∧ (∀ i : D, AgreesOn X Y (E i i)) ∧
      AgreesOn X Y (coherentQuestion D)) ↔
    ∃! W : WindowOperator, IsMatrixUnitary W ∧ ((1 : Operator D) ⊗ₖ W) * X = Y := by
  constructor
  · rintro ⟨h0,hdiag,hcoh⟩
    obtain ⟨U,⟨hu,he⟩,_⟩ := (unitary_response X Y hx).mp h0
    have hd (i : D) : Commute U (E i i ⊗ₖ (1 : WindowOperator)) :=
      (insertion_iff hx hu he _).mp (hdiag i)
    have hc : Commute U (coherentQuestion D ⊗ₖ (1 : WindowOperator)) :=
      (insertion_iff hx hu he _).mp hcoh
    apply (tensor_response d X Y hx).mp
    refine ⟨h0,?_⟩
    intro i j
    apply (insertion_iff hx hu he _).mpr
    have h := ((hd i).mul_right hc).mul_right (hd j)
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, question_product,
      Matrix.one_mul, Matrix.one_mul] at h
    exact h
  · rintro ⟨W,⟨hw,he⟩,_⟩
    let U := (1 : Operator D) ⊗ₖ W
    obtain ⟨hp,hu⟩ := (BoundaryV2.tensor_factor_unitary_commutant d U).mpr ⟨W,hw,rfl⟩
    refine ⟨(unitary_response X Y hx).mpr ⟨U,⟨hu,he⟩,
      fun _ h => response_unique hx (h.2.trans he.symm)⟩,?_,?_⟩
    · exact fun i => (insertion_iff hx hu he _).mpr (hp (E i i))
    · exact (insertion_iff hx hu he _).mpr (hp (coherentQuestion D))

omit [Fintype R] in
/-- Even the overlap test is redundant since the diagonal projectors
sum to the identity. -/
theorem overlap_of_diagonal (X Y : Matrix (D × WindowIndex) R ℂ)
    (hdiag : ∀ i : D, AgreesOn X Y (E i i)) : Xᴴ * X = Yᴴ * Y := by
  have hsum : (∑ i : D, E i i ⊗ₖ (1 : WindowOperator)) = 1 := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, E, Matrix.single_apply,
      Matrix.one_apply, ite_and, Prod.mk.injEq]
    by_cases hi : i = j <;> simp [hi]
  have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => (hdiag i :
    Xᴴ * (E i i ⊗ₖ (1 : WindowOperator)) * X =
      Yᴴ * (E i i ⊗ₖ (1 : WindowOperator)) * Y))
  simpa only [← Matrix.sum_mul, ← Matrix.mul_sum, hsum, Matrix.mul_one] using h

theorem tensor_response_questions_only (d : D) (X Y : Matrix (D × WindowIndex) R ℂ)
    (hx : CompleteData X) :
    ((∀ i : D, AgreesOn X Y (E i i)) ∧ AgreesOn X Y (coherentQuestion D)) ↔
    ∃! W : WindowOperator, IsMatrixUnitary W ∧ ((1 : Operator D) ⊗ₖ W) * X = Y := by
  rw [← tensor_response_questions d X Y hx]
  exact ⟨fun h => ⟨overlap_of_diagonal X Y h.1, h⟩, And.right⟩

end
end PalomarChallenge.WindowExhaustion
