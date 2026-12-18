module
public import Solution.JointBase
public import BoundaryV2.Sectors
@[expose] public section

/-!
# Self-location and reversal in the submitted word algebra

The observable test for a history prefix is available at a single common
grade. A reading of a definite leaf fixes every prefix, including the full
address. No interpretation of that reading as consciousness is assumed.
-/
namespace PalomarChallenge.ObserverInduction
open scoped BigOperators Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem addresses (k : ℕ) : Fintype.card (Word k) = 4^k := by
  induction k with
  | zero => change Fintype.card Unit = _; simp
  | succ k ih =>
    change Fintype.card (Word k × Fin 4) = _
    rw [Fintype.card_prod, ih, Fintype.card_fin, pow_succ]

theorem word_inner (k : ℕ) (j i : Word k) :
    Matrix.trace ((Q k j)ᴴ * Q k i) = if j = i then (2 : ℂ)^k else 0 := by
  induction k with
  | zero =>
    have h : j = i := Subsingleton.elim (α := Unit) j i
    rw [ite_eq_left h]
    change Matrix.trace ((1 : Operator Unit)ᴴ * (1 : Operator Unit)) = _
    simp
  | succ k ih =>
    obtain ⟨j,μ⟩ := j
    obtain ⟨i,ν⟩ := i
    change Matrix.trace ((Q k j ⊗ₖ pauli μ)ᴴ * (Q k i ⊗ₖ pauli ν)) =
      if (j,μ) = (i,ν) then _ else _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.trace_kronecker, ih]
    have h : Matrix.trace ((pauli μ)ᴴ * pauli ν) = if μ=ν then 2 else 0 :=
      BoundaryV2.pauli_trace_inner μ ν
    rw [h]
    by_cases e : j = i <;> by_cases f : μ = ν <;> simp [e,f,pow_succ]

private theorem hs_vec {ι : Type} [Fintype ι] (X Y : Operator ι) :
    (star (vec X)) ⬝ᵥ vec Y = Matrix.trace (Xᴴ * Y) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, vec, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [Finset.sum_comm]

theorem leaf_trace (k : ℕ) (j : Word k) : Matrix.trace (frameCorner k j) = 1 := by
  rw [frameCorner, frameElement, rawOuter, Matrix.trace_smul, Matrix.trace_vecMulVec,
    dotProduct_comm, hs_vec, word_inner, ite_eq_left rfl, smul_eq_mul, inv_mul_cancel₀]
  exact pow_ne_zero _ (by norm_num)

theorem leaf_product (k : ℕ) (j i : Word k) :
    frameCorner k j * frameCorner k i = if j = i then frameCorner k i else 0 := by
  unfold frameCorner frameElement rawOuter
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.vecMulVec_mul_vecMulVec, hs_vec, word_inner]
  by_cases e : j = i
  · subst i
    rw [ite_eq_left rfl, ite_eq_left rfl]
    congr 1
    ext a b
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  · rw [ite_eq_right e, ite_eq_right e]
    simp

theorem append_injective (k n : ℕ) (j i : Word k) (η ξ : Word n) :
    appendWord j n η = appendWord i n ξ ↔ j = i ∧ η = ξ := by
  induction n with
  | zero =>
    have e : η = ξ := Subsingleton.elim (α := Unit) η ξ
    simp [appendWord, e]
  | succ n ih =>
    obtain ⟨η,μ⟩ := η
    obtain ⟨ξ,ν⟩ := ξ
    change (appendWord j n η,μ) = (appendWord i n ξ,ν) ↔
      j = i ∧ (η,μ) = (ξ,ν)
    rw [Prod.mk.injEq, ih, Prod.mk.injEq, and_assoc]

def prefixTest (k n : ℕ) (j : Word k) : Superoperator (FrameIndex (k+n)) :=
  ∑ η : Word n, frameCorner (k+n) (appendWord j n η)

/-- The complete prefix response of every leaf is fixed at every finite horizon. -/
theorem read_prefix (k n : ℕ) (j i : Word k) (ξ : Word n) :
    prefixTest k n j * frameCorner (k+n) (appendWord i n ξ) =
      if j = i then frameCorner (k+n) (appendWord i n ξ) else 0 := by
  rw [prefixTest, Finset.sum_mul]
  simp_rw [leaf_product, append_injective]
  by_cases e : j = i <;> simp [e]

theorem prefix_certainty (k n : ℕ) (j i : Word k) (ξ : Word n) :
    Matrix.trace (prefixTest k n j * frameCorner (k+n) (appendWord i n ξ)) =
      if j = i then 1 else 0 := by
  rw [read_prefix]
  split <;> simp [leaf_trace]

theorem prefix_projection (k n : ℕ) (j : Word k) :
    IsProjection (prefixTest k n j) := by
  constructor
  · unfold prefixTest
    rw [Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro η _
    ext a b
    simp [frameCorner, frameElement, rawOuter, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · conv => lhs; rhs; unfold prefixTest
    rw [Finset.mul_sum]
    simp only [read_prefix, ite_true]
    rfl

theorem prefix_size (k n : ℕ) (j : Word k) :
    Matrix.trace (prefixTest k n j) = (4:ℂ)^n := by
  rw [prefixTest, Matrix.trace_sum]
  simp [leaf_trace, addresses]

def fourMixture (k : ℕ) (j : Word k) := (4:ℂ)⁻¹ • prefixTest k 1 j

theorem fourMixture_sq (k : ℕ) (j : Word k) :
    fourMixture k j * fourMixture k j = (4:ℂ)⁻¹ • fourMixture k j := by
  unfold fourMixture
  rw [Matrix.smul_mul, Matrix.mul_smul, (prefix_projection k 1 j).2]

theorem fourMixture_purity (k : ℕ) (j : Word k) :
    Matrix.trace (fourMixture k j) = 1 ∧
    Matrix.trace (fourMixture k j * fourMixture k j) = (4:ℂ)⁻¹ := by
  have tr : Matrix.trace (fourMixture k j) = 1 := by
    rw [fourMixture, Matrix.trace_smul, prefix_size]
    norm_num
  rw [fourMixture_sq, Matrix.trace_smul, tr]
  simp

/-- Even after placing the proposed target in the same grade, no unitary
turns this incoherent mixture into *any* trace-one projection. -/
theorem no_unitary_reset (k : ℕ) (j : Word k)
    (U P : Superoperator (FrameIndex (k+1))) (hu : IsMatrixUnitary U)
    (hp : IsProjection P) (ht : Matrix.trace P = 1) :
    adjointAction U (fourMixture k j) ≠ P := by
  intro e
  have h : P * P = (4:ℂ)⁻¹ • P := by
    rw [← e]
    unfold adjointAction
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc Uᴴ, hu.1,
      Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U, fourMixture_sq,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [hp.2] at h
  have t := congrArg Matrix.trace h
  rw [Matrix.trace_smul, ht] at t
  norm_num at t

/-- Full coherent reversal preserves all degrees of freedom. -/
theorem coherent_return {ι : Type} [Fintype ι] [DecidableEq ι]
    (U R : Operator ι) (hu : IsMatrixUnitary U) :
    adjointAction Uᴴ (adjointAction U R) = R := by
  unfold adjointAction
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc Uᴴ,
    ← Matrix.mul_assoc Uᴴ, hu.1, Matrix.one_mul, Matrix.mul_assoc, hu.1, Matrix.mul_one]

/-- Forget just the last Pauli factor. The pairs below implement the
permutation between interleaved physical indices and operator indices. -/
def forgetLast (k : ℕ) (R : Superoperator (FrameIndex (k+1))) :
    Superoperator (FrameIndex k) :=
  fun a b => ∑ i : Fin 2, ∑ h : Fin 2,
    R ((a.1,i),(a.2,h)) ((b.1,i),(b.2,h))

theorem forget_child (k : ℕ) (j : Word k) (μ : Fin 4) :
    forgetLast k (frameCorner (k+1) (j,μ)) = frameCorner k j := by
  ext a b
  have hμ : ∑ i : Fin 2, ∑ h : Fin 2, pauli μ i h * star (pauli μ i h) = 2 := by
    fin_cases μ <;>
      norm_num [Fin.sum_univ_two, pauli, Matrix.one_apply, Complex.star_def]
  have hs : (2:ℂ)^k ≠ 0 := pow_ne_zero _ (by norm_num)
  unfold forgetLast
  simp only [frameCorner, frameElement, rawOuter, Matrix.smul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, vec, Q, Matrix.kroneckerMap_apply, smul_eq_mul]
  calc
    _ = frameCorner k j a b * (2:ℂ)⁻¹ *
        (∑ i : Fin 2, ∑ h : Fin 2, pauli μ i h * star (pauli μ i h)) := by
      simp only [frameCorner, frameElement, rawOuter, Matrix.smul_apply,
        Matrix.vecMulVec_apply, Pi.star_apply, vec, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro h _
      rw [star_mul, pow_succ]
      field_simp
    _ = frameCorner k j a b := by rw [hμ]; ring

theorem forget_weighted_children (k : ℕ) (j : Word k) (w : Fin 4 → ℂ)
    (h : ∑ μ, w μ = 1) :
    forgetLast k (∑ μ : Fin 4, w μ • frameCorner (k+1) (j,μ)) = frameCorner k j := by
  calc
    _ = ∑ μ : Fin 4, w μ • forgetLast k (frameCorner (k+1) (j,μ)) := by
      ext a b
      simp only [forgetLast, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro μ _
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [forget_child]; rw [← Finset.sum_smul, h, one_smul]

theorem forget_uniform (k : ℕ) (j : Word k) :
    forgetLast k (fourMixture k j) = frameCorner k j := by
  have h : fourMixture k j = ∑ μ : Fin 4, (4:ℂ)⁻¹ • frameCorner (k+1) (j,μ) := by
    unfold fourMixture prefixTest
    rw [Finset.smul_sum]
    change (∑ i : Unit × Fin 4, (4:ℂ)⁻¹ • frameCorner (k+1) (j,i.2)) = _
    rw [Fintype.sum_prod_type]
    simp
  rw [h]
  exact forget_weighted_children k j (fun _ => (4:ℂ)⁻¹) (by norm_num)

/-- The mixture preserves the old record and cannot be returned to a
trace-one projection by conjugating the whole mixture on this grade. -/
theorem reversal_distinction (k : ℕ) (j : Word k) :
    forgetLast k (fourMixture k j) = frameCorner k j ∧
    ∀ U P : Superoperator (FrameIndex (k+1)), IsMatrixUnitary U →
      IsProjection P → Matrix.trace P = 1 → adjointAction U (fourMixture k j) ≠ P :=
  ⟨forget_uniform k j, no_unitary_reset k j⟩

end
end PalomarChallenge.ObserverInduction
