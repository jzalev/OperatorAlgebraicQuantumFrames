module
public import BoundaryV2.Refinement
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.MatrixAlgebra
@[expose] public section

/-!
# §1(iii) · Two copies and the inherited matrix algebra

A rectangular isometry J identifies the old coordinates inside the full space.
The second column embedding is the restricted displacement divided by √λ.
These two embeddings supply the four matrix blocks. The commutant calculation
uses matrix multiplication on the whole doubled space.
-/
namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker TensorProduct

section Copies
variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

omit [Fintype ι] in
theorem copy_gram (J D : Matrix κ ι ℂ) (s : ℂ) (hs : s ≠ 0) (hreal : star s = s)
    (old : Jᴴ * J = 1) (orthogonal : Jᴴ * D = 0) (uniform : Dᴴ * D = (s*s) • (1 : Operator ι)) :
    let L : Fin 2 → Matrix κ ι ℂ := ![J, s⁻¹ • D]
    ∀ r t, (L r)ᴴ * L t = if r = t then 1 else 0 := by
  intro L r t
  have opposite := congrArg Matrix.conjTranspose orthogonal
  have hleft : Dᴴ * J = 0 := by simpa using opposite
  fin_cases r <;> fin_cases t <;> simp [L,Matrix.conjTranspose_smul,Matrix.smul_mul,
    Matrix.mul_smul,old,orthogonal,hleft,uniform,hreal,smul_smul,hs]

/-- The attached old matrix unit in block r,t, including both off-diagonal blocks. -/
def copyUnit (L : Fin 2 → Matrix κ ι ℂ) (r t : Fin 2) (a b : ι) : Operator κ :=
  L r * E a b * (L t)ᴴ

theorem copy_units_multiply (L : Fin 2 → Matrix κ ι ℂ)
    (gram : ∀ t u, (L t)ᴴ * L u = if t = u then 1 else 0)
    (r t u v : Fin 2) (a b c d : ι) :
    copyUnit L r t a b * copyUnit L u v c d =
      if t = u ∧ b = c then copyUnit L r v a d else 0 := by
  have group : copyUnit L r t a b * copyUnit L u v c d =
      L r * (E a b * ((L t)ᴴ * L u) * E c d) * (L v)ᴴ := by
    simp only [copyUnit, Matrix.mul_assoc]
  rw [group, gram]
  by_cases h : t = u <;> by_cases g : b = c <;>
    simp [h,g,copyUnit,E,Matrix.single_mul_single_of_ne]

omit [DecidableEq ι] in
theorem four_blocks_exhaust (L : Fin 2 → Matrix κ ι ℂ) (X : Operator κ)
    (hp : (∑ r, L r * (L r)ᴴ) * X = X)
    (hq : X * (∑ t, L t * (L t)ᴴ) = X) :
    X = ∑ r, ∑ t, L r * ((L r)ᴴ * X * L t) * (L t)ᴴ := by
  calc
    X = ((∑ r, L r * (L r)ᴴ) * X) * (∑ t, L t * (L t)ᴴ) := by rw [hp,hq]
    _ = _ := by simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.mul_assoc]; rw [Finset.sum_comm]

omit [Fintype κ] in
theorem block_units_span (L : Fin 2 → Matrix κ ι ℂ) (r t : Fin 2) (A : Operator ι) :
    L r * A * (L t)ᴴ = ∑ a, ∑ b, A a b • copyUnit L r t a b := by
  have expansion : A = ∑ a, ∑ b, A a b • E a b := by
    simpa [E] using Matrix.matrix_eq_sum_single A
  conv_lhs => arg 1; arg 2; rw [expansion]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, copyUnit]
end Copies

section Commutant
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def copyBlock (M : Operator (ι × Fin 2)) (r s : Fin 2) : Operator ι :=
  Matrix.of fun i j => M (i,r) (j,s)

omit [DecidableEq ι] in
private theorem inherited_left (A : Operator ι) (M : Operator (ι × Fin 2)) (r s : Fin 2)
    (i j : ι) : ((A ⊗ₖ (1 : Operator (Fin 2))) * M) (i,r) (j,s) =
      (A * copyBlock M r s) i j := by
  simp [copyBlock,Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite, ite_mul]

omit [DecidableEq ι] in
private theorem inherited_right (A : Operator ι) (M : Operator (ι × Fin 2)) (r s : Fin 2)
    (i j : ι) : (M * (A ⊗ₖ (1 : Operator (Fin 2)))) (i,r) (j,s) =
      (copyBlock M r s * A) i j := by
  simp [copyBlock,Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

theorem two_copy_commutant (base : ι) (M : Operator (ι × Fin 2)) :
    (∀ A : Operator ι, M * (A ⊗ₖ 1) = (A ⊗ₖ 1) * M) ↔
      ∃ W : Operator (Fin 2), M = (1 : Operator ι) ⊗ₖ W := by
  constructor
  · intro h
    refine ⟨fun r s => M (base,r) (base,s), ?_⟩
    apply Matrix.ext
    intro ⟨i,r⟩ ⟨j,s⟩
    have block := central_on_old_frame base (copyBlock M r s) (by
      intro a b
      apply Matrix.ext
      intro u v
      rw [← inherited_right, ← inherited_left,h])
    have e := congrArg (fun B : Operator ι => B i j) block
    change M (i,r) (j,s) = (1 : Operator ι) i j * M (base,r) (base,s)
    simpa only [copyBlock,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,mul_comm] using e
  · rintro ⟨W,rfl⟩ A
    simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one]

theorem inherited_unitary_iff (base : ι) (W : Operator (Fin 2)) :
    let M := (1 : Operator ι) ⊗ₖ W
    (Mᴴ * M = 1 ∧ M * Mᴴ = 1) ↔ (Wᴴ * W = 1 ∧ W * Wᴴ = 1) := by
  intro M
  have faithful (A : Operator (Fin 2)) :
      (1 : Operator ι) ⊗ₖ A = 1 ↔ A = 1 := by
    constructor
    · intro h
      apply Matrix.ext
      intro r s
      have h' := congrArg (fun B : Operator (ι × Fin 2) => B (base,r) (base,s)) h
      simpa [Matrix.one_apply] using h'
    · intro h; rw [h, Matrix.one_kronecker_one]
  simp only [M, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, faithful]

theorem two_copy_unitary_commutant (base : ι) (M : Operator (ι × Fin 2)) :
    ((∀ A : Operator ι, M * (A ⊗ₖ 1) = (A ⊗ₖ 1) * M) ∧ Mᴴ * M = 1 ∧ M * Mᴴ = 1) ↔
      ∃ W : Operator (Fin 2), (Wᴴ * W = 1 ∧ W * Wᴴ = 1) ∧ M = (1 : Operator ι) ⊗ₖ W := by
  rw [two_copy_commutant base]
  constructor
  · rintro ⟨⟨W,rfl⟩,hu⟩
    exact ⟨W,(inherited_unitary_iff base W).mp hu,rfl⟩
  · rintro ⟨W,hu,rfl⟩
    exact ⟨⟨W,rfl⟩,(inherited_unitary_iff base W).mpr hu⟩
end Commutant

/-! ### An arbitrary boundary factor

The preceding result was first written for the two-dimensional physical copy
factor.  Part II uses the same commutant calculation one operator level higher:
the inherited index is the old operator coordinate and the new factor is
`B(C²)`, whose coordinate type has four members.  The proof does not depend on
the cardinality of the new factor, so we record that general form here.
-/

section TensorFactorCommutant

variable {ι ω : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]

private def tensorFactorBlock (M : Operator (ι × ω)) (r s : ω) : Operator ι :=
  Matrix.of fun i j => M (i,r) (j,s)

/-- The boundary matrix read from one inherited diagonal block.  Commutation
with the full inherited matrix algebra will show that every inherited diagonal
block is this matrix and that every inherited off-diagonal entry vanishes. -/
def tensorFactor (base : ι) (M : Operator (ι × ω)) : Operator ω :=
  fun r s => M (base,r) (base,s)

omit [DecidableEq ι] in
private theorem tensorFactor_inherited_left
    (A : Operator ι) (M : Operator (ι × ω)) (r s : ω) (i j : ι) :
    ((A ⊗ₖ (1 : Operator ω)) * M) (i,r) (j,s) =
      (A * tensorFactorBlock M r s) i j := by
  simp [tensorFactorBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite, ite_mul]

omit [DecidableEq ι] in
private theorem tensorFactor_inherited_right
    (A : Operator ι) (M : Operator (ι × ω)) (r s : ω) (i j : ι) :
    (M * (A ⊗ₖ (1 : Operator ω))) (i,r) (j,s) =
      (tensorFactorBlock M r s * A) i j := by
  simp [tensorFactorBlock, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.one_apply, mul_ite]

/-- Acting identically on every copy means commuting with the complete
inherited matrix algebra.  Such an operator is identity on the inherited
factor and has one, uniquely readable, matrix on the new factor. -/
theorem tensorFactor_eq_of_commutes (base : ι) (M : Operator (ι × ω))
    (h : ∀ A : Operator ι,
      M * (A ⊗ₖ (1 : Operator ω)) = (A ⊗ₖ 1) * M) :
    M = (1 : Operator ι) ⊗ₖ tensorFactor base M := by
  apply Matrix.ext
  intro ⟨i,r⟩ ⟨j,s⟩
  have block := central_on_old_frame base (tensorFactorBlock M r s) (by
    intro a b
    apply Matrix.ext
    intro u v
    rw [← tensorFactor_inherited_right, ← tensorFactor_inherited_left, h])
  have entry := congrArg (fun B : Operator ι => B i j) block
  change M (i,r) (j,s) =
    (1 : Operator ι) i j * M (base,r) (base,s)
  simpa only [tensorFactorBlock, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul, mul_comm, tensorFactor] using entry

theorem tensor_factor_commutant (base : ι) (M : Operator (ι × ω)) :
    (∀ A : Operator ι,
      M * (A ⊗ₖ (1 : Operator ω)) = (A ⊗ₖ 1) * M) ↔
      ∃ V : Operator ω, M = (1 : Operator ι) ⊗ₖ V := by
  constructor
  · intro h
    exact ⟨tensorFactor base M, tensorFactor_eq_of_commutes base M h⟩
  · rintro ⟨V,rfl⟩ A
    simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one]

theorem tensor_factor_unitary_iff (base : ι) (V : Operator ω) :
    let M := (1 : Operator ι) ⊗ₖ V
    (Mᴴ * M = 1 ∧ M * Mᴴ = 1) ↔
      (Vᴴ * V = 1 ∧ V * Vᴴ = 1) := by
  intro M
  have faithful (A : Operator ω) :
      (1 : Operator ι) ⊗ₖ A = 1 ↔ A = 1 := by
    constructor
    · intro h
      apply Matrix.ext
      intro r s
      have h' := congrArg (fun B : Operator (ι × ω) => B (base,r) (base,s)) h
      simpa [Matrix.one_apply] using h'
    · intro h
      rw [h, Matrix.one_kronecker_one]
  simp only [M, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, one_mul, faithful]

/-- A unitary ensemble-wide refinement is therefore `I ⊗ V`, where `V` is a
unitary on the new factor.  This is the theorem used with a four-coordinate
operator window in Part II. -/
theorem tensor_factor_unitary_commutant (base : ι) (M : Operator (ι × ω)) :
    ((∀ A : Operator ι,
        M * (A ⊗ₖ (1 : Operator ω)) = (A ⊗ₖ 1) * M) ∧
      Mᴴ * M = 1 ∧ M * Mᴴ = 1) ↔
      ∃ V : Operator ω, (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
        M = (1 : Operator ι) ⊗ₖ V := by
  constructor
  · rintro ⟨hcommutes,hunitary⟩
    refine ⟨tensorFactor base M, ?_, tensorFactor_eq_of_commutes base M hcommutes⟩
    apply (tensor_factor_unitary_iff base (tensorFactor base M)).mp
    rw [← tensorFactor_eq_of_commutes base M hcommutes]
    exact hunitary
  · rintro ⟨V,hunitary,rfl⟩
    constructor
    · intro A
      simp only [← Matrix.mul_kronecker_mul, one_mul, mul_one]
    · exact (tensor_factor_unitary_iff base V).mpr hunitary

end TensorFactorCommutant

/-- The physical and operator tensor bases have products of indices, giving
the two and four independent coordinate positions at each step. -/
theorem two_copy_tensor_dimension (d : ℕ) :
    Module.finrank ℂ ((Fin d → ℂ) ⊗[ℂ] (Fin 2 → ℂ)) = 2*d ∧
    Module.finrank ℂ ((Operator (Fin d)) ⊗[ℂ] (Operator (Fin 2))) = 4*(d*d) := by
  simp [Module.finrank_tensorProduct,Module.finrank_matrix,Nat.mul_comm]

/-- The actual algebra isomorphism sends a pure tensor to its Kronecker matrix
and includes all linear combinations of the four blocks. -/
def two_copy_algebra (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Operator ι ⊗[ℂ] Operator (Fin 2)) ≃⋆ₐ[ℂ] Operator (ι × Fin 2) :=
  Matrix.kroneckerStarAlgEquiv ι (Fin 2) ℂ

theorem two_copy_algebra_on_tensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Operator ι) (B : Operator (Fin 2)) :
    two_copy_algebra ι (A ⊗ₜ[ℂ] B) = A ⊗ₖ B := by simp [two_copy_algebra]

theorem tensor_of_uniform_support {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H)
    (inj : Function.Injective (innovationMap S V)) :
    Nonempty ((forwardSupport S V) ≃ₗ[ℂ] (S ⊗[ℂ] (Fin 2 → ℂ))) := by
  apply FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
  rw [(forwardSupport_doubles_iff S V).mpr inj]
  simp [Module.finrank_tensorProduct,Nat.mul_comm]

/-- In regrouped operator coordinates the grade embedding is X ↦ X ⊗ I₄. -/
theorem embed_superalgebra {ι : Type*} [Fintype ι] (A B : Superoperator ι) :
    ((A * B) ⊗ₖ (1 : Superoperator (Fin 2))) = (A ⊗ₖ 1) * (B ⊗ₖ 1) ∧
    (Aᴴ ⊗ₖ (1 : Superoperator (Fin 2))) = (A ⊗ₖ 1)ᴴ := by
  constructor
  · rw [← Matrix.mul_kronecker_mul,one_mul]
  · rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one]
end
end BoundaryV2
