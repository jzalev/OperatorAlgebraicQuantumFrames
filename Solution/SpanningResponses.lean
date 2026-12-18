module
public import Solution.ResponseWindow
@[expose] public section

/-! A version independent of the choice of old grade. D can be any
nonempty finite index. Only the new operator factor is specified here.
The remaining parts of the construction specialize this to Address k. -/
namespace PalomarChallenge.WindowExhaustion
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {R D : Type} [Fintype R] [Fintype D] [DecidableEq D]

private theorem sum_units (A : Operator D) :
    A ⊗ₖ (1 : WindowOperator) = ∑ i, ∑ j, A i j • (E i j ⊗ₖ (1 : WindowOperator)) := by
  ext a b
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply,
    E, Matrix.single_apply, ite_mul, mul_ite, ite_and]

theorem tensor_response (d : D) (X Y : Matrix (D × WindowIndex) R ℂ) (hx : CompleteData X) :
    (Xᴴ * X = Yᴴ * Y ∧ ∀ i j : D, Xᴴ * (E i j ⊗ₖ (1 : WindowOperator)) * X =
      Yᴴ * (E i j ⊗ₖ (1 : WindowOperator)) * Y) ↔
      ∃! W : WindowOperator, IsMatrixUnitary W ∧ ((1 : Operator D) ⊗ₖ W) * X = Y := by
  constructor
  · rintro ⟨h0,h⟩
    obtain ⟨U,⟨hu,he⟩,_⟩ := (unitary_response X Y hx).mp h0
    have hp (i j : D) := (insertion_iff hx hu he _).mp (h i j)
    have ht (A : Operator D) : U * (A ⊗ₖ (1 : WindowOperator)) = (A ⊗ₖ 1) * U := by
      rw [sum_units]
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, hp]
    obtain ⟨W,hw,rfl⟩ := (BoundaryV2.tensor_factor_unitary_commutant d U).mp ⟨ht,hu⟩
    refine ⟨W,⟨hw,he⟩,?_⟩
    intro B hb
    have eq := response_unique hx (hb.2.trans he.symm)
    ext a b
    have hh := congrArg (fun M : Operator (D × WindowIndex) => M (d,a) (d,b)) eq
    simpa [Matrix.kroneckerMap_apply] using hh
  · rintro ⟨W,⟨hw,he⟩,_⟩
    let U := (1 : Operator D) ⊗ₖ W
    obtain ⟨hp,hu⟩ := (BoundaryV2.tensor_factor_unitary_commutant d U).mpr ⟨W,hw,rfl⟩
    refine ⟨(unitary_response X Y hx).mpr ⟨U,⟨hu,he⟩,
      fun _ h => response_unique hx (h.2.trans he.symm)⟩,?_⟩
    exact fun i j => (insertion_iff hx hu he _).mpr (hp (E i j))
end
end PalomarChallenge.WindowExhaustion
