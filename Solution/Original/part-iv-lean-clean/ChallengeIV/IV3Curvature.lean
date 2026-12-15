module
public import ChallengeIV.IV1Fixed
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped Matrix

theorem act_composition (S T : EndM) (X : M) : act (S*T) X = act S (act T X) := by
  ext i j
  change ((S*T) *ᵥ vec X) (i,j) = (S *ᵥ vec (act T X)) (i,j)
  rw [vec_act, Matrix.mulVec_mulVec]

theorem nonclosure_factor (A B : EndM) (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    A*B*Aᴴ*Bᴴ-1 = (A*B-B*A)*Aᴴ*Bᴴ := by
  rw [Matrix.sub_mul, Matrix.sub_mul]
  have h : B*A*Aᴴ*Bᴴ=1 := by
    rw [Matrix.mul_assoc B A Aᴴ, hA.2, Matrix.mul_one, hB.2]
  rw [h]

theorem actual_defect_factor (V : U4) (μ ν : Fin 4) :
    defect V μ ν =
      (barredUnitary (child V μ)*barredUnitary (child V ν) -
       barredUnitary (child V ν)*barredUnitary (child V μ)) *
       (barredUnitary (child V μ))ᴴ * (barredUnitary (child V ν))ᴴ := by
  rw [← nonclosure_factor _ _ (barredUnitary_unitary (child_unitary V μ))
    (barredUnitary_unitary (child_unitary V ν))]
  simp only [defect,plaquette,matrixPlaquette,barredUnitary_adjoint,barredUnitary_mul]

end
end ChallengeIV
