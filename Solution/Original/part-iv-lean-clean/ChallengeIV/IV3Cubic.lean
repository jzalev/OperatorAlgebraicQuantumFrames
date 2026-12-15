module
public import ChallengeIV.Spectral
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open BoundaryV2 Polynomial
open scoped Matrix BigOperators

theorem three_by_three_characteristic_formula (A : Operator (Fin 3)) :
    A.charpoly = X^3 - C (Matrix.trace A)*X^2 +
      C (((Matrix.trace A)^2-Matrix.trace (A*A))/2)*X - C (A.det) := by
  have hc : ((Matrix.trace A)^2-Matrix.trace (A*A))/2 =
      A 0 0*A 1 1+A 0 0*A 2 2+A 1 1*A 2 2 -
        A 0 1*A 1 0-A 0 2*A 2 0-A 1 2*A 2 1 := by
    simp [Matrix.trace,Matrix.mul_apply,Fin.sum_univ_three]
    ring
  rw [hc]
  simp [Matrix.charpoly,Matrix.det_fin_three,Matrix.trace,
    Fin.sum_univ_three,map_add,map_sub,map_mul]
  ring

end
end ChallengeIV
