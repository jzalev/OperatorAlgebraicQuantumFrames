module
public import ChallengeIV.IV3MatrixSums
public import ChallengeIV.SpectralResolution
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open BoundaryV2
open scoped Matrix BigOperators

theorem projected_leftGram_rank_formula (P Q W : M)
    (hP : Pᴴ=P) (hQ : Qᴴ=Q) (hPi : P*P=P) (hQi : Q*Q=Q)
    (hW : IsMatrixUnitary W) :
    projectedOnePlaquetteLeftGram P Q W =
      (2*(Q.rank : ℂ)) • P - star (Matrix.trace (Q*W)) • (P*W*P) -
        Matrix.trace (Q*W) • (P*Wᴴ*P) := by
  have ht1 : Matrix.trace (Wᴴ*Q*Q*W)=Matrix.trace Q := by
    rw [Matrix.mul_assoc Wᴴ Q Q,hQi,Matrix.trace_mul_cycle]
    simp only [hW.2,Matrix.one_mul]
  have ht2 : Matrix.trace (Wᴴ*Q*Q)=star (Matrix.trace (Q*W)) := by
    rw [Matrix.mul_assoc Wᴴ Q Q,hQi,← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, hQ]
  have he : P*W*Wᴴ*P=P := by
    rw [Matrix.mul_assoc P W Wᴴ,hW.2,Matrix.mul_one,hPi]
  rw [projectedOnePlaquetteLeftGram_formula P Q W hP hQ,ht1,ht2,he,hQi,hPi,
    idempotent_trace_rank hQi]
  module

theorem projected_rightGram_rank_formula (P Q W : M)
    (hP : Pᴴ=P) (hQ : Qᴴ=Q) (hPi : P*P=P) (hQi : Q*Q=Q)
    (hW : IsMatrixUnitary W) :
    projectedOnePlaquetteRightGram P Q W =
      (2*(P.rank : ℂ)) • Q - star (Matrix.trace (P*W)) • (Q*W*Q) -
        Matrix.trace (P*W) • (Q*Wᴴ*Q) := by
  rw [projectedOnePlaquetteRightGram_eq_leftGram P Q W hP hQ]
  exact projected_leftGram_rank_formula Q P W hQ hP hQi hPi hW

end
end ChallengeIV
