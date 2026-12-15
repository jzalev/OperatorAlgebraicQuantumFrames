module
public import ChallengeIV.Spectral
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open BoundaryV2
open scoped Matrix BigOperators Kronecker ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem ring_projection_loss {R : Type*} [Ring R]
    (Z X Y : R) (hZ : Z*Z=Z) :
    Z*Y*X*Z-(Z*Y*Z)*(Z*X*Z)=Z*Y*(1-Z)*X*Z := by
  calc
    _ = Z*Y*X*Z-Z*Y*(Z*Z)*X*Z := by noncomm_ring
    _ = _ := by rw [hZ]; noncomm_ring

private theorem ring_complement {R : Type*} [Ring R] (Z : R) (hZ : Z*Z=Z) :
    (1-Z)*(1-Z)=1-Z := by noncomm_ring [hZ]

theorem projection_loss_right (Z X : Operator ι) (hZ : Z*Z=Z) (hs : Zᴴ=Z) :
    Z*Xᴴ*X*Z - (Z*X*Z)ᴴ*(Z*X*Z) = Z*Xᴴ*(1-Z)*X*Z := by
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hs]
  simpa only [Matrix.mul_assoc] using ring_projection_loss Z X Xᴴ hZ

theorem complement_positive (Z : Operator ι) (hZ : Z*Z=Z) (hs : Zᴴ=Z) :
    (1-Z).PosSemidef := by
  have h : (1-Z)ᴴ*(1-Z) = 1-Z := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hs]
    exact ring_complement Z hZ
  have hp := Matrix.posSemidef_conjTranspose_mul_self (1-Z)
  rw [h] at hp
  exact hp

theorem projection_loss_right_positive (Z X : Operator ι) (hZ : Z*Z=Z) (hs : Zᴴ=Z) :
    (Z*Xᴴ*X*Z - (Z*X*Z)ᴴ*(Z*X*Z)).PosSemidef := by
  rw [projection_loss_right Z X hZ hs]
  have h := (complement_positive Z hZ hs).conjTranspose_mul_mul_same (X*Z)
  simpa only [Matrix.conjTranspose_mul,hs,Matrix.mul_assoc] using h

theorem projection_loss_left (Z X : Operator ι) (hZ : Z*Z=Z) (hs : Zᴴ=Z) :
    Z*X*Xᴴ*Z - (Z*X*Z)*(Z*X*Z)ᴴ = Z*X*(1-Z)*Xᴴ*Z := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hs,Matrix.mul_assoc]
    using projection_loss_right Z Xᴴ hZ hs

theorem projection_loss_left_positive (Z X : Operator ι) (hZ : Z*Z=Z) (hs : Zᴴ=Z) :
    (Z*X*Xᴴ*Z - (Z*X*Z)*(Z*X*Z)ᴴ).PosSemidef := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hs,Matrix.mul_assoc]
    using projection_loss_right_positive Z Xᴴ hZ hs

theorem tensor_pairing (A B X Y : M) :
    Matrix.trace ((A ⊗ₖ B)ᴴ*(X ⊗ₖ Y)) =
      Matrix.trace (Aᴴ*X) * Matrix.trace (Bᴴ*Y) := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,Matrix.trace_kronecker]

theorem tensor_unitary (U V : U4) : IsMatrixUnitary ((U : M) ⊗ₖ (V : M)) := by
  constructor <;> rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  · rw [(unitary_eqs U).1,(unitary_eqs V).1,Matrix.one_kronecker_one]
  · rw [(unitary_eqs U).2,(unitary_eqs V).2,Matrix.one_kronecker_one]

end
end ChallengeIV
