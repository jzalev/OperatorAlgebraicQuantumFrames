module
public import ChallengeIV.IV0
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open BoundaryV2
open scoped Matrix BigOperators

def difference (U : U4) (Pminus Pplus : M) : M := (U : M)ᴴ*Pplus*(U : M)-Pminus

theorem comparison_trace (U : U4) (rho Pminus Pplus : M) :
    Matrix.trace (adjointAction (U : M) rho * Pplus) - Matrix.trace (rho*Pminus) =
      Matrix.trace (rho * difference U Pminus Pplus) := by
  have ht : Matrix.trace ((U : M)*rho*(U : M)ᴴ*Pplus) =
      Matrix.trace (rho*((U : M)ᴴ*Pplus*(U : M))) := by
    calc
      _ = Matrix.trace ((U : M)*(rho*((U : M)ᴴ*Pplus))) := by
        simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((rho*((U : M)ᴴ*Pplus))*(U : M)) := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  simpa only [adjointAction,difference,Matrix.mul_sub,Matrix.trace_sub] using
    congrArg (fun z : ℂ => z - Matrix.trace (rho*Pminus)) ht

theorem zero_difference_iff (U : U4) (Pminus Pplus : M) :
    difference U Pminus Pplus = 0 ↔ Pplus*(U : M)=(U : M)*Pminus := by
  rw [difference,sub_eq_zero]
  constructor
  · intro h
    have he := congrArg (fun A : M => (U : M)*A) h
    simpa only [← Matrix.mul_assoc,(unitary_eqs U).2,Matrix.one_mul] using he
  · intro h
    have he := congrArg (fun A : M => (U : M)ᴴ*A) h
    simpa only [← Matrix.mul_assoc,(unitary_eqs U).1,Matrix.one_mul] using he

/-- Exact condition that still has to be verified for the momentum operators
derived in the challenge; unitarity is not substituted for this condition. -/
theorem balance_iff_total_intertwining (U : U4) (Lminus Lplus Iminus Iplus : M) :
    difference U Lminus Lplus + difference U Iminus Iplus = 0 ↔
      (Lplus+Iplus)*(U : M)=(U : M)*(Lminus+Iminus) := by
  have h : difference U Lminus Lplus + difference U Iminus Iplus =
      difference U (Lminus+Iminus) (Lplus+Iplus) := by
    unfold difference
    noncomm_ring
  rw [h,zero_difference_iff]

theorem difference_telescopes (U V : U4) (P0 P1 P2 : M) :
    difference (V*U) P0 P2 = difference U P0 P1 +
      adjointAction (U : M)ᴴ (difference V P1 P2) := by
  simp only [difference,Submonoid.coe_mul,Matrix.conjTranspose_mul,
    adjointAction,Matrix.conjTranspose_conjTranspose,Matrix.mul_sub,Matrix.sub_mul]
  noncomm_ring

theorem linked_finite_change (Gleft Gright X : M) :
    Gleft*X*Grightᴴ-X = (Gleft-1)*X+X*(Grightᴴ-1)+(Gleft-1)*X*(Grightᴴ-1) := by noncomm_ring

theorem linked_upper_action (Gleft Gright X : M) :
    Matrix.fromBlocks Gleft 0 0 Gright * Matrix.fromBlocks 0 X 0 0 *
      (Matrix.fromBlocks Gleft 0 0 Gright)ᴴ =
      Matrix.fromBlocks (0 : M) (Gleft*X*Grightᴴ) 0 (0 : M) := by
  simp [Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply]

end
end ChallengeIV
