module
public import ChildLevels
public import NeutralResponse
public import PartV6LocalInertiaBranches
public import ChallengeIV.FaceGrams
@[expose] public section

namespace ChildSupport
open ChallengeIV BoundaryV2 MarkedSignatures PartV6LocalInertiaBranches
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

def child (V : U4) (a : Fin 4) : Matrix Index (Fin 3) ℂ :=
  pauliLine a * (V : M) * spatialPauliEmbedding

theorem full_block (V : U4) (a b : Fin 4) :
    child V a * (child V b)ᴴ =
      (if a = b then pauliLine a else 0) -
        pauliLine a * adjointAction (V : M) (pauliLine 0) * pauliLine b := by
  simp only [child,Matrix.conjTranspose_mul,pauliLine_selfadjoint]
  rw [Matrix.mul_assoc (pauliLine a * (V:M)),← Matrix.mul_assoc spatialPauliEmbedding,
    spatialPauliEmbedding_range]
  simp only [Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,adjointAction]
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (V:M) (V:M)ᴴ,(unitary_eqs V).2,
    Matrix.one_mul,pauliLine_product]
  simp only [Matrix.mul_assoc]

theorem diagonal_trace (V : U4) (a : Fin 4) :
    (child V a * (child V a)ᴴ).trace = 1 - lineWeight (V : M) a := by
  rw [full_block,ite_eq_left rfl,Matrix.trace_sub,trace_line,line_compression,
    Matrix.trace_smul,trace_line,smul_eq_mul,mul_one]
  rfl

theorem same_blocks (V W : U4)
    (h : adjointAction (V:M) (pauliLine 0) = adjointAction (W:M) (pauliLine 0))
    (a b : Fin 4) :
    child V a * (child V b)ᴴ = child W a * (child W b)ᴴ := by
  rw [full_block,full_block,h]

end
end ChildSupport
