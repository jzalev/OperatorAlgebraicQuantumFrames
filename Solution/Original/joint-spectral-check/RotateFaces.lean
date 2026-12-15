module
public import SmallFaces
public import MultiplicityProfile
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

def rotation := parent cycU cycU
def rotate (V : U4) : U4 :=
  ⟨coordinates rotation (V:M),
    isMatrixUnitary_mul (isMatrixUnitary_mul (unitary_eqs rotation) (unitary_eqs V))
      (isMatrixUnitary_adjoint (unitary_eqs rotation))⟩

theorem rotate_child (V : U4) (d : Fin 4) :
    coordinates rotation (child V d) = child (rotate V) (![0,3,1,2] d) := by
  have hr : coordinates rotation (windowBranch d) = windowBranch (![0,3,1,2] d) := by
    simp only [coordinates,rotation,parent,adjointAction,blocks_branch,blocks_star,blocks_mul,
      cycle_rotates]
  rw [child, coordinate_mul,coordinate_mul,coordinate_star,hr]
  rfl

theorem rotate_gram (V : U4) (d : Fin 4) :
    coordinates rotation (sampleLeftGram (defect V 0 d)) =
      sampleLeftGram (defect (rotate V) 0 (![0,3,1,2] d)) := by
  have hw : plaquette (rotate V) 0 (![0,3,1,2] d) = coordinates rotation (plaquette V 0 d) := by
    have hh := coordinate_plaquette rotation (child V 0) (child V d)
    rw [rotate_child,rotate_child] at hh
    exact hh
  rw [gram_formula,gram_formula,hw,← coordinate_star]
  simp only [coordinates,adjointAction,trace_conj _ (unitary_eqs rotation),Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,(unitary_eqs rotation).2]

theorem rotate_bits (V : U4) :
    bits (rotate V) = ((bits V).2.1,(bits V).2.2,(bits V).1) := by
  have h (d : Fin 4) : splitFace (rotate V) 0 (![0,3,1,2] d) = splitFace V 0 d := by
    have he : Scalar (sampleLeftGram (defect (rotate V) 0 (![0,3,1,2] d))) ↔
        Scalar (sampleLeftGram (defect V 0 d)) := by
      rw [← rotate_gram,scalar_conj_iff]
    apply Bool.eq_iff_iff.mpr
    simp only [splitFace,decide_eq_true_eq]
    exact not_congr he
  exact Prod.ext (h 2) (Prod.ext (h 3) (h 1))

theorem cycle_full : hull (parent cycU cycU) = ⊤ := by
  let V := parent cycU cycU
  have hnc : ¬ Commute (plaquette V 0 1) (plaquette V 0 2) := by
    intro hc
    have h := congrArg (fun X : M => X (0,0) (1,0)) hc.eq
    unfold V at h
    simp only [blocks_face,blocks_mul,cycle_faces] at h
    norm_num [blocks,pauli,Matrix.mul_apply,Fin.sum_univ_two,Complex.I_mul_I] at h
  by_contra hn
  by_cases hz : hull V = ⊥
  · obtain ⟨z,_,he⟩ := (zero_bimodule_iff_scalar_faces V).mp hz ⟨(0,1),by decide⟩
    change plaquette V 0 1 = z • (1:M) at he
    apply hnc
    rw [he]
    show _ * _ = _ * _
    rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one]
  · exact hnc ((proper_summary V hz hn).2.2 0 1 0 2)

end
end ActualJointSpectrum
