module
public import FaceCenter
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

abbrev B := Operator (Fin 2)
def blocks (A D : B) : M := fun i j =>
  if i.2 = j.2 then (if i.2 = 0 then A else D) i.1 j.1 else 0

theorem blocks_mul (A D C F : B) :
    blocks A D * blocks C F = blocks (A*C) (D*F) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [blocks,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]

theorem blocks_star (A D : B) : (blocks A D)ᴴ = blocks Aᴴ Dᴴ := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases i <;> fin_cases j <;> simp [blocks]

theorem blocks_one : blocks 1 1 = 1 := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases i <;> fin_cases j <;> simp [blocks,Matrix.one_apply]

theorem blocks_trace (A D : B) : (blocks A D).trace = A.trace + D.trace := by
  simp [blocks,Matrix.trace,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring

theorem blocks_add (A D C F : B) :
    blocks A D + blocks C F = blocks (A+C) (D+F) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases i <;> fin_cases j <;> simp [blocks]

theorem blocks_smul (z : ℂ) (A D : B) :
    z • blocks A D = blocks (z • A) (z • D) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  fin_cases i <;> fin_cases j <;> simp [blocks]

theorem blocks_branch (a : Fin 4) :
    windowBranch a = blocks (pauli a) (pauli a) := by
  ext ⟨i,j⟩ ⟨u,v⟩
  fin_cases j <;> fin_cases v <;>
    simp [windowBranch,leftAction,twoSided,blocks]

theorem blocks_unitary {A D : B} (ha : IsMatrixUnitary A) (hd : IsMatrixUnitary D) :
    IsMatrixUnitary (blocks A D) := by
  simp only [IsMatrixUnitary, blocks_star,blocks_mul, ha.1,ha.2,hd.1,hd.2,blocks_one,and_self]

def parent {A D : B} (ha : IsMatrixUnitary A) (hd : IsMatrixUnitary D) : U4 :=
  ⟨blocks A D, blocks_unitary ha hd⟩

def smallFace (A : B) (d : Fin 4) := matrixPlaquette A (pauli d * A * pauli d)

theorem base_plaquette (V : U4) (d : Fin 4) :
    plaquette V 0 d = matrixPlaquette (V:M) (windowBranch d * (V:M) * windowBranch d) := by
  have h0 : windowBranch 0 = 1 := (blocks_branch 0).trans blocks_one
  have hd : (windowBranch d)ᴴ = windowBranch d := by
    simp only [windowBranch,leftAction,twoSided_adjoint,pauli_selfadjoint,Matrix.conjTranspose_one]
  simp only [plaquette,child,h0,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,hd]

theorem blocks_face {A D : B} (ha : IsMatrixUnitary A) (hd : IsMatrixUnitary D) (d : Fin 4) :
    plaquette (parent ha hd) 0 d = blocks (smallFace A d) (smallFace D d) := by
  rw [base_plaquette,blocks_branch]
  simp only [smallFace,parent,matrixPlaquette,blocks_mul,blocks_star]

/-- Unit blocks with trace 2a and Hermitian part a I have the same
quadratic response precisely when their squared real parts agree. -/
def HasCos (A : B) (a : ℂ) : Prop := A.trace = 2*a ∧ A+Aᴴ = (2*a) • (1:B)
theorem blocks_test {V : U4} {d : Fin 4} {A D : B} {a b : ℂ}
    (hw : plaquette V 0 d = blocks A D) (ha : HasCos A a) (hb : HasCos D b) :
    Scalar (sampleLeftGram (defect V 0 d)) ↔ a*a=b*b := by
  have hs : (blocks A D)ᴴ.trace = (blocks A D).trace := by
    rw [blocks_star,blocks_trace,blocks_trace]
    have th (X : B) (z : ℂ) (h : HasCos X z) : Xᴴ.trace = X.trace := by
      have ht := congrArg Matrix.trace h.2
      have ht1 : (1:B).trace = 2 := by norm_num [Matrix.trace]
      rw [Matrix.trace_add,Matrix.trace_smul,ht1,smul_eq_mul,h.1] at ht
      rw [h.1]
      linear_combination ht
    rw [th A a ha,th D b hb]
  rw [gram_formula,hw,hs,sub_sub,← smul_add,blocks_star,blocks_add,ha.2,hb.2,
    blocks_trace,ha.1,hb.1,blocks_smul,smul_smul,smul_smul]
  constructor
  · rintro ⟨z,hz⟩
    have h1 := congrArg (fun X : M => X (0,0) (0,0)) hz
    have h2 := congrArg (fun X : M => X (0,1) (0,1)) hz
    simp [blocks] at h1 h2
    linear_combination h2 / 4 - h1 / 4
  · intro he
    have ht : (2*a+2*b)*(2*a) = (2*a+2*b)*(2*b) := by linear_combination 4*he
    rw [ht,← blocks_smul,blocks_one,← sub_smul]
    exact ⟨_,rfl⟩

end
end ActualJointSpectrum
