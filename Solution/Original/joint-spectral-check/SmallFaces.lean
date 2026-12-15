module
public import ParentBlocks
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

/- These matrices are witnesses for surjectivity of the profile map on U(4).
   They supply no spectral projectors, charges or dynamics to that map. -/
def cycleB : B :=
  !![(1+Complex.I)/2, (1+Complex.I)/2; (-1+Complex.I)/2, (1-Complex.I)/2]
def flipB (z : ℂ) : B := !![0,z;1,0]

theorem unitB : IsMatrixUnitary (1:B) := by simp [IsMatrixUnitary]

theorem cycU : IsMatrixUnitary cycleB := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> norm_num [cycleB,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.div_re, Complex.div_im,Complex.normSq_apply]

theorem flipU (z : ℂ) (h : star z*z=1) : IsMatrixUnitary (flipB z) := by
  have h1 : (starRingEnd ℂ) z*z=1 := h
  have h2 : z*(starRingEnd ℂ) z=1 := (mul_comm _ _).trans h
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [flipB,Matrix.mul_apply,Fin.sum_univ_two,h1,h2]

theorem identity_faces (d : Fin 4) : smallFace 1 d = 1 := by
  have hs : pauli d * pauli d = 1 := by
    fin_cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  simp [smallFace,matrixPlaquette,hs]

theorem flip_faces (z : ℂ) (h : star z*z=1) (d : Fin 4) :
    smallFace (flipB z) d =
      if d = 1 ∨ d = 2 then !![z*z,0;0,star z*star z] else (1:B) := by
  have h1 : (starRingEnd ℂ) z*z=1 := h
  have h2 : z*(starRingEnd ℂ) z=1 := (mul_comm _ _).trans h
  fin_cases d <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [smallFace,matrixPlaquette,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] <;>
    norm_num [pauli,flipB,Matrix.one_apply,Complex.I_mul_I,h1,h2] <;> ring_nf <;>
    simp [Complex.I_sq]

theorem cycle_rotates (i : Fin 4) :
    cycleB * pauli i * cycleBᴴ = pauli (![0,3,1,2] i) := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    apply Complex.ext <;> norm_num [cycleB,pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Complex.div_re, Complex.div_im,Complex.normSq_apply]

theorem cycle_faces (i : Fin 4) :
    smallFace cycleB i = ![(1:B), Complex.I • pauli 3, Complex.I • pauli 1,
      Complex.I • pauli 2] i := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp only [smallFace,matrixPlaquette,Matrix.mul_apply,Fin.sum_univ_two,Matrix.conjTranspose_apply] <;>
    apply Complex.ext <;> norm_num [cycleB,pauli,Matrix.one_apply,Complex.div_re, Complex.div_im,Complex.normSq_apply]

end
end ActualJointSpectrum
