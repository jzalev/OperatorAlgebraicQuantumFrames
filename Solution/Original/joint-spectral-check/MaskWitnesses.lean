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

open scoped Classical

def eighth : ℂ := (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I)

theorem eighth_spec : star eighth * eighth = 1 ∧ eighth * eighth = Complex.I := by
  have hr : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  simp only [eighth, Complex.star_def,Complex.conj_ofReal,map_div₀,map_ofNat,map_add,map_mul,
    map_one,Complex.conj_I]
  constructor
  · linear_combination (1-Complex.I^2)/4*hr - Complex.I_sq/2
  · linear_combination ((1+Complex.I)^2)/4*hr + Complex.I_sq/2

theorem cos_unit : HasCos 1 1 := by norm_num [HasCos,Matrix.trace,two_smul]
theorem cos_cyc (d : Fin 4) (hd : d ≠ 0) : HasCos (smallFace cycleB d) 0 := by
  rw [cycle_faces]
  constructor
  · fin_cases d <;> norm_num [Matrix.trace,Fin.sum_univ_two,pauli] at *
  · fin_cases d <;> simp [Matrix.conjTranspose_smul,pauli_selfadjoint,neg_smul] at *

theorem cos_flip (d : Fin 4) (hd : d = 1 ∨ d = 2) :
    HasCos (smallFace (flipB eighth) d) 0 := by
  rw [flip_faces _ eighth_spec.1, ite_eq_left hd,eighth_spec.2,
    ← star_mul',eighth_spec.2]
  constructor
  · norm_num [Matrix.trace,Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num

theorem flip_trivial : smallFace (flipB eighth) 3 = 1 := by
  rw [flip_faces _ eighth_spec.1,ite_eq_right (by decide)]

theorem bits_of_cos {A D : B} (ha : IsMatrixUnitary A) (hd : IsMatrixUnitary D)
    (i : Fin 4) {x y : ℂ} (hx : HasCos (smallFace A i) x) (hy : HasCos (smallFace D i) y) :
    splitFace (parent ha hd) 0 i = decide (x*x ≠ y*y) := by
  simp only [splitFace, blocks_test (blocks_face ha hd i) hx hy, ne_eq]

theorem bits_one : bits (parent cycU (flipU _ eighth_spec.1)) = (false,false,true) := by
  have h3 : HasCos (smallFace (flipB eighth) 3) 1 := by rw [flip_trivial]; exact cos_unit
  unfold bits
  rw [bits_of_cos _ _ 1 (cos_cyc _ (by decide)) (cos_flip _ (by decide)),
    bits_of_cos _ _ 2 (cos_cyc _ (by decide)) (cos_flip _ (by decide)),
    bits_of_cos _ _ 3 (cos_cyc _ (by decide)) h3]
  norm_num

theorem cos_id (d : Fin 4) : HasCos (smallFace 1 d) 1 := by rw [identity_faces]; exact cos_unit
theorem bits_two : bits (parent unitB (flipU _ eighth_spec.1)) = (true,true,false) := by
  have h3 : HasCos (smallFace (flipB eighth) 3) 1 := by rw [flip_trivial]; exact cos_unit
  unfold bits
  rw [bits_of_cos _ _ 1 (cos_id _) (cos_flip _ (by decide)),
    bits_of_cos _ _ 2 (cos_id _) (cos_flip _ (by decide)),bits_of_cos _ _ 3 (cos_id _) h3]
  norm_num

theorem bits_three : bits (parent unitB cycU) = (true,true,true) := by
  unfold bits
  rw [bits_of_cos _ _ 1 (cos_id _) (cos_cyc _ (by decide)),
    bits_of_cos _ _ 2 (cos_id _) (cos_cyc _ (by decide)),
    bits_of_cos _ _ 3 (cos_id _) (cos_cyc _ (by decide))]
  norm_num

theorem bits_full_same : bits (parent cycU cycU) = unsplit := by
  unfold bits unsplit
  rw [bits_of_cos _ _ 1 (cos_cyc _ (by decide)) (cos_cyc _ (by decide)),
    bits_of_cos _ _ 2 (cos_cyc _ (by decide)) (cos_cyc _ (by decide)),
    bits_of_cos _ _ 3 (cos_cyc _ (by decide)) (cos_cyc _ (by decide))]
  norm_num

end
end ActualJointSpectrum
