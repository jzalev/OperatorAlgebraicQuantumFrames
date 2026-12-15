module
public import DiagonalPauliPhase
public import NeutralResponse
@[expose] public section

namespace DiagonalPauliPhase
open ChallengeIV BoundaryV2 MarkedSignatures
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

theorem diag_line (c : Fin 4 → ℂ) (a : Fin 4) : diag c * pauliLine a = c a • pauliLine a := by
  unfold diag
  rw [Matrix.sum_mul,Finset.sum_eq_single a]
  · simp [pauliLine_product]
  · intro b _ hba
    simp [pauliLine_product,hba]
  · simp

theorem line_diag (c : Fin 4 → ℂ) (a : Fin 4) : pauliLine a * diag c = c a • pauliLine a := by
  unfold diag
  rw [Matrix.mul_sum,Finset.sum_eq_single a]
  · simp [pauliLine_product]
  · intro b _ hba
    simp [pauliLine_product,Ne.symm hba]
  · simp

theorem phase_line_fixed (d a : Fin 4) (z : ℂ) (hz : star z*z=1) :
    adjointAction (phase d z) (pauliLine a) = pauliLine a := by
  unfold adjointAction
  rw [phase,diag_line,Matrix.smul_mul,diag_star,line_diag,smul_smul]
  have hc : coeff d z a * star (coeff d z a) = 1 := by
    unfold coeff
    split_ifs
    · simp
    · exact (mul_comm _ _).trans hz
  rw [hc,one_smul]

theorem rotate_generator (q d : Fin 4) :
    adjointAction (windowBranch q) (WindowPauliAdjoints.conjugation d) =
      WindowPauliAdjoints.signs q d • WindowPauliAdjoints.conjugation d := by
  fin_cases q <;> fin_cases d <;> ext ⟨i,j⟩ ⟨k,l⟩ <;>
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [adjointAction,windowBranch,leftAction,WindowPauliAdjoints.conjugation,
      WindowPauliAdjoints.signs,barredUnitary,twoSided,pauli,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.kroneckerMap_apply,
      Matrix.conjTranspose_apply,Matrix.transpose_apply,Matrix.one_apply]

theorem rotate_phase_same (d : Fin 4) (z : ℂ) :
    adjointAction (windowBranch d) (phase d z) = phase d z := by
  nth_rw 1 [phase_affine]
  simp only [adjointAction,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,(windowBranch_unitary d).2]
  change ((1+z)/2) • (1:M) + ((1-z)/2) •
    adjointAction (windowBranch d) (WindowPauliAdjoints.conjugation d) = _
  rw [rotate_generator]
  simp only [WindowPauliAdjoints.signs,or_true,ite_true,one_smul]
  exact (phase_affine d z).symm

theorem rotate_phase_other (q d : Fin 4) (hq : q ≠ 0) (hd : d ≠ 0) (hqd : q ≠ d)
    (z : ℂ) (hz : star z*z=1) :
    adjointAction (windowBranch q) (phase d z) = z • (phase d z)ᴴ := by
  have hz' : z*star z=1 := (mul_comm _ _).trans hz
  have ha : z*((1+star z)/2)=(1+z)/2 := by linear_combination (1/2:ℂ)*hz'
  have hb : z*((1-star z)/2)= -((1-z)/2) := by linear_combination -(1/2:ℂ)*hz'
  rw [phase_star,phase_affine d (star z),smul_add,smul_smul,smul_smul,ha,hb]
  nth_rw 1 [phase_affine]
  simp only [adjointAction,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,(windowBranch_unitary q).2]
  change ((1+z)/2) • (1:M) + ((1-z)/2) •
    adjointAction (windowBranch q) (WindowPauliAdjoints.conjugation d) = _
  rw [rotate_generator]
  simp [WindowPauliAdjoints.signs,hq,hd,hqd]

theorem branch_zero : windowBranch 0 = (1:M) := by
  simp [windowBranch,leftAction,pauli,twoSided]

theorem child_zero (V : U4) : child V 0 = (V:M) := by
  simp [child,branch_zero]

theorem child_phase (V : U4) (d q : Fin 4) (z : ℂ) (hz : star z*z=1) :
    child (parent V d z hz) q =
      adjointAction (adjointAction (windowBranch q) (phase d z)) (child V q) := by
  let K : U4 := ⟨windowBranch q,windowBranch_unitary q⟩
  change coordinates K (phase d z * (V:M) * (phase d z)ᴴ) =
    coordinates K (phase d z) * coordinates K (V:M) * (coordinates K (phase d z))ᴴ
  rw [coordinate_mul,coordinate_mul,coordinate_star]

theorem child_phase_zero (V : U4) (d : Fin 4) (z : ℂ) (hz : star z*z=1) :
    child (parent V d z hz) 0 = phase d z * (V:M) * (phase d z)ᴴ := by
  rw [child_phase,child_zero,branch_zero]
  simp [adjointAction]

theorem child_phase_same (V : U4) (d : Fin 4) (z : ℂ) (hz : star z*z=1) :
    child (parent V d z hz) d = adjointAction (phase d z) (child V d) := by
  rw [child_phase,rotate_phase_same]

theorem child_phase_other (V : U4) (d q : Fin 4) (hq : q ≠ 0) (hd : d ≠ 0)
    (hqd : q ≠ d) (z : ℂ) (hz : star z*z=1) :
    child (parent V d z hz) q = (phase d z)ᴴ * child V q * phase d z := by
  rw [child_phase,rotate_phase_other q d hq hd hqd z hz]
  simp only [adjointAction,Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,
    Matrix.smul_mul,Matrix.mul_smul,smul_smul,hz,one_smul]

theorem trace_phase (d a : Fin 4) (z : ℂ) (hz : star z*z=1) (X : M) :
    (pauliLine a * adjointAction (phase d z) X).trace = (pauliLine a * X).trace := by
  have h : (adjointAction (phase d z) (pauliLine a * X)).trace = (pauliLine a * X).trace := by
    unfold adjointAction
    rw [Matrix.trace_mul_cycle,(phase_unitary d z hz).1,Matrix.one_mul]
  let F : U4 := unit d z hz
  change (coordinates F (pauliLine a * X)).trace = _ at h
  rw [coordinate_mul] at h
  change (adjointAction (phase d z) (pauliLine a) * adjointAction (phase d z) X).trace = _ at h
  rw [phase_line_fixed d a z hz] at h
  exact h

theorem weight_outer (d a : Fin 4) (z : ℂ) (hz : star z*z=1) (X : M) :
    lineWeight (phase d z * X * phase d z) a = lineWeight X a := by
  unfold lineWeight
  rw [← adjointAction_comp,phase_line_fixed d 0 z hz,← adjointAction_comp,trace_phase d a z hz]

theorem weight_conjugate (d a : Fin 4) (z : ℂ) (hz : star z*z=1) (X : M) :
    lineWeight (adjointAction (phase d z) X) a = lineWeight X a := by
  have hs : star (star z)*star z=1 := by simpa only [star_star] using (mul_comm _ _).trans hz
  unfold lineWeight adjointAction
  change (pauliLine a * adjointAction ((phase d z * X) * (phase d z)ᴴ) (pauliLine 0)).trace = _
  rw [← adjointAction_comp,phase_star,phase_line_fixed d 0 (star z) hs,
    ← adjointAction_comp,trace_phase d a z hz]
  rfl

theorem same_face (V : U4) (d : Fin 4) (z : ℂ) (hz : star z*z=1) :
    plaquette (parent V d z hz) 0 d = adjointAction (phase d z) (plaquette V 0 d) := by
  let F : U4 := unit d z hz
  have h0 : child (parent V d z hz) 0 = coordinates F (child V 0) := by
    rw [child_phase_zero V d z hz,child_zero V]
    rfl
  have hd : child (parent V d z hz) d = coordinates F (child V d) :=
    child_phase_same V d z hz
  exact (congrArg₂ matrixPlaquette h0 hd).trans
    (coordinate_plaquette F (child V 0) (child V d))

theorem same_face_weights (V : U4) (d a : Fin 4) (z : ℂ) (hz : star z*z=1) :
    lineWeight (plaquette (parent V d z hz) 0 d) a = lineWeight (plaquette V 0 d) a := by
  rw [same_face V d z hz,weight_conjugate d a z hz]

def core (V : U4) (d q : Fin 4) (w : ℂ) : M :=
  (V:M) * (phase d w)ᴴ * child V q * phase d w * (V:M)ᴴ *
    (phase d w)ᴴ * (child V q)ᴴ

theorem other_face (V : U4) (d q : Fin 4) (hq : q ≠ 0) (hd : d ≠ 0)
    (hqd : q ≠ d) (z : ℂ) (hz : star z*z=1) :
    plaquette (parent V d z hz) 0 q = phase d z * core V d q (z*z) * phase d z := by
  rw [plaquette,child_phase_zero,child_phase_other V d q hq hd hqd]
  simp only [matrixPlaquette,core,← phase_square d z,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem other_face_weights (V : U4) (d q a : Fin 4) (hq : q ≠ 0) (hd : d ≠ 0)
    (hqd : q ≠ d) (z : ℂ) (hz : star z*z=1) :
    lineWeight (plaquette (parent V d z hz) 0 q) a = lineWeight (core V d q (z*z)) a := by
  rw [other_face V d q hq hd hqd z hz,weight_outer d a z hz]






end
end DiagonalPauliPhase
