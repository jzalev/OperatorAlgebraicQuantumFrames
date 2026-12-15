module
public import FaceSpectrum
public import ChallengeIV.IV1Zero
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

def Scalar (A : M) : Prop := ∃ z : ℂ, A = z • (1:M)

theorem scalar_conj_iff (U : U4) (A : M) : Scalar (coordinates U A) ↔ Scalar A := by
  unfold Scalar coordinates adjointAction
  constructor
  · rintro ⟨z,hz⟩
    have hh := congrArg (fun X : M => (U:M)ᴴ * X * (U:M)) hz
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc, (unitary_eqs U).1, Matrix.one_mul,
      Matrix.mul_assoc, (unitary_eqs U).1,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,
      Matrix.mul_one,(unitary_eqs U).1] at hh
    exact ⟨z,hh⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z,by rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,(unitary_eqs U).2]⟩

theorem paired_diag_center (d : Index → ℂ)
    (h : (d (0,0)=d (0,1) ∧ d (1,0)=d (1,1)) ∨
      (d (0,0)=d (1,0) ∧ d (0,1)=d (1,1)) ∨
      (d (0,0)=d (1,1) ∧ d (0,1)=d (1,0))) :
    let A := Matrix.diagonal d
    Scalar ((A - (A.trace / 4) • (1:M)) * (A - (A.trace / 4) • (1:M))) := by
  let m := (Matrix.diagonal d).trace / 4
  have he : Matrix.diagonal d - m • (1:M) = Matrix.diagonal (fun i => d i - m) := by
    ext i j
    by_cases hx : i=j <;> simp [hx]
  dsimp only
  rw [he,Matrix.diagonal_mul_diagonal]
  refine ⟨(d (0,0) - m)*(d (0,0) - m), ?_⟩
  ext i j
  by_cases hx : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,smul_eq_mul,mul_one]
    obtain ⟨i,j⟩ := i
    simp only [m, Matrix.trace_diagonal,Fintype.sum_prod_type,Fin.sum_univ_two]
    rcases h with ⟨ha,hb⟩|⟨ha,hb⟩|⟨ha,hb⟩ <;>
      fin_cases i <;> fin_cases j <;> simp [ha,hb] <;> ring
  · simp [hx]

theorem centered_scalar (V : U4) (a b : Fin 4) (hab : a ≠ b) :
    let A := sampleLeftGram (defect V a b)
    Scalar ((A - (A.trace / 4) • (1:M)) * (A - (A.trace / 4) • (1:M))) := by
  obtain ⟨U,f,r,h1,h3,hg⟩ := gram_diagonal V a b hab
  let d : Index → ℂ := fun i => (8+2*r) - r*(f i*f i)
  have hd := paired_diag_center d (by
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h1 h3
    rcases squared_pairs _ _ _ _ h1 h3 with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      simp only [d,ha,hb] <;> tauto)
  have hc (z : ℂ) : coordinates U (Matrix.diagonal d - z • (1:M)) =
      coordinates U (Matrix.diagonal d) - z • (1:M) := by
    simp only [coordinates,adjointAction,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_one,(unitary_eqs U).2]
  dsimp only at hd ⊢
  change sampleLeftGram (defect V a b) = coordinates U (Matrix.diagonal d) at hg
  rw [hg, show (coordinates U (Matrix.diagonal d)).trace = (Matrix.diagonal d).trace from
    trace_conj _ (unitary_eqs U) _, ← hc, ← coordinate_mul, scalar_conj_iff]
  exact hd

theorem gram_covariant (V : U4) (c a b : Fin 4) :
    adjointAction (windowBranch c) (sampleLeftGram (defect V a b)) =
      sampleLeftGram (defect V (pauliProductLabel c a) (pauliProductLabel c b)) := by
  rw [gram_formula,gram_formula,← plaquette_receiving]
  let U : U4 := ⟨windowBranch c,windowBranch_unitary c⟩
  have hs : (adjointAction (windowBranch c) (plaquette V a b))ᴴ =
      adjointAction (windowBranch c) (plaquette V a b)ᴴ := (coordinate_star U _).symm
  rw [hs]
  simp only [adjointAction,trace_conj _ (windowBranch_unitary c),Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,(windowBranch_unitary c).2]

theorem translate_scalar (V : U4) (a b : Fin 4) :
    Scalar (sampleLeftGram (defect V a b)) ↔
      Scalar (sampleLeftGram (defect V 0 (pauliProductLabel a b))) := by
  have h := gram_covariant V a a b
  rw [receiving_label_self] at h
  rw [← h]
  exact (scalar_conj_iff ⟨windowBranch a,windowBranch_unitary a⟩ _).symm




end
end ActualJointSpectrum
