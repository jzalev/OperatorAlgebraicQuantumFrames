module
public import CarrierTypesWitness
public import ParentDerivedFullWitness
@[expose] public section

/-! A common-parent certificate for the carrier M₂ ⊕ M₂. The tested
central element is recovered as the difference of two actual carrier words. -/
namespace CarrierTypesOctet
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedTemporal
  ParentDerivedFullCarrier MarkedSignatures CarrierTypes
open ParentDerivedFullWitness (plus sc diff I4 tensor eplus esc ediff eI)
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
set_option synthInstance.maxSize 4096

def D : Mat := (((-1,0),(1,0),(1,0),(-1,0)),((-1,0),(-1,0),(1,0),(1,0)),
  ((0,-1),(0,-1),(0,-1),(0,-1)),((1,0),(-1,0),(1,0),(-1,0)))
def raw (a b : Line) : Mat :=
  let w := rawFace D a b
  diff (diff (sc (2048,0) I4) (sc (tr (adj w)) w)) (sc (tr w) (adj w))
def R := diff (raw 0 2) (sc (1920,0) I4)
def S := diff (raw 1 3) (sc (1920,0) I4)
def T := mul (mul (rawFace D 0 1) R) (adj (rawFace D 0 1))
def Z := diff (tensor 3 1) (plus (tensor 3 2) (tensor 3 3))

theorem unit_check : mul (adj D) D = eye4 ∧ mul D (adj D) = eye4 := by decide +kernel
theorem z_check : adj Z = Z ∧ tr Z = (0,0) ∧ mul Z Z = sc (3,0) I4 := by decide +kernel
theorem derivation : diff (mul (mul R S) T) (mul (mul T S) R) =
    sc (0,-12884901888) Z := by decide +kernel
theorem noncomm : atIJ (mul R S) (0,0) (1,1) ≠ atIJ (mul S R) (0,0) (1,1) := by decide +kernel

def OK (a b : Line) : Prop :=
    mul Z (raw a b) = mul (raw a b) Z ∧
    (mul Z (rawFace D a b) = mul (rawFace D a b) Z ∨
     mul Z (rawFace D a b) = sc (-1,0) (mul (rawFace D a b) Z))
theorem signs (p : Face) : OK p.val.1 p.val.2 := by
  revert p
  apply (six_iff OK).mpr
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> unfold OK <;> decide +kernel

noncomputable section
def V : U4 := ⟨(2:ℂ)⁻¹ • eval D,by
  have h := unit_check
  constructor
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,← es,← ParentDerivedTemporal.em,h.1,ei,
      smul_smul,smul_smul]
    norm_num
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,← es,← ParentDerivedTemporal.em,h.2,ei,
      smul_smul,smul_smul]
    norm_num⟩

theorem child_actual (a : Line) :
    child V a = (2:ℂ)⁻¹ • eval (kids D a) := by
  simp only [child,V,kids,ParentDerivedTemporal.em,es,eb,Matrix.mul_smul,Matrix.smul_mul]

theorem face_actual (a b : Line) :
    plaquette V a b = (16:ℂ)⁻¹ • eval (rawFace D a b) := by
  simp only [plaquette,matrixPlaquette,child_actual,rawFace,ParentDerivedTemporal.em,es,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_assoc]
  norm_num

theorem actual_gram (a b : Line) :
    eval (raw a b) = (256:ℂ) • sampleLeftGram (defect V a b) := by
  rw [gram_formula,face_actual]
  simp only [raw,ediff,esc,et,es,eI,Matrix.conjTranspose_smul,Matrix.trace_smul,
    smul_eq_mul,smul_smul,smul_sub]
  norm_num [val]
  module

theorem inside (a b : Line) (hab : a < b) :
    eval (diff (raw a b) (sc (1920,0) I4)) ∈ carrier V := by
  rw [ediff,esc,eI,actual_gram]
  exact (carrier V).sub_mem ((carrier V).smul_mem
    (show faceLeftGram V ⟨(a,b),hab⟩ ∈ carrier V from Generated.gram _) _)
    ((carrier V).smul_mem (one_mem _) _)

theorem r_mem : eval R ∈ carrier V := inside 0 2 (by decide)
theorem s_mem : eval S ∈ carrier V := inside 1 3 (by decide)
theorem t_mem : eval T ∈ carrier V := by
  have ht : adjointAction (W V ⟨(0,1),by decide⟩) (eval R) ∈ carrier V :=
    Generated.transport _ r_mem
  have h := (carrier V).smul_mem ht (256:ℂ)
  change (256:ℂ) • adjointAction (plaquette V 0 1) (eval R) ∈ carrier V at h
  rw [face_actual,adjointAction,Matrix.conjTranspose_smul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,smul_smul] at h
  rw [T,ParentDerivedTemporal.em,ParentDerivedTemporal.em,es]
  norm_num at h
  exact h

theorem z_mem : eval Z ∈ carrier V := by
  have h : eval (diff (mul (mul R S) T) (mul (mul T S) R)) ∈ carrier V := by
    simp only [ediff,ParentDerivedTemporal.em]
    exact (carrier V).sub_mem (mul_mem (mul_mem r_mem s_mem) t_mem)
      (mul_mem (mul_mem t_mem s_mem) r_mem)
  rw [derivation,esc] at h
  have hn : val (0,-12884901888) ≠ 0 := by norm_num [val]
  have hm := (carrier V).smul_mem h (val (0,-12884901888))⁻¹
  rwa [smul_smul,inv_mul_cancel₀ hn,one_smul] at hm

theorem z_gram (p : Face) : Commute (eval Z) (faceLeftGram V p) := by
  have hh := congrArg eval (signs p).1
  rw [ParentDerivedTemporal.em,ParentDerivedTemporal.em,actual_gram,Matrix.smul_mul,Matrix.mul_smul] at hh
  exact (smul_right_injective M (show (256:ℂ) ≠ 0 by norm_num)) hh

theorem z_sign (p : Face) :
    Commute (eval Z) (W V p) ∨ eval Z * W V p = -(W V p * eval Z) := by
  rw [W,face_actual]
  rcases (signs p).2 with he | he
  · left
    have h := congrArg eval he
    rw [ParentDerivedTemporal.em,ParentDerivedTemporal.em] at h
    exact (show Commute (eval Z) _ from h).smul_right _
  · right
    have h := congrArg eval he
    rw [ParentDerivedTemporal.em,esc,ParentDerivedTemporal.em] at h
    rw [Matrix.mul_smul,Matrix.smul_mul,h]
    simp [val]

theorem realized : Shape V 2 2 1 := by
  have hz : (eval Z)ᴴ = eval Z := by rw [← es,z_check.1]
  have ht : (eval Z).trace = 0 := by rw [← et,z_check.2.1];simp [val]
  have hi : eval Z * eval Z = (3:ℂ) • (1:M) := by
    rw [← ParentDerivedTemporal.em,z_check.2.2,esc,eI];simp [val]
  obtain ⟨P,hp,hn⟩ := central_split z_mem hz ht hi (central_sign hz z_gram z_sign)
  apply pair_factor hp hn r_mem s_mem
  intro h
  have he := h.eq
  rw [← ParentDerivedTemporal.em,← ParentDerivedTemporal.em] at he
  exact noncomm (val_inj (congrArg (fun X : M => X (0,0) (1,1)) he))


end
end CarrierTypesOctet
