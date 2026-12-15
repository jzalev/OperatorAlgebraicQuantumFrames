module
public import ParentDerivedRepresentation
@[expose] public section

/-! Nonzero matrix corners between minimal projections supply partial
isometries. This is a consequence of minimality and positivity. -/
namespace ParentDerivedRepresentation
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 12000

variable {A : StarSubalgebra ℂ EndM} {P Q R X : EndM}

def Related (A : StarSubalgebra ℂ EndM) (P Q : EndM) : Prop :=
  ∃ U : EndM, U ∈ A ∧ P*U=U ∧ U*Q=U ∧ U*Uᴴ=P ∧ Uᴴ*U=Q

theorem refle (hp : Atom A P) : Related A P P := by
  refine ⟨P,hp.1.mem,hp.1.idempotent,hp.1.idempotent,?_,?_⟩ <;>
    rw [hp.1.selfadjoint,hp.1.idempotent]

theorem Related.symm (h : Related A P Q) (hp : Atom A P) (hq : Atom A Q) : Related A Q P := by
  obtain ⟨U,hu,hl,hr,hu1,hu2⟩ := h
  refine ⟨Uᴴ,star_mem hu,?_,?_,?_,?_⟩
  · have he := congrArg Matrix.conjTranspose hr
    rwa [Matrix.conjTranspose_mul,hq.1.selfadjoint] at he
  · have he := congrArg Matrix.conjTranspose hl
    rwa [Matrix.conjTranspose_mul,hp.1.selfadjoint] at he
  · rw [Matrix.conjTranspose_conjTranspose,hu2]
  · rw [Matrix.conjTranspose_conjTranspose,hu1]

theorem Related.trans (h : Related A P Q) (g : Related A Q R) : Related A P R := by
  obtain ⟨U,hu,hl,hr,hu1,hu2⟩ := h
  obtain ⟨W,hw,hm,hn,hw1,hw2⟩ := g
  refine ⟨U*W,A.mul_mem hu hw,by rw [← mul_assoc,hl],by rw [mul_assoc,hn],?_,?_⟩
  · rw [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc W,hw1,← mul_assoc,hr,hu1]
  · rw [Matrix.conjTranspose_mul,mul_assoc,← mul_assoc Uᴴ,hu2,hm,hw2]

theorem scale {z : ℂ} (hn : X ≠ 0) (hq : Q*Q=Q) (hz : z • Q = Xᴴ*X) :
    ∃ c : ℂ, star c * c * z = 1 := by
  have h0 := mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hn
  have hpos := (Matrix.posSemidef_conjTranspose_mul_self X).trace_nonneg
  rw [← hz,Matrix.trace_smul,idempotent_trace_rank hq,smul_eq_mul] at h0 hpos
  have hr : Q.rank ≠ 0 := fun h => h0 (by simp [h])
  have hs : 0 < (Q.rank:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  rw [Complex.nonneg_iff,Complex.mul_re,Complex.mul_im] at hpos
  simp only [Complex.natCast_re,Complex.natCast_im,mul_zero,sub_zero,zero_add] at hpos
  have hi : z.im = 0 := (mul_eq_zero.mp hpos.2.symm).resolve_right hs.ne'
  have he : (z.re:ℂ) = z := Complex.ext rfl hi.symm
  have hz0 : z ≠ 0 := fun h => h0 (by simp [h])
  have hz1 : z.re ≠ 0 := fun h => hz0 (by rw [← he,h,Complex.ofReal_zero])
  have hge : 0 ≤ z.re := nonneg_of_mul_nonneg_left hpos.1 hs
  refine ⟨((Real.sqrt z.re : ℂ)⁻¹),?_⟩
  have hsq : (Real.sqrt z.re : ℂ) * (Real.sqrt z.re : ℂ) = z := by
    rw [← Complex.ofReal_mul,Real.mul_self_sqrt hge,he]
  simp only [star_inv₀,Complex.star_def,Complex.conj_ofReal,← mul_inv,hsq,inv_mul_cancel₀ hz0]

theorem related_of_corner (hp : Atom A P) (hq : Atom A Q)
    (hx : X ∈ A) (hne : P*X*Q ≠ 0) : Related A P Q := by
  let Y := P*X*Q
  have hy : Y ∈ A := A.mul_mem (A.mul_mem hp.1.mem hx) hq.1.mem
  have hl : P*Y=Y := by unfold Y; rw [← mul_assoc,← mul_assoc,hp.1.idempotent]
  have hr : Y*Q=Y := by unfold Y; rw [mul_assoc,hq.1.idempotent]
  have hl' := congrArg Matrix.conjTranspose hl
  have hr' := congrArg Matrix.conjTranspose hr
  rw [Matrix.conjTranspose_mul,hp.1.selfadjoint] at hl'
  rw [Matrix.conjTranspose_mul,hq.1.selfadjoint] at hr'
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp
    (atom_scalar hq (A.mul_mem (show Yᴴ ∈ A from star_mem hy) hy)
      (by rw [← mul_assoc,hr']) (by rw [mul_assoc,hr]))
  obtain ⟨w,hw⟩ := Submodule.mem_span_singleton.mp
    (atom_scalar hp (A.mul_mem hy (show Yᴴ ∈ A from star_mem hy))
      (by rw [← mul_assoc,hl]) (by rw [mul_assoc,hl']))
  have he : w • Y = z • Y := by
    calc
      _ = (w • P)*Y := by rw [smul_mul_assoc,hl]
      _ = Y*(z • Q) := by rw [hw,hz,mul_assoc]
      _ = _ := by rw [mul_smul_comm,hr]
  have heq := smul_left_injective ℂ (show Y ≠ 0 from hne) he
  subst w
  obtain ⟨c,hc⟩ := scale (show Y ≠ 0 from hne) hq.1.idempotent hz
  refine ⟨c • Y,A.smul_mem hy c,by rw [mul_smul_comm,hl],by rw [smul_mul_assoc,hr],?_,?_⟩
  · rw [Matrix.conjTranspose_smul,mul_smul_comm,smul_mul_assoc,← hw,
      smul_smul,smul_smul,hc,one_smul]
  · rw [Matrix.conjTranspose_smul,smul_mul_assoc,mul_smul_comm,← hz,
      smul_smul,smul_smul,hc,one_smul]


end
end ParentDerivedRepresentation

