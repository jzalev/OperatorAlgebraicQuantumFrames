module
public import ParentDerivedOrientation
@[expose] public section

/-! The actual proper case, with no independently supplied resolution. -/
namespace ParentDerivedGeneral
open ChallengeIV BoundaryV2 ActualJointSpectrum RestrictBimodule
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 12000

def Active (V : U4) (T : EndM) : Prop :=
  IsMinimalCentralSectorProjection (actualSectorAlgebra V) T ∧
  ∃ p : Face, T * faceD V p ≠ 0

private theorem unscale (A : StarSubalgebra ℂ EndM) {r : ℂ} (hr : r ≠ 0)
    {X : EndM} (h : r • X ∈ A) : X ∈ A := by
  simpa only [smul_smul,inv_mul_cancel₀ hr,one_smul] using A.smul_mem h r⁻¹

private theorem nonzero_of_rank {T : EndM} {n : ℕ} (h : T.rank=n) (hn : n ≠ 0) :
    T ≠ 0 := by
  intro ht
  exact hn (by simpa [ht] using h.symm)

namespace Orientation
variable {V : U4} (s : Split V)

theorem coeff (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) (p : Face) :
    ∃ r : ℂ, faceD V p = r • F s + star r • H s ∧
      (faceD V p)ᴴ = star r • F s + r • H s := by
  obtain ⟨u,_,he⟩ := face_formula s h0 h1 p
  exact ⟨u-1,he,by rw [he,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul,Fs,Hs,star_star]⟩

theorem adjoint_product (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    (p : Face) (hp : faceD V p ≠ 0) :
    ∃ r : ℂ, r ≠ 0 ∧ (faceD V p)ᴴ * faceD V p = r • s.D := by
  obtain ⟨r,he,hs⟩ := coeff s h0 h1 p
  have hr : r ≠ 0 := by intro hz; exact hp (by simp [he,hz])
  refine ⟨star r * r,mul_ne_zero (star_ne_zero.mpr hr) hr,?_⟩
  rw [hs,he]
  change _ = _ • (F s + H s)
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
    Fi,Hi,FH,HF,smul_zero,add_zero,zero_add,smul_smul,smul_add]
  module

theorem support_mem (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) :
    s.D ∈ actualSectorAlgebra V := by
  obtain ⟨p,hp⟩ := some_face V h0
  obtain ⟨r,hr,he⟩ := adjoint_product s h0 h1 p hp
  apply unscale _ hr
  rw [← he]
  have hs : (faceD V p)ᴴ ∈ actualSectorAlgebra V := by
    change star (faceD V p) ∈ actualSectorAlgebra V
    exact (actualSectorAlgebra V).star_mem' (faceD_mem V p)
  exact (actualSectorAlgebra V).mul_mem hs (faceD_mem V p)

theorem scalarF (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) :
    ∀ Y ∈ actualSectorAlgebra V, ScalarAction (F s) Y := by
  apply scalar_closed h0 h1 (Fs s)
  intro p
  obtain ⟨r,he,_⟩ := coeff s h0 h1 p
  exact ⟨r,by rw [he,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,Fi,HF,smul_zero,add_zero],
    by rw [he,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,Fi,FH,smul_zero,add_zero]⟩

theorem scalarH (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) :
    ∀ Y ∈ actualSectorAlgebra V, ScalarAction (H s) Y := by
  apply scalar_closed h0 h1 (Hs s)
  intro p
  obtain ⟨r,he,_⟩ := coeff s h0 h1 p
  exact ⟨star r,by rw [he,Matrix.add_mul,Matrix.smul_mul,Matrix.smul_mul,FH,Hi,smul_zero,zero_add],
    by rw [he,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,HF,Hi,smul_zero,zero_add]⟩

theorem real_action (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    (hr : ∀ p, (faceD V p)ᴴ = faceD V p) :
    ∀ Y ∈ actualSectorAlgebra V, ScalarAction s.D Y := by
  apply scalar_closed h0 h1 s.selfadj
  intro p
  obtain ⟨r,he,hs⟩ := coeff s h0 h1 p
  have hf := nonzero_of_rank (ranks s h0 h1).1 (by decide)
  have heq : star r = r := by
    apply smul_left_injective ℂ hf
    have hh := congrArg (fun X : EndM => X * F s) (hr p)
    change (faceD V p)ᴴ * F s = faceD V p * F s at hh
    rw [hs,he] at hh
    simpa only [Matrix.add_mul,Matrix.smul_mul,Fi,HF,smul_zero,add_zero] using hh
  have hD : faceD V p = r • s.D := by rw [he,heq,← smul_add]; rfl
  exact ⟨r,by rw [hD,Matrix.smul_mul,s.idem],by rw [hD,Matrix.mul_smul,s.idem]⟩

theorem real_unique (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    (hr : ∀ p, (faceD V p)ᴴ = faceD V p) (T : EndM) :
    Active V T ↔ T = s.D := by
  have hd := nonzero_of_rank (ranks s h0 h1).2.2 (by decide)
  have hm := scalar_minimal (support_mem s h0 h1) s.selfadj s.idem hd (real_action s h0 h1 hr)
  have he (p : Face) : s.D * faceD V p = faceD V p :=
    (defect_supported (represents_of_split s) _ _).1
  constructor
  · rintro ⟨ht,p,hp⟩
    by_contra hn
    apply hp
    rw [← he p,← Matrix.mul_assoc,distinctMinimalCentralSectors_mul_zero ht hm hn,zero_mul]
  · rintro rfl
    obtain ⟨p,hp⟩ := some_face V h0
    exact ⟨hm,p,by rwa [he]⟩

theorem nonreal_both (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    (hn : ∃ p, (faceD V p)ᴴ ≠ faceD V p) : Active V (F s) ∧ Active V (H s) := by
  obtain ⟨p,hp⟩ := hn
  obtain ⟨r,he,hs⟩ := coeff s h0 h1 p
  have hr : r ≠ star r := by
    intro h
    exact hp (by rw [hs,he,← h])
  have h0r : r ≠ 0 := by intro h; exact hr (by simp [h])
  have hf := nonzero_of_rank (ranks s h0 h1).1 (by decide)
  have hh := nonzero_of_rank (ranks s h0 h1).2.1 (by decide)
  have hm : F s ∈ actualSectorAlgebra V := by
    apply unscale _ (sub_ne_zero.mpr hr)
    have ha : (r-star r) • F s = faceD V p - star r • s.D := by
      rw [he,show s.D = F s + H s from rfl]
      module
    rw [ha]
    exact (actualSectorAlgebra V).sub_mem (faceD_mem V p)
      ((actualSectorAlgebra V).smul_mem (support_mem s h0 h1) (star r))
  have hk : H s ∈ actualSectorAlgebra V := by
    have hi : s.D - F s ∈ actualSectorAlgebra V :=
      (actualSectorAlgebra V).sub_mem (support_mem s h0 h1) hm
    rwa [show s.D = F s + H s from rfl,add_sub_cancel_left] at hi
  constructor
  · refine ⟨scalar_minimal hm (Fs s) (Fi s) hf (scalarF s h0 h1),p,?_⟩
    rw [he,Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,Fi,FH,smul_zero,add_zero]
    exact smul_ne_zero h0r hf
  · refine ⟨scalar_minimal hk (Hs s) (Hi s) hh (scalarH s h0 h1),p,?_⟩
    rw [he,Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,HF,Hi,smul_zero,zero_add]
    exact smul_ne_zero (star_ne_zero.mpr h0r) hh

theorem nonreal_all (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    (hn : ∃ p, (faceD V p)ᴴ ≠ faceD V p) (T : EndM) :
    Active V T ↔ T = F s ∨ T = H s := by
  obtain ⟨hf,hh⟩ := nonreal_both s h0 h1 hn
  constructor
  · rintro ⟨ht,p,hp⟩
    by_contra! h
    obtain ⟨r,he,_⟩ := coeff s h0 h1 p
    exact hp (by rw [he,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
      distinctMinimalCentralSectors_mul_zero ht hf.1 h.1,
      distinctMinimalCentralSectors_mul_zero ht hh.1 h.2,smul_zero,smul_zero,add_zero])
  · rintro (rfl|rfl) <;> assumption
end Orientation

open _root_.ParentDerivedGeneral.Orientation

theorem proper_dichotomy (V : U4) (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) :
    ((∀ p : Face, (faceD V p)ᴴ = faceD V p) ∧
      ∃ P : EndM, P.rank = 8 ∧ ∀ T, Active V T ↔ T = P) ∨
    ((∃ p : Face, (faceD V p)ᴴ ≠ faceD V p) ∧
      ∃ P Q : EndM, P.rank = 4 ∧ Q.rank = 4 ∧ P ≠ Q ∧ P * Q = 0 ∧
        ∀ T, Active V T ↔ T = P ∨ T = Q) := by
  obtain ⟨s⟩ := actual_split V h0 h1
  obtain ⟨hf,hh,hd⟩ := ranks s h0 h1
  by_cases hr : ∀ p, (faceD V p)ᴴ = faceD V p
  · exact Or.inl ⟨hr,s.D,hd,real_unique s h0 h1 hr⟩
  push Not at hr
  refine Or.inr ⟨hr,F s,H s,hf,hh,?_,FH s,nonreal_all s h0 h1 hr⟩
  intro he
  exact (nonreal_both s h0 h1 hr).1.1.1.nonzero (by
    calc
      F s = F s * F s := (Fi s).symm
      _ = F s * H s := congrArg (fun X => F s * X) he
      _ = 0 := FH s)


end
end ParentDerivedGeneral

