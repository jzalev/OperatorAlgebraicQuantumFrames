module
public import ParentDerivedReduction
@[expose] public section

/-! The two oriented rectangles of a proper nonzero parent. -/
namespace ParentDerivedGeneral
open ChallengeIV BoundaryV2 ActualJointSpectrum RestrictBimodule
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def faceD (V : U4) (p : Face) := defect V p.val.1 p.val.2
theorem faceD_mem (V : U4) (p : Face) : faceD V p ∈ actualSectorAlgebra V :=
  (actualSectorAlgebra V).sub_mem (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p,rfl⟩))
    (actualSectorAlgebra V).one_mem

theorem some_face (V : U4) (h0 : hull V ≠ ⊥) : ∃ p, faceD V p ≠ 0 := by
  by_contra! hh
  apply h0
  apply (zero_bimodule_iff_scalar_faces V).2
  intro p
  apply (fixed_adjoint_iff_scalar _ (plaquette_unitary V _ _)).1
  intro X
  have h : defect V p.val.1 p.val.2 = 0 := hh p
  apply sub_eq_zero.mp
  rw [← defect_apply,h]
  ext i j
  simp [act]

def ScalarAction (P T : EndM) : Prop := ∃ z : ℂ, T * P = z • P ∧ P * T = z • P

theorem scalar_closed {V : U4} (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    {P : EndM} (hs : Pᴴ = P) (hd : ∀ p : Face, ScalarAction P (faceD V p)) :
    ∀ T ∈ actualSectorAlgebra V, ScalarAction P T := by
  intro T hT
  unfold actualSectorAlgebra at hT
  induction hT using StarAlgebra.adjoin_induction with
  | mem X h =>
    rcases h with ⟨p,q,x,y,rfl⟩ | ⟨p,rfl⟩
    · rcases proper_corner V h0 h1 p q x y with hz|ho
      · exact ⟨0,by simp [hz],by simp [hz]⟩
      · exact ⟨1,by simp [ho],by simp [ho]⟩
    · obtain ⟨z,hz,hz'⟩ := hd p
      have he : barredUnitary (plaquette V p.val.1 p.val.2) = faceD V p + 1 :=
        (sub_add_cancel _ _).symm
      rw [he]
      exact ⟨z+1,by rw [Matrix.add_mul,hz,one_mul,add_smul,one_smul],
        by rw [Matrix.mul_add,hz',mul_one,add_smul,one_smul]⟩
  | algebraMap r =>
    exact ⟨r,by simp [Algebra.algebraMap_eq_smul_one],by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add X Y _ _ hX hY =>
    obtain ⟨z,hz,hz'⟩ := hX
    obtain ⟨w,hw,hw'⟩ := hY
    exact ⟨z+w,by rw [Matrix.add_mul,hz,hw,add_smul],by rw [Matrix.mul_add,hz',hw',add_smul]⟩
  | mul X Y _ _ hX hY =>
    obtain ⟨z,hz,hz'⟩ := hX
    obtain ⟨w,hw,hw'⟩ := hY
    exact ⟨z*w,by rw [Matrix.mul_assoc,hw,Matrix.mul_smul,hz,smul_smul,mul_comm z w],
      by rw [← Matrix.mul_assoc,hz',Matrix.smul_mul,hw',smul_smul]⟩
  | star X _ hX =>
    obtain ⟨z,hz,hz'⟩ := hX
    have aux (A B : EndM) (he : A*B = z • P) : Bᴴ*Aᴴ = star z • P := by
      rw [← Matrix.conjTranspose_mul,he,Matrix.conjTranspose_smul,hs]
    exact ⟨star z,by change Xᴴ * P = _; simpa only [hs] using aux _ _ hz',
      by change P * Xᴴ = _; simpa only [hs] using aux _ _ hz⟩

theorem scalar_minimal {A : StarSubalgebra ℂ EndM} {P : EndM} (hm : P ∈ A)
    (hs : Pᴴ = P) (hi : P*P=P) (hn : P ≠ 0) (h : ∀ T ∈ A, ScalarAction P T) :
    IsMinimalCentralSectorProjection A P := by
  refine ⟨⟨hm,hs,hi,hn,?_⟩,?_⟩
  · intro T hT
    obtain ⟨z,hz,hw⟩ := h T hT
    exact hw.trans hz.symm
  intro Q hQ hqp
  obtain ⟨z,hz,_⟩ := h Q hQ.mem
  have hq := hqp.symm.trans hz
  have he : z • Q = Q := by
    calc
      z • Q = z • (Q * P) := by rw [hqp]
      _ = Q * (z • P) := by rw [Matrix.mul_smul]
      _ = Q := by rw [← hq,hQ.idempotent]
  have h1 := smul_left_injective ℂ hQ.nonzero (he.trans (one_smul ℂ Q).symm)
  rwa [h1,one_smul] at hq

theorem corner_rank {P Q : M} (hp : P*P=P) (hq : Q*Q=Q) :
    (twoSided P Q).rank = P.rank * Q.rank := by
  have h := idempotent_trace_rank (show twoSided P Q * twoSided P Q = twoSided P Q by
    rw [twoSided_mul,hp,hq])
  rw [twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,
    idempotent_trace_rank hp,idempotent_trace_rank hq] at h
  exact_mod_cast h.symm

namespace Orientation
variable {V : U4} (s : Split V)

def F : EndM := twoSided s.P s.Q
def H : EndM := twoSided s.Q s.P

theorem Fs : (F s)ᴴ = F s := by rw [F,twoSided_adjoint,s.hs,s.hqstar]
theorem Hs : (H s)ᴴ = H s := by rw [H,twoSided_adjoint,s.hs,s.hqstar]
theorem Fi : F s * F s = F s := by rw [F,twoSided_mul,s.hp,s.hq]
theorem Hi : H s * H s = H s := by rw [H,twoSided_mul,s.hp,s.hq]
theorem FH : F s * H s = 0 := by rw [F,H,twoSided_mul,s.hpq]; simp [twoSided]
theorem HF : H s * F s = 0 := by rw [F,H,twoSided_mul,s.hqp]; simp [twoSided]
theorem ranks (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) :
    (F s).rank = 4 ∧ (H s).rank = 4 ∧ s.D.rank = 8 := by
  obtain ⟨hp,hq⟩ := s.ranks_two h0 h1
  rw [F,H,corner_rank s.hp s.hq,corner_rank s.hq s.hp,hp,hq]
  have hd : s.D.rank = 8 := by
    rw [Matrix.rank,s.range_eq,rowVec.finrank_map_eq]
    exact (proper_summary V h0 h1).1
  exact ⟨rfl,rfl,hd⟩

theorem face_formula (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) (p : Face) :
    ∃ u : ℂ, star u * u = 1 ∧
      faceD V p = (u-1) • F s + star (u-1) • H s := by
  obtain ⟨hp,hq⟩ := s.ranks_two h0 h1
  have hp0 : s.P ≠ 0 := by intro h; simp [h] at hp
  have hq0 : s.Q ≠ 0 := by intro h; simp [h] at hq
  have hsum : s.P + s.Q = 1 := by simp [Split.Q]
  obtain ⟨z,w,hz,hw,he⟩ := cross_phases V s.P s.Q s.hs s.hqstar hp0 hq0 s.hpq s.hqp hsum
    s.cross p.val.1 p.val.2
  refine ⟨z * star w,?_,?_⟩
  · rw [star_mul',star_star]
    linear_combination (w * star w) * hz + hw
  have hI : (1 : EndM) = twoSided (s.P+s.Q) (s.P+s.Q) := by simp [hsum,twoSided]
  rw [faceD,defect,barredUnitary,he,Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_smul,s.hs,s.hqstar,hI,F,H]
  have addL (A B C : M) : twoSided (A+B) C = twoSided A C + twoSided B C := by
    simp only [twoSided,Matrix.add_kronecker]
  have addR (A B C : M) : twoSided A (B+C) = twoSided A B + twoSided A C := by
    simp only [twoSided,Matrix.transpose_add,Matrix.kronecker_add]
  have sc (a b : ℂ) (A B : M) : twoSided (a • A) (b • B) = (a*b) • twoSided A B := by
    ext i j
    simp only [twoSided,Matrix.kroneckerMap_apply,Matrix.transpose_apply,Matrix.smul_apply,
      smul_eq_mul]
    ring
  have hz' : z * star z = 1 := (mul_comm _ _).trans hz
  have hw' : w * star w = 1 := (mul_comm _ _).trans hw
  simp only [addL,addR,sc,hz',hw',one_smul,star_sub,star_one,star_mul',star_star]
  module
end Orientation



end
end ParentDerivedGeneral

