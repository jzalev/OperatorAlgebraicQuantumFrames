module
public import ParentDerivedDichotomy
@[expose] public section

/-! The full central decomposition for a proper nonzero parent: both the
retained summands and the unique summand invisible to all six defects. -/
namespace ParentDerivedGeneral
open ChallengeIV BoundaryV2 ActualJointSpectrum RestrictBimodule
open _root_.ParentDerivedGeneral.Orientation
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem proper_active_scalar {V : U4} (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    {T : EndM} (ht : Active V T) :
    ∀ X ∈ actualSectorAlgebra V, ScalarAction T X := by
  obtain ⟨s⟩ := actual_split V h0 h1
  by_cases h : ∀ p, (faceD V p)ᴴ = faceD V p
  · rw [(real_unique s h0 h1 h T).mp ht]
    exact real_action s h0 h1 h
  push Not at h
  rcases (nonreal_all s h0 h1 h T).mp ht with rfl|rfl
  · exact scalarF s h0 h1
  · exact scalarH s h0 h1

theorem proper_simple {V : U4} (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤)
    {T : EndM} (ht : Active V T) (Y : EndM) :
    (∃ X ∈ actualSectorAlgebra V, Y = T * X * T) ↔ ∃ z : ℂ, Y = z • T := by
  constructor
  · rintro ⟨X,hX,rfl⟩
    obtain ⟨z,_,hz⟩ := proper_active_scalar h0 h1 ht X hX
    exact ⟨z,by rw [hz,Matrix.smul_mul,ht.1.1.idempotent]⟩
  · rintro ⟨z,rfl⟩
    exact ⟨z • T,(actualSectorAlgebra V).smul_mem ht.1.1.mem z,
      by rw [Matrix.mul_smul,ht.1.1.idempotent,Matrix.smul_mul,ht.1.1.idempotent]⟩

def Inactive (V : U4) (T : EndM) : Prop :=
  IsMinimalCentralSectorProjection (actualSectorAlgebra V) T ∧
  ∀ p : Face, T * faceD V p = 0

theorem proper_inactive (V : U4) (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) :
    ∃ N : EndM, N.rank = 8 ∧ Represents V (1-N) ∧
      (∀ X ∈ actualSectorAlgebra V, ScalarAction N X) ∧
      (∀ T, Inactive V T ↔ T = N) := by
  obtain ⟨s⟩ := actual_split V h0 h1
  let N : EndM := 1 - s.D
  have ns : Nᴴ = N := by rw [show N=1-s.D from rfl,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one,s.selfadj]
  have nd : N * s.D = 0 := by rw [show N=1-s.D from rfl,Matrix.sub_mul,one_mul,s.idem,sub_self]
  have ni : N*N=N := by
    change N*(1-s.D)=N
    rw [Matrix.mul_sub,nd,mul_one,sub_zero]
  have nr : N.rank=8 := by
    have htr : N.trace = (8:ℂ) := by
      rw [show N=1-s.D from rfl,Matrix.trace_sub,idempotent_trace_rank s.idem,
        (ranks s h0 h1).2.2]
      norm_num [Matrix.trace_one,Index,WindowIndex]
    exact_mod_cast (idempotent_trace_rank ni).symm.trans htr
  have nn : N≠0 := by intro h; simp [h] at nr
  have nm : N ∈ actualSectorAlgebra V :=
    (actualSectorAlgebra V).sub_mem (actualSectorAlgebra V).one_mem (support_mem s h0 h1)
  have hz (p : Face) : N * faceD V p = 0 ∧ faceD V p * N = 0 := by
    obtain ⟨hl,hr⟩ := defect_supported (represents_of_split s) p.val.1 p.val.2
    simp only [N,faceD,Matrix.mul_sub,Matrix.sub_mul,one_mul,mul_one,hl,hr,sub_self,and_self]
  have ha : ∀ X ∈ actualSectorAlgebra V, ScalarAction N X :=
    scalar_closed h0 h1 ns (fun p => ⟨0,by rw [(hz p).2,zero_smul],by rw [(hz p).1,zero_smul]⟩)
  have hm := scalar_minimal nm ns ni nn ha
  refine ⟨N,nr,by rw [show N=1-s.D from rfl,sub_sub_cancel]; exact represents_of_split s,
    ha,?_⟩
  intro T
  constructor
  · rintro ⟨ht,ht0⟩
    obtain ⟨p,hp⟩ := some_face V h0
    obtain ⟨r,hr,he⟩ := adjoint_product s h0 h1 p hp
    have htD : s.D * T = 0 := by
      apply (smul_right_injective _ hr)
      change r • (s.D * T) = r • (0:EndM)
      rw [smul_zero,← Matrix.smul_mul,← he,Matrix.mul_assoc,
        ← (ht.1.central _ (faceD_mem V p)).eq,ht0,Matrix.mul_zero]
    by_contra hn
    have hh := distinctMinimalCentralSectors_mul_zero hm ht (Ne.symm hn)
    rw [show N=1-s.D from rfl,Matrix.sub_mul,htD,one_mul,sub_zero] at hh
    exact ht.1.nonzero hh
  · rintro rfl
    exact ⟨hm,fun p => (hz p).1⟩



end
end ParentDerivedGeneral

