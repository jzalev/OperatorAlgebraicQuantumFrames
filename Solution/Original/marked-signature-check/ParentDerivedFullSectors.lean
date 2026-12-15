module
public import ParentDerivedFullWords
public import ParentDerivedVacuum
@[expose] public section

/-!
Outcome of the finite test on the full generated algebra. No inference from
the dimension of the defect hull alone is made.
-/
namespace ParentDerivedFullSectors
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedFullWords ParentDerivedGeneral
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000

theorem full_central_iff {V : U4} (h : actualSectorAlgebra V = ⊤) (P : EndM) :
    IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ↔ P = 1 := by
  have aux {Q : EndM} (hc : IsCentralSectorProjection (actualSectorAlgebra V) Q) :
      Q = 1 := by
    have he : Q ∈ Subalgebra.center ℂ EndM := by
      apply Subalgebra.mem_center_iff.mpr
      exact fun X => (hc.central X (by rw [h]; exact Set.mem_univ _)).symm.eq
    obtain ⟨z,hz⟩ := (Algebra.IsCentral.mem_center_iff (K:=ℂ)).mp he
    have hq : Q = z • (1:EndM) := by simpa [Algebra.algebraMap_eq_smul_one] using hz
    have hm : z • Q = Q := by
      calc
        z • Q = Q * (z • (1 : EndM)) := by simp
        _ = Q := by rw [← hq,hc.idempotent]
    have hz1 := smul_left_injective ℂ hc.nonzero (hm.trans (one_smul ℂ Q).symm)
    rwa [hz1,one_smul] at hq
  constructor
  · exact fun hp => aux hp.1
  · rintro rfl
    exact ⟨⟨one_mem _,Matrix.conjTranspose_one,mul_one _,one_ne_zero,
      fun T _ => Commute.one_left T⟩,fun Q hc _ => aux hc⟩

theorem dimension : (1 : EndM).rank = 16 := by
  have he := idempotent_trace_rank (show (1:EndM)*1=1 by simp)
  have ht : (1:EndM).trace = 16 := by norm_num [Matrix.trace_one, Index, WindowIndex]
  exact_mod_cast he.symm.trans ht

theorem full_nonzero {V : U4} (h : actualSectorAlgebra V = ⊤) : hull V ≠ ⊥ := by
  intro hz
  let a : Index × Index := ((0,0),(0,0))
  let b : Index × Index := ((0,0),(0,1))
  have hm : T a b ∈ actualSectorAlgebra V := by rw [h]; exact Set.mem_univ _
  obtain ⟨z,hz⟩ := (ParentDerivedVacuum.scalar_algebra V hz (T a b)).mp hm
  have hh := congrArg (fun X : EndM => X a b) hz
  norm_num [T,a,b,Matrix.one_apply] at hh

theorem full_implies_full_hull {V : U4} (h : actualSectorAlgebra V = ⊤) : hull V = ⊤ := by
  by_contra h1
  rcases proper_dichotomy V (full_nonzero h) h1 with ⟨_,P,hp,he⟩|⟨_,P,Q,hp,_,_,_,he⟩
  · have hm := (full_central_iff h P).mp ((he P).mpr rfl).1
    rw [hm,dimension] at hp
    contradiction
  · have hm := (full_central_iff h P).mp ((he P).mpr (Or.inl rfl)).1
    rw [hm,dimension] at hp
    contradiction

theorem full_sector {V : U4} (h : actualSectorAlgebra V = ⊤) (P : EndM) :
    Active V P ↔ P = 1 := by
  constructor
  · exact fun hP => (full_central_iff h P).mp hP.1
  · rintro rfl
    obtain ⟨p,hp⟩ := some_face V (full_nonzero h)
    exact ⟨(full_central_iff h 1).mpr rfl,p,by rwa [one_mul]⟩

theorem test_outcome (V : U4) (h : words V onWindow 1 15 = ⊤) :
    hull V = ⊤ ∧ actualSectorAlgebra V = ⊤ ∧
    (∀ P, Active V P ↔ P = 1) ∧ (1 : EndM).rank = 16 := by
  have hb := (full_test V).mp h
  exact ⟨full_implies_full_hull hb,hb,full_sector hb,dimension⟩



end
end ParentDerivedFullSectors

