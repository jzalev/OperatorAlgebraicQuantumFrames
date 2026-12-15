module
public import ParentDerivedGeneral
@[expose] public section

namespace ParentDerivedVacuum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open ChallengeIV BoundaryV2 ActualJointSpectrum
open scoped Matrix BigOperators

theorem all_defects_zero (V : U4) (h : hull V = ⊥) (a b : Fin 4) :
    defect V a b = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  obtain ⟨X,rfl⟩ := rowVec.surjective x
  have hm : act (defect V a b) X ∈ hull V :=
    defectSeed_le_completeDefectBimodule _ (Submodule.subset_span ⟨(a,b),X,rfl⟩)
  rw [h,Submodule.mem_bot] at hm
  change rowVec (act (defect V a b) X) = 0 *ᵥ rowVec X
  rw [hm,map_zero,Matrix.zero_mulVec]

theorem scalar_algebra (V : U4) (h : hull V = ⊥) (T : EndM) :
    T ∈ actualSectorAlgebra V ↔ ∃ z : ℂ, T = z • (1 : EndM) := by
  constructor
  · intro ht
    refine StarAlgebra.adjoin_induction (p := fun T _ => ∃ z : ℂ, T = z • (1 : EndM))
      ?_ ?_ ?_ ?_ ?_ ht
    · rintro _ (⟨p,q,x,y,rfl⟩ | ⟨p,rfl⟩)
      · have htop : hull V ≠ ⊤ := by rw [h]; exact bot_ne_top
        unfold spectralCorner
        rcases ParentDerivedGeneral.proper_projector V htop p x with hp|hp <;>
          rcases ParentDerivedGeneral.proper_projector V htop q y with hq|hq
        · exact ⟨0,by simp [hp,hq,twoSided]⟩
        · exact ⟨0,by simp [hp,hq,twoSided]⟩
        · exact ⟨0,by simp [hp,hq,twoSided]⟩
        · exact ⟨1,by simp [hp,hq,twoSided]⟩
      · have hd := all_defects_zero V h p.val.1 p.val.2
        unfold defect at hd
        exact ⟨1,by simpa only [one_smul] using sub_eq_zero.mp hd⟩
    · intro z
      exact ⟨z,Algebra.algebraMap_eq_smul_one z⟩
    · rintro X Y _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
      exact ⟨z+w,(add_smul _ _ _).symm⟩
    · rintro X Y _ _ ⟨z,rfl⟩ ⟨w,rfl⟩
      exact ⟨w*z,by simp [smul_smul]⟩
    · rintro X _ ⟨z,rfl⟩
      exact ⟨star z,by simp⟩
  · rintro ⟨z,rfl⟩
    exact (actualSectorAlgebra V).smul_mem (actualSectorAlgebra V).one_mem z

theorem only_central_sector (V : U4) (h : hull V = ⊥) (P : EndM)
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) : P = 1 := by
  obtain ⟨z,hz⟩ := (scalar_algebra V h P).mp hp.1.mem
  have he : z • P = P := by
    calc
      z • P = P * (z • (1 : EndM)) := by simp
      _ = P := by rw [← hz,hp.1.idempotent]
  have hone : z = 1 := smul_left_injective ℂ hp.1.nonzero
    (he.trans (one_smul ℂ P).symm)
  simpa only [hone,one_smul] using hz

theorem no_retained_sector (V : U4) (h : hull V = ⊥) :
    ¬ ∃ P : EndM, IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧
      ∃ p : Face, P * defect V p.val.1 p.val.2 ≠ 0 := by
  rintro ⟨P,_,p,hp⟩
  exact hp (by rw [all_defects_zero V h,Matrix.mul_zero])





end
end ParentDerivedVacuum
