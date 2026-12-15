module
public import ChallengeIV.IV1Ordered
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open BoundaryV2
open scoped Matrix BigOperators

theorem fixed_adjoint_iff_scalar (W : M) (hW : IsMatrixUnitary W) :
    (∀ X : M, adjointAction W X=X) ↔
      ∃ z : ℂ, star z*z=1 ∧ W=z • (1 : M) := by
  constructor
  · intro h
    have hc : W ∈ Subalgebra.center ℂ M := by
      apply Subalgebra.mem_center_iff.2
      intro X
      have he := congrArg (fun A : M => A*W) (h X)
      simpa only [adjointAction,Matrix.mul_assoc,hW.1,Matrix.mul_one] using he.symm
    obtain ⟨z,hz⟩ := (Algebra.IsCentral.mem_center_iff (K := ℂ)).1 hc
    have he : W=z • (1 : M) := by
      simpa [Algebra.algebraMap_eq_smul_one] using hz
    refine ⟨z,?_,he⟩
    have hu := congrArg (fun A : M => A (0,0) (0,0)) hW.1
    rw [he] at hu
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] using hu
  · rintro ⟨z,hz,rfl⟩ X
    have hz' : (starRingEnd ℂ) z*z=1 := hz
    simp [adjointAction,Matrix.conjTranspose_smul,smul_smul,hz']

theorem unit_scalar_is_phase (z : ℂ) (hz : star z*z=1) :
    z=Complex.exp ((Complex.arg z : ℂ)*Complex.I) := by
  have hn : ‖z‖=1 := by
    have hs : Complex.normSq z=1 := by
      apply Complex.ofReal_injective
      rw [Complex.normSq_eq_conj_mul_self]
      exact hz
    rw [Complex.normSq_eq_norm_sq] at hs
    nlinarith [norm_nonneg z]
  simpa only [hn,Complex.ofReal_one,one_mul] using
    (Complex.norm_mul_exp_arg_mul_I z).symm

theorem zero_bimodule_iff_scalar_faces (V : U4) :
    completeDefectBimodule (allDefects V)=⊥ ↔
      ∀ p : Face, ∃ z : ℂ, star z*z=1 ∧
        plaquette V p.val.1 p.val.2=z • (1 : M) := by
  constructor
  · intro h p
    apply (fixed_adjoint_iff_scalar _ (plaquette_unitary V p.val.1 p.val.2)).1
    intro X
    have hm : act (defect V p.val.1 p.val.2) X ∈
        completeDefectBimodule (allDefects V) :=
      defectSeed_le_completeDefectBimodule _ (Submodule.subset_span ⟨p.val,X,rfl⟩)
    rw [h,Submodule.mem_bot,defect_apply] at hm
    exact sub_eq_zero.mp hm
  · intro h
    rw [← six_faces_same_bimodule]
    apply le_antisymm
    · apply ternaryHull_minimal
      · apply Submodule.span_le.2
        rintro Y ⟨p,X,rfl⟩
        change act (defect V p.val.1 p.val.2) X ∈ (⊥ : Submodule ℂ M)
        rw [Submodule.mem_bot,defect_apply]
        exact sub_eq_zero.mpr ((fixed_adjoint_iff_scalar _
          (plaquette_unitary V p.val.1 p.val.2)).2 (h p) X)
      · intro X Y Z hX _ _
        rw [Submodule.mem_bot] at hX ⊢
        simp [hX]
    · exact bot_le

theorem zero_bimodule_iff_phase_faces (V : U4) :
    completeDefectBimodule (allDefects V)=⊥ ↔
      ∀ p : Face, ∃ theta : ℝ,
        plaquette V p.val.1 p.val.2=Complex.exp ((theta : ℂ)*Complex.I) • (1 : M) := by
  constructor
  · intro h p
    obtain ⟨z,hz,he⟩ := (zero_bimodule_iff_scalar_faces V).1 h p
    exact ⟨Complex.arg z,by rw [he,← unit_scalar_is_phase z hz]⟩
  · intro h
    apply (zero_bimodule_iff_scalar_faces V).2
    intro p
    obtain ⟨theta,he⟩ := h p
    refine ⟨Complex.exp ((theta : ℂ)*Complex.I),?_,he⟩
    simp [← Complex.exp_conj,← Complex.exp_add]

end
end ChallengeIV
