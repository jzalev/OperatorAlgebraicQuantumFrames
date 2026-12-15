module
public import PartV6CompletedLocalMomentum
@[expose] public section

/-!
Evaluate, rather than merely characterize, the finite positive-root
response. The formula uses the full eigenspaces of the actual quadratics.
The zero/zero block is zero, including repeated zero mass levels.
No independent mass exchange or conservation equation is supplied.
-/
namespace PartV6MassRootEvaluation
open BoundaryV2 ChallengeIV PartVInteractionBalance PartVMomentumSpectralApplication
open PartV6LocalInertiaBranches PartV6CompletedLocalMomentum PartVMomentumSourceMatch
open PartV2TraceCoherence
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} [Fintype κ] [DecidableEq κ]

theorem positive_root_divided_difference (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    (((Real.sqrt b+Real.sqrt a:ℝ):ℂ)⁻¹)*((b:ℂ)-(a:ℂ))=
      (Real.sqrt b:ℂ)-(Real.sqrt a:ℂ) := by
  by_cases hz : Real.sqrt b+Real.sqrt a=0
  · have hsa : Real.sqrt a=0 := by nlinarith [Real.sqrt_nonneg a,Real.sqrt_nonneg b]
    have hsb : Real.sqrt b=0 := by nlinarith [Real.sqrt_nonneg a,Real.sqrt_nonneg b]
    simp [hsa,hsb]
  · have hn : ((Real.sqrt b+Real.sqrt a:ℝ):ℂ)≠0 := by exact_mod_cast hz
    have hs : ((Real.sqrt b+Real.sqrt a:ℝ):ℂ)*
        ((Real.sqrt b:ℂ)-(Real.sqrt a:ℂ))=(b:ℂ)-(a:ℂ) := by
      exact_mod_cast (show (Real.sqrt b+Real.sqrt a)*(Real.sqrt b-Real.sqrt a)=b-a by
        nlinarith [Real.sq_sqrt ha,Real.sq_sqrt hb])
    rw [← hs,← mul_assoc,inv_mul_cancel₀ hn,one_mul]

theorem root_weighted (A : Operator κ) (hA : A.PosSemidef) :
    weighted (resolution hA.isHermitian) (fun a => (Real.sqrt a.val:ℂ))=
      spectralRestMomentum A hA := by
  rw [spectralRestMomentum_eq_sum]
  exact Finset.sum_coe_sort (spectralValues hA.isHermitian)
    (fun a => (Real.sqrt a:ℂ) • hermitianSpectralProjector hA.isHermitian a)

theorem spectral_level_nonnegative (A : Operator κ) (hA : A.PosSemidef)
    (a : Level hA.isHermitian) : 0≤a.val := by
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp a.property
  rw [← hi]
  exact hA.eigenvalues_nonneg i

theorem quadratic_difference_block (A B : Operator κ) (hA : A.IsHermitian)
    (hB : B.IsHermitian) (a : Level hA) (b : Level hB) :
    (resolution hB).proj b*(B-A)*(resolution hA).proj a=
      ((b.val:ℂ)-(a.val:ℂ)) • ((resolution hB).proj b*(resolution hA).proj a) := by
  have he := weighted_defect_block (resolution hA) (resolution hB) (1:Operator κ)
    (fun a => (a.val:ℂ)) (fun b => (b.val:ℂ)) b a
  simpa only [actual_spectral_weights,Matrix.mul_one,Matrix.one_mul,block] using he

theorem root_difference_block (A B : Operator κ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) (a : Level hA.isHermitian) (b : Level hB.isHermitian) :
    (resolution hB.isHermitian).proj b*
        (spectralRestMomentum B hB-spectralRestMomentum A hA)*
          (resolution hA.isHermitian).proj a=
      (((Real.sqrt b.val+Real.sqrt a.val:ℝ):ℂ)⁻¹) •
        ((resolution hB.isHermitian).proj b*(B-A)*(resolution hA.isHermitian).proj a) := by
  have he := weighted_defect_block (resolution hA.isHermitian)
    (resolution hB.isHermitian) (1:Operator κ)
    (fun a => (Real.sqrt a.val:ℂ)) (fun b => (Real.sqrt b.val:ℂ)) b a
  rw [root_weighted A hA,root_weighted B hB] at he
  simp only [Matrix.mul_one,Matrix.one_mul,block] at he
  rw [he,quadratic_difference_block,smul_smul,
    positive_root_divided_difference a.val b.val
      (spectral_level_nonnegative A hA a) (spectral_level_nonnegative B hB b)]

theorem root_difference_evaluation (A B : Operator κ) (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    spectralRestMomentum B hB-spectralRestMomentum A hA=
      ∑ b : Level hB.isHermitian,∑ a : Level hA.isHermitian,
        (((Real.sqrt b.val+Real.sqrt a.val:ℝ):ℂ)⁻¹) •
          ((resolution hB.isHermitian).proj b*(B-A)*(resolution hA.isHermitian).proj a) := by
  conv_lhs => rw [← reconstruct_operator (resolution hA.isHermitian)
    (resolution hB.isHermitian) rfl rfl
      (spectralRestMomentum B hB-spectralRestMomentum A hA)]
  simp only [root_difference_block]

/-- The local finite root response is evaluated from the commutator of
the completed parent's quadratic, not a separately prescribed new mass. -/
theorem completed_local_root_evaluation (V : U4) (P : EndM) (mu : Fin 4) :
    branchRest V P mu-actualRest V P=
      ∑ b : Level (branchQuadratic_positive V P mu).isHermitian,
      ∑ a : Level (spatialQuadratic_pos V P).isHermitian,
        (((Real.sqrt b.val+Real.sqrt a.val:ℝ):ℂ)⁻¹) •
          ((resolution (branchQuadratic_positive V P mu).isHermitian).proj b*
            (spatialPauliEmbeddingᴴ*(windowBranch mu)ᴴ*
              (quadraticDefectMatrix (selectedSamples V P)*windowBranch mu-
                windowBranch mu*quadraticDefectMatrix (selectedSamples V P))*
                  spatialPauliEmbedding)*
            (resolution (spatialQuadratic_pos V P).isHermitian).proj a) := by
  change spectralRestMomentum _ _-spectralRestMomentum _ _=_
  rw [root_difference_evaluation,completed_quadratic_commutator]








end
end PartV6MassRootEvaluation
