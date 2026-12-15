module
public import ChallengeIV.IV3Spectral
public import ChallengeIV.IV2Sectors
@[expose] public section

namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open BoundaryV2
open scoped Matrix BigOperators ComplexOrder
local instance : DecidableEq ℝ := Classical.decEq _

/-- Repeated eigenvalues are grouped; the zero eigenvalue is retained. -/
def fullSpectralResolution {A : M} (hA : A.IsHermitian) :
    ProjectionResolution (Finset.univ.image hA.eigenvalues) Index where
  proj x := hermitianSpectralProjector hA x.val
  support := 1
  selfadjoint x := hermitianSpectralProjector_selfadjoint hA x.val
  orthogonal x y := by
    by_cases h : x=y
    · subst y
      simpa using hermitianSpectralProjector_idempotent hA x.val
    · rw [ite_eq_right h]
      exact hermitianSpectralProjector_orthogonal hA (fun he => h (Subtype.ext he))
  sum_eq := by
    rw [Finset.sum_coe_sort]
    have h := hermitianSpectralProjector_weighted_sum hA (fun _ => (1 : ℂ))
    have hU : (hA.eigenvectorUnitary : M)*(hA.eigenvectorUnitary : M)ᴴ=1 :=
      Unitary.coe_mul_star_self _
    simp only [one_smul,adjointAction] at h
    have hd : (Matrix.diagonal (fun _ : Index => (1 : ℂ))) = 1 := by
      ext i j
      simp [Matrix.diagonal_apply,Matrix.one_apply]
    rw [hd,Matrix.mul_one,hU] at h
    exact h

theorem derived_joint_resolution {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∑ i, ∑ n, cornerProjection (fullSpectralResolution hA) (fullSpectralResolution hB) i n) =
      (1 : EndM) := by
  rw [cornerProjection_sum]
  simp [fullSpectralResolution,twoSided]

theorem idempotent_trace_rank {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Operator ι} (hP : P*P=P) : Matrix.trace P=(P.rank : ℂ) := by
  have hi : IsIdempotentElem (Matrix.toLin' P) := by
    change Matrix.toLin' P * Matrix.toLin' P = Matrix.toLin' P
    apply LinearMap.ext
    intro x
    change P *ᵥ (P *ᵥ x)=P *ᵥ x
    simpa [Matrix.mulVec_mulVec] using congrArg (fun A : Operator ι => A *ᵥ x) hP
  have ht := (LinearMap.IsIdempotentElem.isProj_range _ hi).trace
  rw [Matrix.trace_toLin'_eq,Matrix.toLin'_apply'] at ht
  exact ht

theorem joint_corner_rank {L R : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] (PL : ProjectionResolution L Index)
    (PR : ProjectionResolution R Index) (i : L) (n : R) :
    (cornerProjection PL PR i n).rank = (PL.proj i).rank*(PR.proj n).rank := by
  have hi := idempotent_trace_rank (by simpa using cornerProjection_product PL PR i i n n)
  have hL := idempotent_trace_rank (by simpa using PL.orthogonal i i)
  have hR := idempotent_trace_rank (by simpa using PR.orthogonal n n)
  rw [cornerProjection,twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,hL,hR] at hi
  exact_mod_cast hi.symm

end
end ChallengeIV
