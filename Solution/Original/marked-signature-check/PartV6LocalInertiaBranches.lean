module
public import PartV6RecordedMomentum
@[expose] public section

/-!
The local frame's four outgoing spatial compressions use ONE completed
parent quadratic. The spatial complement is that of the selected Pauli
line, not that of a freely chosen next parent. This is the local spectral
construction needed before its momentum can enter event balance.

This does not infer conservation of signed vector momenta from equality
of quadratic traces, and does not equate intrinsic branch labels with
the temporal event direction in different conditional snapshots.
-/
namespace PartV6LocalInertiaBranches
open BoundaryV2 ChallengeIV PartVPropagation PartVMomentumSourceMatch
open PartV6SpectralEventCurrent PartVClosedQuadraticTransport
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem spatialPauliEmbedding_range :
    spatialPauliEmbedding*spatialPauliEmbeddingᴴ = (1:M)-pauliLine 0 := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<2)).ne'
  have hsqrt_sq : (Real.sqrt 2 : ℂ)^2=2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0:ℝ)≤2))
  ext ⟨i,j⟩ ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [spatialPauliEmbedding,spatialPauli,pauliLine,rawOuter,vec,pauli,
      Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_succ,
      Matrix.vecMulVec_apply,Real.sq_sqrt] <;>
    field_simp <;> simp [hsqrt_sq] <;> norm_num

def branchSpatial (mu : Fin 4) : Matrix Index (Fin 3) ℂ :=
  windowBranch mu*spatialPauliEmbedding

theorem branchSpatial_gram (mu : Fin 4) : (branchSpatial mu)ᴴ*branchSpatial mu=1 := by
  simp only [branchSpatial,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (windowBranch mu)ᴴ (windowBranch mu),
    (windowBranch_unitary mu).1,Matrix.one_mul,spatialPauliEmbedding_isometry]

theorem branchSpatial_range (mu : Fin 4) :
    branchSpatial mu*(branchSpatial mu)ᴴ=(1:M)-pauliLine mu := by
  have hz : pauliProductLabel mu 0=mu := by fin_cases mu <;> rfl
  have hline : windowBranch mu*pauliLine 0*(windowBranch mu)ᴴ=pauliLine mu := by
    simpa only [adjointAction,hz] using line_receiving mu 0
  calc
    _ = windowBranch mu*(spatialPauliEmbedding*spatialPauliEmbeddingᴴ)*
        (windowBranch mu)ᴴ := by simp only [branchSpatial,Matrix.conjTranspose_mul,
          Matrix.mul_assoc]
    _ = _ := by
      rw [spatialPauliEmbedding_range,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,
        (windowBranch_unitary mu).2,hline]

theorem branchSpatial_temporal_orthogonal (mu : Fin 4) :
    pauliLine mu*branchSpatial mu=0 := by
  have hi := pauliLine_product mu mu
  simp only [ite_true] at hi
  have he : pauliLine mu*(branchSpatial mu*(branchSpatial mu)ᴴ)=0 := by
    rw [branchSpatial_range,Matrix.mul_sub,Matrix.mul_one,hi,sub_self]
  have hh := congrArg (fun X => X*branchSpatial mu) he
  simpa only [Matrix.mul_assoc,branchSpatial_gram,Matrix.mul_one,Matrix.zero_mul] using hh

/-- All four matrices are computed from the same actual projected samples. -/
def branchQuadratic (V : U4) (P : EndM) (mu : Fin 4) : Operator (Fin 3) :=
  (branchSpatial mu)ᴴ*quadraticDefectMatrix (selectedSamples V P)*branchSpatial mu

theorem branchQuadratic_positive (V : U4) (P : EndM) (mu : Fin 4) :
    (branchQuadratic V P mu).PosSemidef :=
  (quadraticDefectMatrix_posSemidef _).conjTranspose_mul_mul_same _

def branchRest (V : U4) (P : EndM) (mu : Fin 4) : Operator (Fin 3) :=
  spectralRestMomentum (branchQuadratic V P mu) (branchQuadratic_positive V P mu)

theorem branchRest_square (V : U4) (P : EndM) (mu : Fin 4) :
    branchRest V P mu*branchRest V P mu=branchQuadratic V P mu :=
  spectralRestMomentum_sq _ _

theorem branchRest_spectral (V : U4) (P : EndM) (mu : Fin 4) :
    branchRest V P mu =
      ∑ lam ∈ Finset.univ.image (branchQuadratic_positive V P mu).isHermitian.eigenvalues,
        (Real.sqrt lam:ℂ) •
          hermitianSpectralProjector (branchQuadratic_positive V P mu).isHermitian lam :=
  spectralRestMomentum_eq_sum _ _

theorem temporal_branch_quadratic (V : U4) (P : EndM) :
    branchQuadratic V P 0=spatialQuadratic V P := by
  have hzero : windowBranch 0=(1:M) := by simp [windowBranch,leftAction,twoSided,pauli]
  simp only [branchQuadratic,branchSpatial,hzero,Matrix.one_mul]
  rfl

private theorem rest_congr (A B : Operator (Fin 3))
    (hA : A.PosSemidef) (hB : B.PosSemidef) (heq : A=B) :
    spectralRestMomentum A hA=spectralRestMomentum B hB := by
  subst B
  rfl

theorem temporal_branch_rest (V : U4) (P : EndM) : branchRest V P 0=actualRest V P :=
  rest_congr _ _ _ _ (temporal_branch_quadratic V P)

/-- Re-expressing ALL completed samples in the selected child's basis
gives exactly this compression. There is no next-parent input. -/
theorem receiving_samples_quadratic (V : U4) (P : EndM) (mu : Fin 4) :
    spatialPauliEmbeddingᴴ *
      quadraticDefectMatrix (fun s => (windowBranch mu)ᴴ*selectedSamples V P s*
        windowBranch mu) * spatialPauliEmbedding = branchQuadratic V P mu := by
  have hk : ((windowBranch mu)ᴴ)ᴴ*(windowBranch mu)ᴴ=1 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using (windowBranch_unitary mu).2
  have hq := quadratic_transport (windowBranch mu)ᴴ hk (selectedSamples V P)
  simp only [Matrix.conjTranspose_conjTranspose] at hq
  rw [hq]
  simp only [branchQuadratic,branchSpatial,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Exact finite root equation; no differentiability at a zero level or
choice of sign for a square root is assumed. -/
theorem branchRest_finite_equation (V : U4) (P : EndM) (mu : Fin 4) :
    branchRest V P mu*(branchRest V P mu-actualRest V P) +
      (branchRest V P mu-actualRest V P)*actualRest V P =
        branchQuadratic V P mu-spatialQuadratic V P := by
  calc
    _ = branchRest V P mu*branchRest V P mu-actualRest V P*actualRest V P := by
      noncomm_ring
    _ = _ := by rw [branchRest_square,actualRest_square]












end
end PartV6LocalInertiaBranches
