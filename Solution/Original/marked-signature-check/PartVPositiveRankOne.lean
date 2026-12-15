module
public import PartV3PureSource
@[expose] public section

/-! The pure-source criterion applies to every positive rank-one operator,
not only to an operator supplied in outer-product form. The factor below
is derived from its spectrum; no state normalization is performed. -/
namespace PartVPositiveRankOne
open BoundaryV2 PartV3PureSource PartVPositiveTensor
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

theorem positive_rank_one_factor (R : Operator σ) (hR : R.PosSemidef)
    (hr : R.rank=1) :
    ∃ w : σ → ℂ, R=Matrix.vecMulVec w (star w) := by
  classical
  have hc : Fintype.card {i : σ // hR.isHermitian.eigenvalues i≠0}=1 := by
    rw [← hR.isHermitian.rank_eq_card_non_zero_eigs,hr]
  obtain ⟨i,hi⟩ := Fintype.card_eq_one_iff.mp hc
  let U : Operator σ := hR.isHermitian.eigenvectorUnitary
  let w : σ → ℂ := fun a => U a i * (Real.sqrt (hR.isHermitian.eigenvalues i):ℂ)
  refine ⟨w,?_⟩
  have hz : ∀ j : σ, j≠i → hR.isHermitian.eigenvalues j=0 := by
    intro j hj
    by_contra hn
    exact hj (congrArg Subtype.val (hi ⟨j,hn⟩))
  have hs : (Real.sqrt (hR.isHermitian.eigenvalues i):ℂ)^2=
      (hR.isHermitian.eigenvalues i:ℂ) := by
    exact_mod_cast Real.sq_sqrt (hR.eigenvalues_nonneg i)
  have hspec : R=U*(Matrix.diagonal fun j => (hR.isHermitian.eigenvalues j:ℂ))*Uᴴ :=
    hR.isHermitian.spectral_theorem
  rw [hspec]
  ext a b
  have hsum : (∑ x : σ,U a x*(hR.isHermitian.eigenvalues x:ℂ)*star (U b x))=
      U a i*(hR.isHermitian.eigenvalues i:ℂ)*star (U b i) := by
    apply Finset.sum_eq_single (i:σ)
    · intro j _ hj
      simp [hz j hj]
    · simp
  calc
    _ = ∑ x : σ,U a x*(hR.isHermitian.eigenvalues x:ℂ)*star (U b x) := by
      simp [Matrix.mul_apply,Matrix.diagonal_apply,Matrix.conjTranspose_apply]
    _ = U a i*(hR.isHermitian.eigenvalues i:ℂ)*star (U b i) := hsum
    _ = _ := by
      change _ = w a * star (w b)
      dsimp only [w]
      simp only [map_mul,Complex.star_def,Complex.conj_ofReal]
      rw [← hs]
      ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem positive_rank_one_outer (R : Operator (ι × ι))
    (hR : R.PosSemidef) (hr : R.rank=1) :
    ∃ A : Operator ι, A≠0 ∧ R=rawOuter A A := by
  obtain ⟨w,hw⟩ := positive_rank_one_factor R hR hr
  let A : Operator ι := fun i j => w (i,j)
  have he : R=rawOuter A A := hw
  refine ⟨A,?_,he⟩
  intro ha
  have h0 : R=0 := by
    rw [he,ha]
    ext a b
    simp [rawOuter,vec,Matrix.vecMulVec_apply]
  rw [h0,Matrix.rank_zero] at hr
  omega

theorem positive_rank_one_entanglement (R : Operator (ι × ι))
    (hR : R.PosSemidef) (hr : R.rank=1) :
    (Separable R ↔ (leftMarginal R).rank=1) ∧
    (¬ Separable R ↔ 1<(leftMarginal R).rank) ∧
    (PartVLocalRecord.marginal R).rank=(leftMarginal R).rank := by
  obtain ⟨A,hA,rfl⟩ := positive_rank_one_outer R hR hr
  exact nonzero_pure_criteria A hA




end
end PartVPositiveRankOne
