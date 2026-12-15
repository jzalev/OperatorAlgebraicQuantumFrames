module
public import PartVCarrierBranches
public import ChallengeIV.Spectral
@[expose] public section

/-! V.2(v)--(vi): weights of the actual four-child comparison and the
complete spectral source decomposition. Source projectors are obtained
from the spectral theorem, including repeated eigenvalues and zero.
No diagonality or commutation of the source state is an input. -/
namespace PartV2TraceCoherence
open BoundaryV2 ChallengeIV PartVCarrierHistory PartVActualCarrierAdvance
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSectionVars false

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

theorem positive_trace_iff_nonzero (R : Operator κ) (hR : R.PosSemidef) :
    0<R.trace ↔ R≠0 := by
  have hn : 0≤R.trace := by
    exact Finset.sum_nonneg (fun i _ => hR.diag_nonneg (i:=i))
  have he : R.trace≠0 ↔ R≠0 := not_congr hR.trace_eq_zero_iff
  constructor
  · intro h hzero
    have ht : R.trace=0 := hR.trace_eq_zero_iff.mpr hzero
    rw [ht] at h
    exact (lt_irrefl 0) h
  · intro h
    exact lt_of_le_of_ne hn (Ne.symm (he.mpr h))

theorem child_trace (R : Operator (Fin 4 × (σ × κ)))
    (V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) :
    (adjointAction (liftCarrier (σ:=σ) (V:Operator κ)) (recordBlock R μ μ)).trace =
      (recordBlock R μ μ).trace :=
  trace_adjointAction (liftCarrier_unitary V).1

theorem diagonal_block_trace (R : Operator (Fin 4 × (σ × κ))) :
    (∑ μ : Fin 4, (recordBlock R μ μ).trace)=R.trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, recordBlock,
    Matrix.submatrix_apply]

theorem four_child_weight (R : Operator (Fin 4 × (σ × κ)))
    (V : Fin 4 → Matrix.unitaryGroup κ ℂ) :
    (∑ μ : Fin 4,
      (adjointAction (liftCarrier (σ:=σ) (V μ:Operator κ)) (recordBlock R μ μ)).trace)
      = R.trace := by
  simp only [child_trace]
  exact diagonal_block_trace R

theorem actual_four_child_weight (W : WindowUnitaryFamily)
    (k d L : ℕ) (r : Word k) (j : Word d)
    (R : Operator (Fin 4 × (Word L × (Index × Index)))) :
    (∑ μ : Fin 4,
      (adjointAction
        (liftCarrier (σ:=Word L) (nextComparison W k d r j μ:EndM))
        (recordBlock R μ μ)).trace)=R.trace :=
  four_child_weight R _

def spectralValues {X : Operator κ} (hX : X.IsHermitian) : Finset ℝ :=
  Finset.univ.image hX.eigenvalues

theorem diagonal_spectral_complete (values : κ → ℝ) :
    (∑ s ∈ Finset.univ.image values, diagonalSpectralProjector values s)=1 := by
  ext i j
  by_cases hij : i=j
  · subst j
    have hi : values i ∈ Finset.univ.image values :=
      Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    simp only [diagonalSpectralProjector, Matrix.sum_apply,
      Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [Finset.sum_eq_single (values i)]
    · simp
    · intro s _ hs
      exact ite_eq_right (Ne.symm hs)
    · exact fun h => False.elim (h hi)
  · simp [diagonalSpectralProjector, Matrix.sum_apply, hij]

theorem spectral_complete {X : Operator κ} (hX : X.IsHermitian) :
    (∑ s ∈ spectralValues hX, hermitianSpectralProjector hX s)=1 := by
  simp only [hermitianSpectralProjector, ← Matrix.sum_mul, ← Matrix.mul_sum,
    spectralValues, diagonal_spectral_complete, mul_one]
  exact (Unitary.mem_iff.mp hX.eigenvectorUnitary.property).2

theorem spectral_product {X : Operator κ} (hX : X.IsHermitian) (s t : ℝ) :
    hermitianSpectralProjector hX s * hermitianSpectralProjector hX t =
      if s=t then hermitianSpectralProjector hX s else 0 := by
  have hu : (hX.eigenvectorUnitary:Operator κ)ᴴ *
      (hX.eigenvectorUnitary:Operator κ)=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using
      (Unitary.mem_iff.mp hX.eigenvectorUnitary.property).1
  have hd : diagonalSpectralProjector hX.eigenvalues s *
      diagonalSpectralProjector hX.eigenvalues t =
      if s=t then diagonalSpectralProjector hX.eigenvalues s else 0 := by
    rw [diagonalSpectralProjector, diagonalSpectralProjector,
      Matrix.diagonal_mul_diagonal]
    by_cases hst : s=t
    · subst t
      simp only [ite_true]
      ext i j
      by_cases hij : i=j
      · subst j; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> simp
      · simp [hij]
    · rw [ite_eq_right hst]
      ext i j
      by_cases hij : i=j
      · subst j
        by_cases hi : hX.eigenvalues i=s
        · simp [hi,hst]
        · simp [hi]
      · simp [hij]
  unfold hermitianSpectralProjector
  calc
    _ = (hX.eigenvectorUnitary:Operator κ) *
        diagonalSpectralProjector hX.eigenvalues s *
        ((hX.eigenvectorUnitary:Operator κ)ᴴ *
          (hX.eigenvectorUnitary:Operator κ)) *
        diagonalSpectralProjector hX.eigenvalues t *
        (hX.eigenvectorUnitary:Operator κ)ᴴ := by noncomm_ring
    _ = (hX.eigenvectorUnitary:Operator κ) *
        (diagonalSpectralProjector hX.eigenvalues s *
          diagonalSpectralProjector hX.eigenvalues t) *
        (hX.eigenvectorUnitary:Operator κ)ᴴ := by
          rw [hu]; simp only [mul_one, Matrix.mul_assoc]
    _ = _ := by rw [hd]; split_ifs <;> simp

theorem lifted_spectral_complete {X : Operator κ} (hX : X.IsHermitian) :
    (∑ s ∈ spectralValues hX,
      liftCarrier (σ:=σ) (hermitianSpectralProjector hX s))=1 := by
  have he : (∑ s ∈ spectralValues hX,
      liftCarrier (σ:=σ) (hermitianSpectralProjector hX s)) =
      (1:Operator σ) ⊗ₖ (∑ s ∈ spectralValues hX, hermitianSpectralProjector hX s) := by
    ext ⟨i,a⟩ ⟨j,b⟩
    simp [liftCarrier, Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]
  rw [he,spectral_complete,Matrix.one_kronecker_one]

theorem source_cross_terms {X : Operator κ} (hX : X.IsHermitian)
    (R : Operator (σ × κ)) :
    R = ∑ s ∈ spectralValues hX, ∑ t ∈ spectralValues hX,
      liftCarrier (σ:=σ) (hermitianSpectralProjector hX s) * R *
        liftCarrier (σ:=σ) (hermitianSpectralProjector hX t) := by
  simp only [← Matrix.mul_sum, ← Matrix.sum_mul, lifted_spectral_complete,
    mul_one, one_mul]

theorem incident_source_cross_terms {X : Operator κ} (hX : X.IsHermitian)
    (R : Operator (Fin 4 × (σ × κ))) (V : Matrix.unitaryGroup κ ℂ)
    (μ : Fin 4) (P : Operator (σ × κ)) :
    P * adjointAction (liftCarrier (σ:=σ) (V:Operator κ)) (recordBlock R μ μ) * P =
      ∑ s ∈ spectralValues hX, ∑ t ∈ spectralValues hX,
        P * adjointAction (liftCarrier (σ:=σ) (V:Operator κ))
          (liftCarrier (σ:=σ) (hermitianSpectralProjector hX s) *
            recordBlock R μ μ *
            liftCarrier (σ:=σ) (hermitianSpectralProjector hX t)) * P := by
  have h := congrArg
    (fun T : Operator (σ × κ) =>
      P * adjointAction (liftCarrier (σ:=σ) (V:Operator κ)) T * P)
    (source_cross_terms hX (recordBlock R μ μ))
  simpa only [adjointAction, Matrix.mul_sum, Matrix.sum_mul] using h

theorem spectral_diagonal_iff {X : Operator κ} (hX : X.IsHermitian)
    (R : Operator κ) :
    R = (∑ s ∈ spectralValues hX,
      hermitianSpectralProjector hX s * R * hermitianSpectralProjector hX s) ↔
      ∀ s ∈ spectralValues hX, ∀ t ∈ spectralValues hX, s≠t →
        hermitianSpectralProjector hX s * R * hermitianSpectralProjector hX t=0 := by
  constructor
  · intro h s _ t _ hst
    have he := congrArg
      (fun T : Operator κ => hermitianSpectralProjector hX s * T *
        hermitianSpectralProjector hX t) h
    rw [he]
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro u _
    have hgroup : hermitianSpectralProjector hX s *
        (hermitianSpectralProjector hX u * R * hermitianSpectralProjector hX u) *
        hermitianSpectralProjector hX t =
        (hermitianSpectralProjector hX s * hermitianSpectralProjector hX u) * R *
        (hermitianSpectralProjector hX u * hermitianSpectralProjector hX t) := by
      simp only [Matrix.mul_assoc]
    rw [hgroup,spectral_product,spectral_product]
    by_cases hsu : s=u
    · subst u
      simp only [ite_true,ite_eq_right hst,mul_zero]
    · simp only [ite_eq_right hsu,zero_mul]
  · intro h
    have he : R = ∑ s ∈ spectralValues hX, ∑ t ∈ spectralValues hX,
        hermitianSpectralProjector hX s * R * hermitianSpectralProjector hX t := by
      simp only [← Matrix.mul_sum,← Matrix.sum_mul,spectral_complete,mul_one,one_mul]
    calc
      R = _ := he
      _ = _ := by
        apply Finset.sum_congr rfl
        intro s hs
        exact Finset.sum_eq_single s
          (by intro t ht hts; exact h s hs t ht (Ne.symm hts))
          (by intro hn; exact False.elim (hn hs))








end
end PartV2TraceCoherence
