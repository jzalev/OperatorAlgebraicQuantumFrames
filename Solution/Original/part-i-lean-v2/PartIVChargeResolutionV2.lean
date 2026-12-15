module
public import PartIVHyperchargeV2
@[expose] public section

/-! A Hermitian generator of the common neutral action resolves a
retained sector by its actual spectral projectors. -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem commute_diagonalSpectralProjector
    (P : Operator ι) (d : ι → ℝ) (h : Commute P (diagonalEigenvalueMatrix d)) (q : ℝ) :
    Commute P (diagonalSpectralProjector d q) := by
  change P * diagonalSpectralProjector d q = diagonalSpectralProjector d q * P
  ext i j
  simp only [diagonalSpectralProjector, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hd : d i = d j
  · rw [hd, mul_comm]
  · have he := congrArg (fun A : Operator ι => A i j) h.eq
    change (P * Matrix.diagonal (fun n => (d n : ℂ))) i j =
      (Matrix.diagonal (fun n => (d n : ℂ)) * P) i j at he
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
    have hprod : P i j * ((d j : ℂ) - (d i : ℂ)) = 0 := by
      rw [mul_sub, he, mul_comm (d i : ℂ), sub_self]
    have hf : (d j : ℂ) - (d i : ℂ) ≠ 0 :=
      sub_ne_zero.mpr fun hji => hd (Complex.ofReal_injective hji).symm
    simp [(mul_eq_zero.mp hprod).resolve_right hf]

theorem commute_hermitianChargeProjector {Y P : Operator ι} (hY : Y.IsHermitian)
    (h : Commute P Y) (q : ℝ) :
    Commute P (hermitianSpectralProjector hY q) := by
  let F := Unitary.conjStarAlgAut ℂ (Operator ι) hY.eigenvectorUnitary
  have hF : F (diagonalEigenvalueMatrix hY.eigenvalues) = Y := hY.spectral_theorem.symm
  have hP : Commute (F.symm P) (diagonalEigenvalueMatrix hY.eigenvalues) := by
    apply F.injective
    change F (F.symm P * diagonalEigenvalueMatrix hY.eigenvalues) =
      F (diagonalEigenvalueMatrix hY.eigenvalues * F.symm P)
    rw [map_mul, map_mul, F.apply_symm_apply, hF]
    exact h.eq
  have hC := (commute_diagonalSpectralProjector (F.symm P) _ hP q).map F
  change Commute (F (F.symm P)) (F (diagonalSpectralProjector hY.eigenvalues q)) at hC
  rw [F.apply_symm_apply] at hC
  exact hC

private theorem hermitianChargeProjectors_orthogonal
    {Y : Operator ι} (hY : Y.IsHermitian) {q r : ℝ} (hne : q ≠ r) :
    hermitianSpectralProjector hY q * hermitianSpectralProjector hY r = 0 := by
  let F := Unitary.conjStarAlgAut ℂ (Operator ι) hY.eigenvectorUnitary
  change F (diagonalSpectralProjector hY.eigenvalues q) *
    F (diagonalSpectralProjector hY.eigenvalues r) = 0
  have hzero : diagonalSpectralProjector hY.eigenvalues q *
      diagonalSpectralProjector hY.eigenvalues r = 0 := by
    simp only [diagonalSpectralProjector, Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_zero]
    apply congrArg Matrix.diagonal
    funext i
    by_cases hq : hY.eigenvalues i = q
    · simp [hq, hne]
    · simp [hq]
  rw [← map_mul, hzero, map_zero]

/-- Taking the common charge within the original sector preserves its
whole range. The nonzero projections are mutually orthogonal and each
has the displayed central eigenvalue. -/
theorem sectorChargeResolution {Y P : Operator ι} (hY : Y.IsHermitian)
    (hPstar : Pᴴ = P) (hP : P * P = P) (hPY : Commute P Y) :
    let Q (q : ℝ) := P * hermitianSpectralProjector hY q
    (∑ q ∈ Finset.univ.image hY.eigenvalues, Q q) = P ∧
      (∀ q, (Q q)ᴴ = Q q ∧ Q q * Q q = Q q ∧ Y * Q q = (q : ℂ) • Q q) ∧
      ∀ q r, q ≠ r → Q q * Q r = 0 := by
  intro Q
  let R (q : ℝ) := hermitianSpectralProjector hY q
  have hcomm (q : ℝ) : Commute P (R q) := commute_hermitianChargeProjector hY hPY q
  have hsum : (∑ q ∈ Finset.univ.image hY.eigenvalues, R q) = 1 := by
    have hU : (hY.eigenvectorUnitary : Operator ι) * (hY.eigenvectorUnitary : Operator ι)ᴴ = 1 :=
      Unitary.coe_mul_star_self hY.eigenvectorUnitary
    simpa [R, Matrix.diagonal_one', adjointAction, hU] using
      hermitianSpectralProjector_weighted_sum hY (fun _ => (1 : ℂ))
  have hadd (q : ℝ) : Y * R q = (q : ℂ) • R q := by
    have hYR : Commute Y (R q) := commute_hermitianChargeProjector hY (Commute.refl Y) q
    calc
      _ = (Y * R q) * R q := by rw [mul_assoc, hermitianSpectralProjector_idempotent hY q]
      _ = (R q * Y) * R q := by rw [hYR.eq]
      _ = _ := hermitianSpectralProjector_sandwich hY q
  refine ⟨?_, ?_, ?_⟩
  · change (∑ q ∈ Finset.univ.image hY.eigenvalues, P * R q) = P
    rw [← Finset.mul_sum, hsum, mul_one]
  · intro q
    change (P * R q)ᴴ = P * R q ∧
      (P * R q) * (P * R q) = P * R q ∧ Y * (P * R q) = (q : ℂ) • (P * R q)
    refine ⟨?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, hermitianSpectralProjector_selfadjoint hY q,
        hPstar, (hcomm q).eq]
    · calc
        _ = P * (R q * P) * R q := by simp only [mul_assoc]
        _ = (P * P) * (R q * R q) := by rw [← (hcomm q).eq]; simp only [mul_assoc]
        _ = _ := by rw [hP, hermitianSpectralProjector_idempotent hY q]
    · rw [← mul_assoc, ← hPY.eq, mul_assoc, hadd q, Matrix.mul_smul]
  · intro q r hne
    change (P * R q) * (P * R r) = 0
    calc
      _ = P * (R q * P) * R r := by simp only [mul_assoc]
      _ = (P * P) * (R q * R r) := by rw [← (hcomm q).eq]; simp only [mul_assoc]
      _ = 0 := by rw [hermitianChargeProjectors_orthogonal hY hne, mul_zero]

/-- A recorded operator preserving both the retained sector and the common
charge also preserves each charge-resolved sector. -/
theorem sectorChargeProjector_commutes {Y P A : Operator ι} (hY : Y.IsHermitian)
    (hAP : Commute A P) (hAY : Commute A Y) (q : ℝ) :
    Commute A (P * hermitianSpectralProjector hY q) :=
  hAP.mul_right (commute_hermitianChargeProjector hY hAY q)

/-- Two commuting generators refine the same retained sector by the ordered
pair of eigenvalues. Repeating the refinement records more central directions. -/
theorem sectorJointChargeResolution {Y Z P : Operator ι} (hY : Y.IsHermitian) (hZ : Z.IsHermitian)
    (hPstar : Pᴴ = P) (hP : P * P = P) (hPY : Commute P Y) (hPZ : Commute P Z)
    (hYZ : Commute Y Z) :
    let Q (q : ℝ) := P * hermitianSpectralProjector hY q
    let R (q r : ℝ) := Q q * hermitianSpectralProjector hZ r
    (∑ q ∈ Finset.univ.image hY.eigenvalues, ∑ r ∈ Finset.univ.image hZ.eigenvalues, R q r) = P ∧
      (∀ q r, (R q r)ᴴ = R q r ∧ R q r * R q r = R q r ∧
        Y * R q r = (q : ℂ) • R q r ∧ Z * R q r = (r : ℂ) • R q r) ∧
      ∀ q r q' r', (q, r) ≠ (q', r') → R q r * R q' r' = 0 := by
  intro Q R
  have hQ := sectorChargeResolution hY hPstar hP hPY
  have hR (q : ℝ) := sectorChargeResolution hZ (hQ.2.1 q).1 (hQ.2.1 q).2.1
    (sectorChargeProjector_commutes hY hPZ.symm hYZ.symm q).symm
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ = ∑ q ∈ Finset.univ.image hY.eigenvalues, Q q := by
        exact Finset.sum_congr rfl (fun q _ => (hR q).1)
      _ = P := hQ.1
  · intro q r
    obtain ⟨hstar, hsquare, hZeq⟩ := (hR q).2.1 r
    refine ⟨hstar, hsquare, ?_, hZeq⟩
    change Y * (Q q * hermitianSpectralProjector hZ r) = (q : ℂ) • _
    rw [← mul_assoc, show Y * Q q = (q : ℂ) • Q q from (hQ.2.1 q).2.2, Matrix.smul_mul]
  · intro q r q' r' hne
    by_cases hq : q = q'
    · subst q'
      exact (hR q).2.2 r r' (fun he => hne (by rw [he]))
    · have hc := commute_hermitianChargeProjector hZ
        (sectorChargeProjector_commutes hY hPZ.symm hYZ.symm q').symm r
      change Commute (Q q') (hermitianSpectralProjector hZ r) at hc
      change (Q q * hermitianSpectralProjector hZ r) *
        (Q q' * hermitianSpectralProjector hZ r') = 0
      calc
        _ = Q q * (hermitianSpectralProjector hZ r * Q q') *
          hermitianSpectralProjector hZ r' := by simp only [mul_assoc]
        _ = (Q q * Q q') * (hermitianSpectralProjector hZ r *
          hermitianSpectralProjector hZ r') := by rw [← hc.eq]; simp only [mul_assoc]
        _ = 0 := by rw [show Q q * Q q' = 0 from hQ.2.2 q q' hq, zero_mul]






end
end BoundaryV2
