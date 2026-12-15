module
public import ChallengeIV.IV0
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open BoundaryV2
open scoped Matrix Kronecker
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
private theorem adjointAction_product (U A B : Operator ι) (hU : IsMatrixUnitary U) :
    adjointAction U (A * B) = adjointAction U A * adjointAction U B := by
  simp only [adjointAction, mul_assoc]
  rw [← mul_assoc Uᴴ U, hU.1, one_mul]

omit [Fintype ι] [DecidableEq ι] in
private theorem exists_nonzero_matrix_entry (A : Operator ι) (hA : A ≠ 0) :
    ∃ i j, A i j ≠ 0 := by
  by_contra! h
  apply hA
  ext i j
  simpa using h i j

omit [DecidableEq ι] in
/-- A nonzero rectangular corner projection determines its two factors.
Idempotence removes the scalar ambiguity of a tensor factorization. -/
theorem rectangularProjection_eq_iff (L₁ R₁ L₂ R₂ : Operator ι)
    (hL₁ : L₁ * L₁ = L₁) (hL₂ : L₂ * L₂ = L₂) (hL : L₁ ≠ 0) (hR : R₁ ≠ 0) :
    twoSided L₁ R₁ = twoSided L₂ R₂ ↔ L₁ = L₂ ∧ R₁ = R₂ := by
  constructor
  · intro h
    obtain ⟨i, j, hij⟩ := exists_nonzero_matrix_entry R₁ hR
    obtain ⟨a, b, hab⟩ := exists_nonzero_matrix_entry L₁ hL
    have entry (i j a b : ι) : L₁ a b * R₁ i j = L₂ a b * R₂ i j := by
      simpa only [twoSided, Matrix.kroneckerMap_apply, Matrix.transpose_apply] using
        congrArg (fun M : Superoperator ι => M (a, j) (b, i)) h
    let z := R₂ i j / R₁ i j
    have hscale : L₁ = z • L₂ := by
      ext u v
      change L₁ u v = (R₂ i j / R₁ i j) * L₂ u v
      rw [mul_comm, ← mul_div_assoc]
      exact (eq_div_iff hij).2 (entry i j u v)
    have hz : z ≠ 0 := by
      intro hz
      apply hL
      rw [hscale, hz, zero_smul]
    have hentry₂ : L₂ a b ≠ 0 := by
      intro hzero
      apply hab
      simp [hscale, hzero]
    have hscaled : z • L₂ = (z * z) • L₂ := by
      calc
        z • L₂ = L₁ := hscale.symm
        _ = L₁ * L₁ := hL₁.symm
        _ = (z * z) • L₂ := by
          rw [hscale, Matrix.smul_mul, Matrix.mul_smul, hL₂, smul_smul]
    have hz₁ : z = 1 := by
      have hh : z * L₂ a b = (z * z) * L₂ a b :=
        congrArg (fun M : Operator ι => M a b) hscaled
      have hzz : z * 1 = z * z := by
        simpa only [mul_one] using mul_right_cancel₀ hentry₂ hh
      exact (mul_left_cancel₀ hz hzz).symm
    have hL₁₂ : L₁ = L₂ := by simpa only [hz₁, one_smul] using hscale
    refine ⟨hL₁₂, ?_⟩
    ext u v
    have hentry := entry u v a b
    rw [← hL₁₂] at hentry
    exact mul_left_cancel₀ hab hentry
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The rectangular sector projection intertwines the represented hop
exactly when the same window carries both its left and right projectors. -/
theorem rectangularProjection_intertwines_iff (U Lminus Rminus Lplus Rplus : Operator ι)
    (hU : IsMatrixUnitary U) (hLminus : Lminus * Lminus = Lminus)
    (hLplus : Lplus * Lplus = Lplus) (hL : Lminus ≠ 0) (hR : Rminus ≠ 0) :
    twoSided Lplus Rplus * barredUnitary U = barredUnitary U * twoSided Lminus Rminus ↔
      adjointAction U Lminus = Lplus ∧ adjointAction U Rminus = Rplus := by
  have hbar := barredUnitary_unitary hU
  have hmove :
      adjointAction (barredUnitary U) (twoSided Lminus Rminus) =
        twoSided (adjointAction U Lminus) (adjointAction U Rminus) := by
    rw [adjointAction, barredUnitary_adjoint]
    simp only [barredUnitary, twoSided_mul, Matrix.conjTranspose_conjTranspose,
      adjointAction, mul_assoc]
  have hprojector : adjointAction U Lminus * adjointAction U Lminus =
      adjointAction U Lminus := by rw [← adjointAction_product _ _ _ hU, hLminus]
  have hnonzero (P : Operator ι) (hP : P ≠ 0) : adjointAction U P ≠ 0 := by
    intro h
    apply hP
    have hh := congrArg (adjointAction Uᴴ) h
    rw [adjointAction_comp, hU.1] at hh
    simpa [adjointAction] using hh
  have hiff := rectangularProjection_eq_iff (adjointAction U Lminus)
    (adjointAction U Rminus) Lplus Rplus hprojector hLplus
    (hnonzero Lminus hL) (hnonzero Rminus hR)
  rw [← hiff, ← hmove]
  constructor
  · intro h
    rw [adjointAction, ← h, mul_assoc, hbar.2, mul_one]
  · intro h
    rw [← h, adjointAction, mul_assoc, hbar.1, mul_one]


end
end ChallengeIV
