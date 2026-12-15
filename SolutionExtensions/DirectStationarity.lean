module
public import RectangleTest
@[expose] public section
namespace DirectStationarity
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedActiveResolution RectangleTest
open scoped Matrix BigOperators Classical ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

-- Permutation and sign tests adapted from ChallengeIV.IV4ChargeCenter.
-- The compressed face may be singular, so the commuting matrix is arbitrary.
variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

private def matrixForPermutation (e : Equiv.Perm ι) : Operator ι :=
  fun i j => if e i = j then 1 else 0

omit [Nonempty ι] in
private theorem matrixForPermutation_mul (e f : Equiv.Perm ι) :
    matrixForPermutation e * matrixForPermutation f = matrixForPermutation (e.trans f) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_eq_single (e i)]
  · simp [matrixForPermutation]; rfl
  · intro k h
    simp [matrixForPermutation, Ne.symm h]

omit [Fintype ι] [Nonempty ι] in
private theorem matrixForPermutation_adjoint (e : Equiv.Perm ι) :
    (matrixForPermutation e)ᴴ = matrixForPermutation e.symm := by
  ext i j
  have he : e j = i ↔ e.symm i = j :=
    ⟨fun h => by rw [← h, e.symm_apply_apply], fun h => by rw [← h, e.apply_symm_apply]⟩
  simp [matrixForPermutation, Matrix.conjTranspose_apply, he]

omit [Nonempty ι] in
private def unitaryForPermutation (e : Equiv.Perm ι) : Matrix.unitaryGroup ι ℂ :=
  ⟨matrixForPermutation e, by
    change (matrixForPermutation e)ᴴ * matrixForPermutation e = 1 ∧
      matrixForPermutation e * (matrixForPermutation e)ᴴ = 1
    rw [matrixForPermutation_adjoint, matrixForPermutation_mul, matrixForPermutation_mul,
      Equiv.symm_trans_self, Equiv.self_trans_symm]
    constructor <;> ext i j <;> (simp [matrixForPermutation, Matrix.one_apply]; rfl)⟩

theorem central_scalar (a : Operator ι)
    (h : ∀ U : Matrix.unitaryGroup ι ℂ, a * U.val = U.val * a) :
    ∃ z : ℂ, a = z • (1 : Operator ι) := by
    have hOff (i j : ι) (hij : i ≠ j) : a i j = 0 := by
      let d (k : ι) : ℂ := if k = j then -1 else 1
      let D : Matrix.unitaryGroup ι ℂ := ⟨Matrix.diagonal d, by
        rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
        intro k
        by_cases hk : k = j <;> simp [d, hk, Unitary.mem_iff_star_mul_self]⟩
      have he := congrArg (fun T : Operator ι => T i j) (h D)
      change (a * Matrix.diagonal d) i j = (Matrix.diagonal d * a) i j at he
      rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at he
      simp [d, hij] at he
      linear_combination -he / 2
    have hdiag : a = Matrix.diagonal (fun i => a i i) := by
      ext i j
      by_cases hij : i = j
      · subst j
        simp
      · simp [Matrix.diagonal_apply_ne _ hij, hOff i j hij]
    have hSame (i j : ι) : a i i = a j j := by
      let e : Equiv.Perm ι := Equiv.swap i j
      have he := congrArg (fun T : Operator ι => T i j)
        (h (unitaryForPermutation e))
      change (a * matrixForPermutation e) i j = (matrixForPermutation e * a) i j at he
      rw [hdiag, Matrix.diagonal_mul, Matrix.mul_diagonal] at he
      simpa [matrixForPermutation, e] using he
    let i : ι := Classical.choice (inferInstance : Nonempty ι)
    have hs : a = a i i • (1 : Operator ι) := by
      conv_lhs => rw [hdiag]
      rw [Matrix.smul_one_eq_diagonal]
      exact congrArg Matrix.diagonal (funext fun j => hSame j i)
    exact ⟨_,hs⟩

theorem on_all_columns (A B : Operator (Fin 3))
    (h : ∀ Y : Matrix (Fin 3) (Fin 2) ℂ, A * Y = B * Y) : A = B := by
  ext i j
  have hc := congrArg (fun Z : Matrix (Fin 3) (Fin 2) ℂ => Z i 0)
    (h (Matrix.single j 0 1))
  simpa [Matrix.mul_apply,Matrix.single_apply] using hc

/-- In orthonormal coordinates on a complete rectangle, the compression
of left multiplication by E is left multiplication by Bᴴ E B.
Here B contains the three basis columns of its left support. -/
theorem compress (B : Matrix Index (Fin 3) ℂ) (C : Matrix Index (Fin 2) ℂ)
    (hc : Cᴴ*C=1) (E : M) (Y : Matrix (Fin 3) (Fin 2) ℂ) :
    Bᴴ * (E * (B*Y*Cᴴ)) * C = (Bᴴ*E*B)*Y := by
  simp only [Matrix.mul_assoc, hc, Matrix.mul_one]

/-- Test full left symmetry on a fixed ordered rectangle. For every parent,
one of the two required properties fails. -/
theorem obstruction (V : U4) (P Q : M) (hp : P.rank = 3) (hq : Q.rank = 2)
    (ps : Pᴴ=P) (qs : Qᴴ=Q) (pi : P*P=P) (qi : Q*Q=Q)
    (B : Matrix Index (Fin 3) ℂ) (hb : B*Bᴴ=P) :
    (∃ X : M, act (activeSupport V) (P*X*Q) ≠ P*X*Q) ∨
    (∃ (p : Face) (i : labels V p) (U : Matrix.unitaryGroup (Fin 3) ℂ)
      (Y : Matrix (Fin 3) (Fin 2) ℂ),
      let A := Bᴴ * (res V p).proj i * B
      A * (U.val * Y) ≠ U.val * (A * Y)) := by
  rcases direct_test V P Q hp hq ps qs pi qi with ha | ⟨p,i,_,hni⟩
  · exact Or.inl ha
  right
  refine ⟨p,i,?_⟩
  by_contra! h
  obtain ⟨z,hz⟩ := central_scalar (Bᴴ * (res V p).proj i * B) (by
    intro U
    apply on_all_columns
    intro Y
    simpa only [Matrix.mul_assoc, not_not, ne_eq] using h U Y)
  apply hni
  refine ⟨z,?_⟩
  have hh := congrArg (fun A => B * A * Bᴴ) hz
  rw [← hb]
  simpa only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,
    Matrix.mul_assoc] using hh

end
end DirectStationarity
