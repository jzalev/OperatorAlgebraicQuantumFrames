module
public import Solution.GramRecovery
@[expose] public section

/-!
# Two different operators on the same recovered plane

On the arc, the six D052 signatures group the temporal Pauli line with
one other line. The two possible signs of the resulting spectral splitting
both preserve the temporal line. Neither satisfies the zero-compression
hypothesis in S.IV.4(ix)(b). On the same window the already defined Pauli
left action of the recovered partner exchanges the two lines. These are
different operators, even though the plane is the same.
-/

namespace PalomarChallenge.Part9Draft.PairedPlanes
open Part8Draft ArcFamily GramRecovery
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

/-- The sign taking value +1 on the plane and −1 on its complement. -/
def planeSign (B : WindowOperator) : WindowOperator := B - (1 - B)

theorem temporal_nonzero : pauliLine 0 ≠ 0 := by
  intro h
  have h0 : markedPauliCoordinates (pauliLine 0) = Matrix.single 0 0 (1 : ℂ) :=
    BoundaryV2.boundaryInPauliCoordinates_pauliLine 0
  rw [h, map_zero] at h0
  have he := congrArg (fun A : BoundaryV2.BoundaryMatrix => A 0 0) h0
  norm_num [Matrix.single_apply] at he

/-- The arc face quadratics have the recovered plane and its complement
as their two projections, with distinct scalar levels. -/
theorem face_split (p : Arc) (k : ℕ) (j : Word k) :
    let B := plane (parent p) k j
    low p < high p ∧
    rightGram (parent p) k j 1 2 =
      (low p : ℂ) • (1 : WindowOperator) + (r p : ℂ)^2 • B ∧
    rightGram (parent p) k j 0 3 =
      (low p : ℂ) • (1 : WindowOperator) + (r p : ℂ)^2 • (1 - B) := by
  dsimp only
  rw [plane_recovered]
  exact ⟨distinct_levels p, xy_resolution p k j, tz_resolution p k j⟩

theorem spectral_compression (p : Arc) (k : ℕ) (j : Word k) :
    let P := pauliLine 0
    let Z := planeSign (plane (parent p) k j)
    P * Z * P = P ∧ P * Z * P ≠ 0 ∧
    P * (-Z) * P = -P ∧ P * (-Z) * P ≠ 0 := by
  dsimp only
  have h : pauliLine 0 * planeSign (plane (parent p) k j) * pauliLine 0 = pauliLine 0 := by
    rw [plane_recovered, planeSign, plusProjection]
    simp [mul_sub, mul_add, pauliLine_product]
  rw [h, mul_neg, neg_mul, h]
  exact ⟨rfl,temporal_nonzero,rfl,neg_ne_zero.mpr temporal_nonzero⟩

theorem spectral_pair_fails (p : Arc) (k : ℕ) (j : Word k) :
    let P := pauliLine 0
    let B := plane (parent p) k j
    let Z := planeSign B
    P + Z * P * Z ≠ B ∧ P + (-Z) * P * (-Z) ≠ B := by
  dsimp only
  have h : pauliLine 0 + planeSign (plane (parent p) k j) * pauliLine 0 *
      planeSign (plane (parent p) k j) ≠ plane (parent p) k j := by
    intro he
    have hP := congrArg (fun A : WindowOperator => pauliLine 0 * A) he
    rw [mul_add, ← mul_assoc, ← mul_assoc, (spectral_compression p k j).1] at hP
    rw [plane_recovered, planeSign, plusProjection] at hP
    simp [mul_sub, mul_add, pauliLine_product, temporal_nonzero] at hP
  rw [neg_mul, neg_mul_neg]
  exact ⟨h,h⟩

theorem left_selfadjoint (s : Fin 4) : (windowLeft s)ᴴ = windowLeft s := by
  rw [windowLeft, leftAction, twoSided_adjoint, Matrix.conjTranspose_one]
  rw [show (pauli s)ᴴ = pauli s from BoundaryV2.pauli_selfadjoint s]

theorem left_involutive (s : Fin 4) : windowLeft s * windowLeft s = 1 := by
  simpa only [left_selfadjoint] using (windowLeft_unitary s).1

theorem exchange_temporal (s : Fin 4) :
    windowLeft s * pauliLine s * windowLeft s = pauliLine 0 ∧
    windowLeft s * pauliLine 0 * windowLeft s = pauliLine s := by
  have h : windowLeft s * pauliLine s * windowLeft s = pauliLine 0 := by
    simpa only [adjointAction, left_selfadjoint] using receiving_pauliLine s
  refine ⟨h,?_⟩
  rw [← h, ← mul_assoc, ← mul_assoc, left_involutive, one_mul, mul_assoc, left_involutive, mul_one]

theorem left_zero_compression (s : Fin 4) (hs : s ≠ 0) :
    pauliLine 0 * windowLeft s * pauliLine 0 = 0 := by
  have hs0 : windowLeft s * pauliLine 0 = pauliLine s * windowLeft s := by
    rw [← (exchange_temporal s).2, mul_assoc (windowLeft s * pauliLine 0), left_involutive, mul_one]
  rw [mul_assoc, hs0, ← mul_assoc, pauliLine_product, ite_eq_right (Ne.symm hs), zero_mul]

theorem left_commutes (s : Fin 4) : Commute (windowLeft s) (plusProjection s) := by
  have h : windowLeft s * plusProjection s * windowLeft s = plusProjection s := by
    rw [plusProjection, mul_add, add_mul, (exchange_temporal s).2,
      (exchange_temporal s).1, add_comm]
  change windowLeft s * plusProjection s = plusProjection s * windowLeft s
  calc
    _ = (windowLeft s * plusProjection s * windowLeft s) * windowLeft s := by
      rw [mul_assoc (windowLeft s * plusProjection s), left_involutive, mul_one]
    _ = _ := by rw [h]

/-- Exact vector phases in the ordered Pauli convention. -/
theorem complementary_phases :
    act (windowLeft 3) (pauli 1) = Complex.I • pauli 2 ∧
    act (windowLeft 3) (pauli 2) = (-Complex.I) • pauli 1 := by
  constructor <;> rw [windowLeft_apply] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [pauli, Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, Complex.I_mul_I]

/-- Conjugation erases the phases and exchanges the two complement projections. -/
theorem exchange_complement :
    windowLeft 3 * pauliLine 1 * windowLeft 3 = pauliLine 2 ∧
    windowLeft 3 * pauliLine 2 * windowLeft 3 = pauliLine 1 := by
  have h (i : Fin 4) :
      windowLeft 3 * pauliLine i * windowLeft 3 =
        (2 : ℂ)⁻¹ • rawOuter (act (windowLeft 3) (pauli i)) (act (windowLeft 3) (pauli i)) := by
    rw [pauliLine, Matrix.mul_smul, Matrix.smul_mul]
    have ho : windowLeft 3 * rawOuter (pauli i) (pauli i) * (windowLeft 3)ᴴ =
        rawOuter (act (windowLeft 3) (pauli i)) (act (windowLeft 3) (pauli i)) :=
      BoundaryV2.relative_outer _ _ _ _
    rw [left_selfadjoint] at ho
    rw [ho]
  rw [h 1, h 2, complementary_phases.1, complementary_phases.2, rawOuter_smul, rawOuter_smul]
  norm_num [Complex.star_def, pauliLine, Complex.I_mul_I]

/-- The unique non-temporal line recovered from the independent signatures
already has a Pauli left action on this window. There is no new operator
choice in this prescription. Uniqueness is of the label among the four
Pauli lines, without a uniqueness assertion among arbitrary involutions. -/
theorem recovered_pairing (p : Arc) (k : ℕ) (j : Word k) :
    ∃! s : Fin 4, s ≠ 0 ∧ MatchesTemporal (parent p) k j s ∧
    let J := windowLeft s
    let P := pauliLine 0
    let B := plane (parent p) k j
    Jᴴ = J ∧ J * J = 1 ∧ P * J * P = 0 ∧ P + J * P * J = B ∧ Commute J B ∧
    J * pauliLine 1 * J = pauliLine 2 ∧ J * pauliLine 2 * J = pauliLine 1 := by
  refine ⟨3,⟨by decide,(temporal_profile p k j 3).mpr (Or.inr rfl),?_⟩,?_⟩
  · dsimp only
    rw [plane_recovered, (exchange_temporal 3).2]
    exact ⟨left_selfadjoint 3, left_involutive 3, left_zero_compression 3 (by decide),
      rfl, left_commutes 3, exchange_complement⟩
  · rintro s ⟨hs,hm,_⟩
    exact ((temporal_profile p k j s).mp hm).resolve_left hs

end
end PalomarChallenge.Part9Draft.PairedPlanes
