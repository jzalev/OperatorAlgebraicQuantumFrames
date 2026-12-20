module
public import CompanionChallenges.CosmologicalConstant.LambdaKProof
@[expose] public section

/-!
# A finite history clock for the actual prefix increments

For the equal-amplitude system-clock vector of Boette and Rossignoli,
Eq. (1) of arXiv:1806.00956, the clock marginal has entries
<v_s | v_r> / N. Here N = K+1. Only the marginal is needed.
The system vectors used below are the Solution's historyInnovation.
They are orthogonal increments of ONE path. The equal amplitudes refer
to the clock slots, with no distribution imposed on the 4^K paths.
This calculation does not identify operator matrix units with qubits.
-/

namespace LambdaK
open PalomarChallenge
open scoped Matrix InnerProductSpace ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev ClockMatrix (K : ℕ) := Matrix (Fin (K+1)) (Fin (K+1)) ℂ

def flatClock (K : ℕ) : ClockMatrix K :=
  ((K:ℂ)+1)⁻¹ • (1 : ClockMatrix K)

def clockMarginal {K : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : Fin (K+1) → H) : ClockMatrix K :=
  Matrix.of fun r s => ((K:ℂ)+1)⁻¹ * ⟪v s, v r⟫_ℂ

private theorem size_nonzero (K : ℕ) : (K:ℂ)+1 ≠ 0 := by
  exact_mod_cast (Nat.succ_ne_zero K)

theorem flat_iff_orthonormal {K : ℕ} {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (v : Fin (K+1) → H) :
    clockMarginal v = flatClock K ↔ Orthonormal ℂ v := by
  rw [orthonormal_iff_ite]
  have hn := inv_ne_zero (size_nonzero K)
  constructor
  · intro h i j
    have he := congrArg (fun A : ClockMatrix K => A j i) h
    simp only [clockMarginal, Matrix.of_apply, flatClock, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply] at he
    simpa only [eq_comm (a := j) (b := i)] using (mul_left_cancel₀ hn he)
  · intro h
    ext r s
    simp only [clockMarginal, Matrix.of_apply, flatClock, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, h s r, eq_comm (a := s) (b := r)]

/-- The actual solution increments saturate the clock's Schmidt rank. -/
theorem prefix_clock (K : ℕ) (j : Word K) :
    clockMarginal (historyInnovation K j) = flatClock K :=
  (flat_iff_orthonormal _).mpr (historyInnovation_orthonormal K j)

theorem clock_normalized (K : ℕ) : (flatClock K).trace = 1 := by
  rw [flatClock, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul,
    Nat.cast_add, Nat.cast_one, inv_mul_cancel₀ (size_nonzero K)]

theorem flat_purity (K : ℕ) :
    (flatClock K * flatClock K).trace = ((K:ℂ)+1)⁻¹ := by
  nth_rw 1 [flatClock]
  rw [smul_mul_assoc, one_mul, Matrix.trace_smul, clock_normalized, smul_eq_mul, mul_one]

/-- Exact agreement with the independent common-projection trace test. -/
theorem history_clock_coefficient (K : ℕ) (j : Word K) :
    let ρ := clockMarginal (historyInnovation K j)
    ρ.trace = 1 ∧ ((ρ * ρ).trace.re)^2 = Lambda K := by
  dsimp only
  rw [prefix_clock, clock_normalized, flat_purity, lambda_value]
  have hc : ((K:ℂ)+1)⁻¹ = (((K:ℝ)+1)⁻¹ : ℝ) := by simp
  rw [hc, Complex.ofReal_re, inv_pow, one_div]
  exact ⟨rfl,rfl⟩

/-- For a Hermitian trace-one matrix the excess purity is a squared norm. -/
theorem purity_difference {K : ℕ} (ρ : ClockMatrix K)
    (hh : ρᴴ = ρ) (ht : ρ.trace = 1) :
    ((ρ - flatClock K)ᴴ * (ρ - flatClock K)).trace =
      (ρ * ρ).trace - ((K:ℂ)+1)⁻¹ := by
  have hf : (flatClock K)ᴴ = flatClock K := by simp [flatClock]
  have hx : (flatClock K * ρ).trace = ((K:ℂ)+1)⁻¹ := by
    rw [flatClock, smul_mul_assoc, one_mul, Matrix.trace_smul, ht, smul_eq_mul, mul_one]
  have hy : (ρ * flatClock K).trace = ((K:ℂ)+1)⁻¹ := by
    rw [Matrix.trace_mul_comm, hx]
  rw [Matrix.conjTranspose_sub, hh, hf, sub_mul, mul_sub, mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, hx, hy, flat_purity]
  ring

theorem minimum_purity {K : ℕ} (ρ : ClockMatrix K)
    (hh : ρᴴ = ρ) (ht : ρ.trace = 1) :
    ((K:ℂ)+1)⁻¹ ≤ (ρ * ρ).trace ∧
    ((ρ * ρ).trace = ((K:ℂ)+1)⁻¹ ↔ ρ = flatClock K) := by
  constructor
  · rw [← sub_nonneg, ← purity_difference ρ hh ht]
    exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  · rw [← sub_eq_zero, ← purity_difference ρ hh ht,
      Matrix.trace_conjTranspose_mul_self_eq_zero_iff, sub_eq_zero]

/-- Comparing the dimensions at successive depths introduces a new
row and a new column, whose common diagonal entry is counted once. -/
theorem ordered_pair_growth (K : ℕ) (j : Word K) (μ : Fin 4) :
    Module.finrank ℂ (retained (K+1) (j,μ)) =
      Module.finrank ℂ (retained K j) + (2*K+3) := by
  rw [(dimensions (K+1) (j,μ)).2, (dimensions K j).2]
  ring

#print axioms flat_iff_orthonormal
#print axioms prefix_clock
#print axioms clock_normalized
#print axioms flat_purity
#print axioms history_clock_coefficient
#print axioms purity_difference
#print axioms minimum_purity
#print axioms ordered_pair_growth
end
end LambdaK
end
