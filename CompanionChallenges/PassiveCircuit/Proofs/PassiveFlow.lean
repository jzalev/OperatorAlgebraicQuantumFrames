module
public import Solution.JointBase
@[expose] public section

/-!
# Passive history comparison at a common grade

Uses D020, D035 and D037 of the challenge without choosing new frames.
The initial corner of the history flag is the zero extension of the root.
The transported corners are orthogonal history increments. They are distinct
in definition from the D032 Pauli words of the shell. Each operator below
acts in the common grade, with both off-diagonal indices retained.
-/

namespace PalomarChallenge.PassiveFlow
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

variable (K : ℕ) (j : Word K)

/-- D020 telescopes through the actual comparisons supplied by G009. -/
theorem telescope (n : ℕ) (hn : n ≤ K) :
    cumulativeFlow K j n = historyFrame K j n := by
  induction n with
  | zero => exact (Classical.choose_spec (history_frames K j)).1.symm
  | succ n ih =>
    have h : n ≤ K := by omega
    have hu : (historyFrame K j n)ᴴ * historyFrame K j n = 1 :=
      ((Classical.choose_spec (history_frames K j)).2 n h).1.1
    rw [cumulativeFlow, branchFlow, ih h, Matrix.mul_assoc, hu, Matrix.mul_one]

theorem transport (n : ℕ) (hn : n ≤ K) :
    IsMatrixUnitary (cumulativeFlow K j n) ∧
    adjointAction (cumulativeFlow K j n) (historyCorner K j 0) = historyCorner K j n := by
  rw [telescope K j n hn]
  exact (Classical.choose_spec (history_frames K j)).2 n hn

/-- The innovation test has the same value after pulling the observable back. -/
theorem pullback (n : ℕ) (hn : n ≤ K) (A : Superoperator (FrameIndex K)) :
    Matrix.trace (historyCorner K j n * A) =
      Matrix.trace (historyCorner K j 0 * adjointAction (cumulativeFlow K j n)ᴴ A) := by
  rw [← (transport K j n hn).2, adjointAction, adjointAction,
    Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (cumulativeFlow K j n)]
  simp only [Matrix.mul_assoc]

theorem full_flag : piFlag K j K = piHistory K j := by
  have h : {X | ∃ r : Fin (K+1), r.val ≤ K ∧ X = historyGenerator K j r} =
      Set.range (historyGenerator K j) := by
    ext X
    constructor
    · rintro ⟨r,_,e⟩
      exact ⟨r,e.symm⟩
    · rintro ⟨r,rfl⟩
      exact ⟨r,by omega,rfl⟩
  rw [piFlag,historyFlag,h,historyGenerator_span]
  rfl

theorem sum_corners :
    piHistory K j = ∑ n : Fin (K+1), historyCorner K j n.val := by
  have h : flagIndices K K = Finset.univ := by
    ext i
    simp [flagIndices, Nat.le_of_lt_succ i.isLt]
  rw [← full_flag, piFlag_eq_sum K j K le_rfl, h]
  apply Finset.sum_congr rfl
  intro n _
  exact (historyCorner_eq_innovation K j n.val (by omega)).symm

theorem sum_flow :
    piHistory K j = ∑ n : Fin (K+1),
      adjointAction (cumulativeFlow K j n.val) (historyCorner K j 0) := by
  rw [sum_corners]
  exact Finset.sum_congr rfl fun n _ => (transport K j n.val (by omega)).2.symm

/-- Unnormalized trace over the retained history, without any density assumption. -/
theorem history_trace (A : Superoperator (FrameIndex K)) :
    Matrix.trace (piHistory K j * A) = ∑ n : Fin (K+1),
      Matrix.trace (historyCorner K j 0 * adjointAction (cumulativeFlow K j n.val)ᴴ A) := by
  rw [sum_corners, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun n _ => pullback K j n.val (by omega) A

/-- This identity keeps the two different history indices for every block. -/
theorem history_blocks (A : Superoperator (FrameIndex K)) :
    piHistory K j * A * piHistory K j =
      ∑ r : Fin (K+1), ∑ s : Fin (K+1),
        let U := cumulativeFlow K j r.val
        let V := cumulativeFlow K j s.val
        let P := historyCorner K j 0
        U * (P * (Uᴴ * A * V) * P) * Vᴴ := by
  rw [sum_flow, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  simp only [adjointAction, Matrix.mul_assoc]

private theorem dot_innovation (m n : Fin (K+1)) :
    star (historyInnovation K j m) ⬝ᵥ historyInnovation K j n =
    if m = n then (1 : ℂ) else 0 := by
  have h := (orthonormal_iff_ite.mp (historyInnovation_orthonormal K j)) m n
  rw [← h]
  simp only [PiLp.inner_apply,RCLike.inner_apply,dotProduct]
  apply Finset.sum_congr rfl
  intro p _
  rw [mul_comm,starRingEnd_apply]
  rfl

theorem orthogonal (m n : Fin (K+1)) :
    historyCorner K j m.val * historyCorner K j n.val =
      if m = n then historyCorner K j n.val else 0 := by
  rw [historyCorner_eq_innovation K j m.val (by omega),
      historyCorner_eq_innovation K j n.val (by omega)]
  change innovationCorner K j m * innovationCorner K j n =
    if m = n then innovationCorner K j n else 0
  rw [innovationCorner, innovationCorner, Matrix.vecMulVec_mul_vecMulVec, dot_innovation]
  by_cases h : m = n
  · subst n
    simp
  · simp [h]

theorem rank_one (n : Fin (K+1)) : (historyCorner K j n.val).rank = 1 := by
  rw [historyCorner_eq_innovation K j n.val (by omega)]
  change (innovationCorner K j n).rank = 1
  have hle : (innovationCorner K j n).rank ≤ 1 :=
    Matrix.rank_vecMulVec_le (historyInnovation K j n) (star (historyInnovation K j n))
  have htr : Matrix.trace (innovationCorner K j n) = 1 := by
    simpa [innovationCorner, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply,
      dotProduct, mul_comm] using dot_innovation K j n n
  have hpos : (innovationCorner K j n).rank ≠ 0 := by
    intro hz
    have h0 := Module.finrank_zero_iff.mp hz
    have hmap : (innovationCorner K j n).mulVecLin = 0 := by
      apply LinearMap.range_eq_bot.mp
      exact Submodule.subsingleton_iff_eq_bot.mp h0
    have hm : innovationCorner K j n = 0 := by
      apply Matrix.toLin'.injective
      simpa only [map_zero, Matrix.toLin'_apply'] using hmap
    simp [hm] at htr
  omega

/-- Each innovation lies in the retained support. -/
theorem supported (n : Fin (K+1)) :
    piHistory K j * historyCorner K j n.val = historyCorner K j n.val ∧
    historyCorner K j n.val * piHistory K j = historyCorner K j n.val := by
  rw [sum_corners, Finset.sum_mul, Finset.mul_sum]
  simp only [orthogonal]
  simp

/-- Two operators agree on the retained history exactly when their passive
two-index restrictions to the initial corner agree. This keeps all cross
terms without attributing a separate preparation to any history position. -/
theorem compression_iff (A B : Superoperator (FrameIndex K)) :
    piHistory K j * A * piHistory K j = piHistory K j * B * piHistory K j ↔
      ∀ r s : Fin (K+1),
        let U := cumulativeFlow K j r.val
        let V := cumulativeFlow K j s.val
        let P := historyCorner K j 0
        P * (Uᴴ * A * V) * P = P * (Uᴴ * B * V) * P := by
  constructor
  · intro h r s
    let U := cumulativeFlow K j r.val
    let V := cumulativeFlow K j s.val
    let P := historyCorner K j 0
    have hu : Uᴴ * U = 1 := (transport K j r.val (by omega)).1.1
    have hv : Vᴴ * V = 1 := (transport K j s.val (by omega)).1.1
    have hs : historyCorner K j r.val * A * historyCorner K j s.val =
              historyCorner K j r.val * B * historyCorner K j s.val := by
      have red (X : Superoperator (FrameIndex K)) :
          historyCorner K j r.val * (piHistory K j * X * piHistory K j) *
              historyCorner K j s.val =
            historyCorner K j r.val * X * historyCorner K j s.val := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (supported K j r).2,
          Matrix.mul_assoc _ (piHistory K j), (supported K j s).1]
      rw [← red A, h, red B]
    rw [← (transport K j r.val (by omega)).2, ← (transport K j s.val (by omega)).2] at hs
    have move (X : Superoperator (FrameIndex K)) :
        Uᴴ * (adjointAction U P * X * adjointAction V P) * V =
            P * (Uᴴ * X * V) * P := by
      calc
        _ = (Uᴴ * U) * P * (Uᴴ * X * V) * P * (Vᴴ * V) := by
          simp only [adjointAction, Matrix.mul_assoc]
        _ = _ := by rw [hu, hv, Matrix.one_mul, Matrix.mul_one]
    change P * (Uᴴ * A * V) * P = P * (Uᴴ * B * V) * P
    rw [← move A, ← move B]
    exact congrArg (fun Y => Uᴴ * Y * V) hs
  · intro h
    rw [history_blocks, history_blocks]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    dsimp only
    rw [h r s]

#print axioms compression_iff
#print axioms history_blocks
#print axioms history_trace
#print axioms rank_one

end
end PalomarChallenge.PassiveFlow
