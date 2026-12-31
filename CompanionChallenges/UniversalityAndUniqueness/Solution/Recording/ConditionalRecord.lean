module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Coupling.JointCriterion
@[expose] public section

namespace PalomarChallenge.Uniqueness.Joint
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000

/-- D033. Every coherent history block lies in the receiving unit corner.
The off-diagonal coefficients retain history coherence. At length zero
the corner is the initial projection of trace one. -/
theorem record_corner (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (η ξ : Word n) :
    omegaBlock V k j n η ξ = (omegaBlock V k j n η ξ).trace • pauliLine 0 := by
  cases n with
  | zero =>
    have ht : Matrix.trace (pauliLine 0) = 1 := MarkedSignatures.trace_line 0
    simp only [omegaBlock,continuation,Matrix.conjTranspose_one,Matrix.one_mul,
      Matrix.mul_one,ht,one_smul]
  | succ n =>
    rw [omegaBlock,continuation_source V hV,continuation_source V hV]
    exact PartVReceivingFrame.historyBlock_scalar
      (PartVHistoryConsistency.rooted (sourceWindowFamily V hV) k (wordSourceEquiv k j))
      n (BoundaryV2.pauliLine 0) (wordSourceEquiv (n+1) η) (wordSourceEquiv (n+1) ξ)

/-- D033–D034. At every root and length the coherent record has rank one.
The nonnegative weights sum to one and adding a final branch preserves
each prefix after summation. Every diagonal block is fixed even at weight
zero. Only a positive-weight label is normalized as a conditional state. -/
theorem conditional_measurement (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) :
    (Omega V k j n).PosSemidef ∧ (Omega V k j n).trace = 1 ∧
    (Omega V k j n).rank = 1 ∧ (∑ η, historyWeight V k j n η) = 1 ∧
    ∀ η : Word n, 0 ≤ historyWeight V k j n η ∧
      (∑ μ : Fin 4, historyWeight V k j (n+1) (η,μ)) = historyWeight V k j n η ∧
      omegaBlock V k j n η η = (historyWeight V k j n η : ℂ) • pauliLine 0 ∧
      (0 < historyWeight V k j n η → conditionalRecord V k j n η = pauliLine 0) := by
  have hp := Omega_positive V hV k j n
  have ht := Omega_trace V hV k j n
  refine ⟨hp,ht,Omega_rank_one V hV k j n,?_,?_⟩
  · have hs : (∑ η : Word n, Matrix.trace (omegaBlock V k j n η η)) = 1 := by
      simpa only [Matrix.trace,Matrix.diag,Omega,Fintype.sum_prod_type] using ht
    simpa only [historyWeight,Complex.re_sum,Complex.one_re] using congrArg Complex.re hs
  intro η
  have hb : 0 ≤ (omegaBlock V k j n η η).trace :=
    (hp.submatrix (fun i => (η,i))).trace_nonneg
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp hb
  have he : (omegaBlock V k j n η η).trace = (historyWeight V k j n η : ℂ) :=
    Complex.ext rfl hi.symm
  have hd := record_corner V hV k j n η η
  rw [he] at hd
  refine ⟨hr,?_,hd,?_⟩
  · have hs : (∑ μ : Fin 4, (omegaBlock V k j (n+1) (η,μ) (η,μ)).trace) =
        (omegaBlock V k j n η η).trace := by
      have app (μ : Fin 4) : wordSourceEquiv (n+1) (η,μ) = (wordSourceEquiv n η,μ) := by
        rw [wordSourceEquiv]; rfl
      have hsuc (μ : Fin 4) := continuation_source V hV k j (n+1) (η,μ)
      simp only [omegaBlock,hsuc,app,continuation_source V hV]
      exact PartVPropagation.prefix_weight_consistency
        (PartVHistoryConsistency.rooted (sourceWindowFamily V hV) k (wordSourceEquiv k j))
        n (wordSourceEquiv n η) (BoundaryV2.pauliLine 0)
    simpa only [historyWeight,Complex.re_sum] using congrArg Complex.re hs
  · intro hw
    have hn : (historyWeight V k j n η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw.ne'
    rw [conditionalRecord,hd,smul_smul,inv_mul_cancel₀ hn,one_smul]

end
end PalomarChallenge.Uniqueness.Joint
