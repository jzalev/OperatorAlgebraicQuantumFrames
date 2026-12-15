module
public import R1672SevenRecovery
@[expose] public section

/-!
Placement of a complete ordered corner resolution among the sixteen matrix
coordinates of the four recorded Pauli lines. The overlap is a trace, not the
dimension of a projected image. No alignment of the given resolutions with
the Pauli lines or selection of a parent observable is assumed.
-/
namespace R1672BranchPlacement
open BoundaryV2 ChallengeIV MarkedSignatures R1672SevenRecovery
open scoped BigOperators Matrix ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

def slot (a b : Line) : EndM := twoSided (pauliLine a) (pauliLine b)

theorem slot_action (a b : Line) (X : M) :
    act (slot a b) X = pauliLine a * X * pauliLine b := act_twoSided _ _ _

theorem slot_star (a b : Line) : (slot a b)ᴴ = slot a b := by
  rw [slot,twoSided_adjoint,pauliLine_selfadjoint,pauliLine_selfadjoint]

theorem slot_squared (a b : Line) : slot a b * slot a b = slot a b := by
  simp only [slot,twoSided_mul,pauliLine_product,ite_true]

theorem slot_trace (a b : Line) : Matrix.trace (slot a b) = 1 := by
  rw [slot,twoSided,Matrix.trace_kronecker,Matrix.trace_transpose,line_trace,line_trace,mul_one]

variable (PL : ProjectionResolution L Index) (PR : ProjectionResolution R Index)

def overlap (i : L) (n : R) (a b : Line) : ℂ :=
  Matrix.trace (slot a b * cornerProjection PL PR i n)

theorem factor (i : L) (n : R) (a b : Line) :
    overlap PL PR i n a b =
      Matrix.trace (pauliLine a * PL.proj i) * Matrix.trace (PR.proj n * pauliLine b) := by
  rw [overlap,slot,cornerProjection,twoSided_mul,twoSided,Matrix.trace_kronecker,
    Matrix.trace_transpose]

/-- A single receiving branch μ designates the temporal line on both sides. -/
theorem temporal (i : L) (n : R) (μ : Line) :
    overlap PL PR i n μ μ =
      Matrix.trace (pauliLine μ * PL.proj i) * Matrix.trace (pauliLine μ * PR.proj n) := by
  rw [factor,Matrix.trace_mul_comm (PR.proj n)]

theorem square (i : L) (n : R) (a b : Line) :
    overlap PL PR i n a b =
      Matrix.trace ((slot a b * cornerProjection PL PR i n)ᴴ *
        (slot a b * cornerProjection PL PR i n)) := by
  have h : cornerProjection PL PR i n * cornerProjection PL PR i n =
      cornerProjection PL PR i n := by simp [cornerProjection_product]
  rw [Matrix.conjTranspose_mul,cornerProjection_selfadjoint,slot_star,Matrix.mul_assoc,
    ← Matrix.mul_assoc (slot a b),slot_squared, Matrix.trace_mul_comm (cornerProjection PL PR i n),
    Matrix.mul_assoc,h]
  rfl

theorem nonneg (i : L) (n : R) (a b : Line) : 0 ≤ overlap PL PR i n a b := by
  rw [square]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

theorem zero_iff (i : L) (n : R) (a b : Line) :
    overlap PL PR i n a b = 0 ↔ slot a b * cornerProjection PL PR i n = 0 := by
  rw [square,Matrix.trace_conjTranspose_mul_self_eq_zero_iff]

theorem sum_slots (i : L) (n : R) :
    (∑ a, ∑ b, overlap PL PR i n a b) =
      ((cornerProjection PL PR i n).rank : ℂ) := by
  simp_rw [factor, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Matrix.trace_sum,← Matrix.trace_sum,← Matrix.sum_mul,← Matrix.mul_sum,
    pauliLine_sum, Matrix.one_mul,Matrix.mul_one,joint_corner_rank,
    idempotent_trace_rank (show PL.proj i * PL.proj i = PL.proj i by simpa using PL.orthogonal i i),
    idempotent_trace_rank (show PR.proj n * PR.proj n = PR.proj n by simpa using PR.orthogonal n n),
    Nat.cast_mul]

theorem sum_corners (hL : PL.support = 1) (hR : PR.support = 1) (a b : Line) :
    (∑ i, ∑ n, overlap PL PR i n a b) = 1 := by
  simp_rw [factor, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [← Matrix.trace_sum,← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,
    PL.sum_eq,PR.sum_eq,hL,hR,Matrix.mul_one,Matrix.one_mul,line_trace,line_trace,mul_one]

theorem aligned (u v : Assignment) (i n a b : Line) :
    overlap (resolution u) (resolution v) i n a b =
      if u a = i ∧ v b = n then 1 else 0 := by
  rw [factor]
  change Matrix.trace (pauliLine a * block u i) * Matrix.trace (block v n * pauliLine b) = _
  rw [line_block, block_line]
  by_cases ha : u a = i <;> by_cases hb : v b = n <;> simp [ha,hb,line_trace]











end
end R1672BranchPlacement
