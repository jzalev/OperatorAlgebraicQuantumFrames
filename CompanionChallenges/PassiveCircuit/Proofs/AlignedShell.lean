module
public import Solution.JointBase
@[expose] public section

/-!
# The aligned G012 endpoint is the Pauli-word frame

At comparison grade k the supported identity line represents the global
point of S.I.2(i). Undoing the final window on the G012 endpoint gives the
exact left action of Q on *all* matrices. This is a different comparison
from the zero-extended orthogonal innovations of D037.
-/
namespace PalomarChallenge.AlignedShell
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def aligned (V : ParentDirections) (k : ℕ) (j : Word k) :=
  boundaryAlignment V k j * boundaryEndpoint V k j

theorem aligned_unitary (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) : IsMatrixUnitary (aligned V k j) :=
  matrixUnitary_mul (boundaryAlignment_unitary V hV k j) (boundaryEndpoint_unitary V hV k j)

private theorem lift_adj (k : ℕ) (W : WindowOperator) :
    liftWindow k Wᴴ = (liftWindow k W)ᴴ := by
  have hs := map_star (tensorCoordinates k).symm ((1 : Superoperator (FrameIndex k)) ⊗ₖ W)
  simpa only [liftWindow, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    using hs

theorem aligned_step (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    aligned V (k+1) (j,μ) =
      liftWindow k (windowLeft μ) * extendComparison k (aligned V k j) := by
  change liftWindow k (childWindow V k j μ)ᴴ *
    (liftWindow k (childWindow V k j μ) * liftWindow k (windowLeft μ) *
      extendComparison k (aligned V k j)) = _
  rw [lift_adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      (liftWindow_unitary k (childWindow_unitary V hV k j μ)).1, Matrix.one_mul]

private theorem extend_left (k : ℕ) (X : Operator (FrameIndex k)) :
    extendComparison k (leftAction X) = leftAction (X ⊗ₖ (1 : Operator (Fin 2))) := by
  apply Matrix.ext
  rintro ⟨⟨a,r⟩,⟨b,s⟩⟩ ⟨⟨c,t⟩,⟨d,u⟩⟩
  change leftAction X (a,b) (c,d) * (1 : WindowOperator) (r,s) (t,u) =
      (X a c * (1 : Operator (Fin 2)) r t) *
        (1 : Operator (FrameIndex k × Fin 2)) (d,u) (b,s)
  by_cases hdb : d = b <;> by_cases hrt : r = t <;> by_cases hsu : s = u <;>
    simp_all [leftAction, twoSided, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, eq_comm]

private theorem left_mul {ι : Type} [Fintype ι] [DecidableEq ι] (X Y : Operator ι) :
    leftAction X * leftAction Y = leftAction (X*Y) := by
  simp only [leftAction, twoSided, Matrix.transpose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem aligned_eq (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) :
    aligned V k j = leftAction (Q k j) := by
  induction k with
  | zero =>
    simp [aligned, boundaryAlignment, boundaryEndpoint, Q, leftAction, twoSided]
  | succ k ih =>
    rcases j with ⟨j,μ⟩
    have hw : liftWindow k (windowLeft μ) =
        leftAction ((1 : Operator (FrameIndex k)) ⊗ₖ pauli μ) :=
      Part9Draft.liftWindow_windowLeft k μ
    rw [aligned_step V hV, ih j, extend_left, hw]
    change leftAction ((1 : Operator (FrameIndex k)) ⊗ₖ pauli μ) *
        leftAction (Q k j ⊗ₖ (1 : Operator (Fin 2))) = leftAction (Q k j ⊗ₖ pauli μ)
    rw [left_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

theorem on_matrix (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (X : Operator (FrameIndex k)) :
    act (aligned V k j) X = Q k j * X := by
  rw [aligned_eq V hV, leftAction, act_twoSided, Matrix.mul_one]

theorem on_unit (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    adjointAction (aligned V k j) (Part9Draft.normalizedCorner (1 : Operator (FrameIndex k))) =
      frameCorner k j := by
  rw [← Part9Draft.normalizedCorner_act_unitary _ (aligned_unitary V hV k j),
    on_matrix V hV, Matrix.mul_one, Part9Draft.normalizedCorner_Q]

/-- The reference corner in the same grade reads the observable in
coordinates at j. No additional choice of inputs is used. -/
theorem passive (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (X : Superoperator (FrameIndex k)) :
    Matrix.trace (frameCorner k j * X) =
      Matrix.trace (Part9Draft.normalizedCorner (1 : Operator (FrameIndex k)) *
        ((aligned V k j)ᴴ * X * aligned V k j)) := by
  rw [← on_unit V hV k j, adjointAction]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (aligned V k j)]
  simp only [Matrix.mul_assoc]

/-- The unitary taking one labelled corner into another. -/
theorem relative (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (i j : Word k) :
    IsMatrixUnitary (aligned V k i * (aligned V k j)ᴴ) ∧
    adjointAction (aligned V k i * (aligned V k j)ᴴ) (frameCorner k j) = frameCorner k i := by
  have hu := aligned_unitary V hV k j
  refine ⟨matrixUnitary_mul (aligned_unitary V hV k i) (matrixUnitary_adjoint hu), ?_⟩
  rw [← on_unit V hV k j, ← on_unit V hV k i]
  let P := Part9Draft.normalizedCorner (1 : Operator (FrameIndex k))
  let A := aligned V k i
  let B := aligned V k j
  have h : Bᴴ * B = 1 := hu.1
  change A * Bᴴ * (B * P * Bᴴ) * (A * Bᴴ)ᴴ = A * P * Aᴴ
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc (A * Bᴴ) (B * P), ← Matrix.mul_assoc (A * Bᴴ) B P,
      Matrix.mul_assoc A Bᴴ B, h, Matrix.mul_one, Matrix.mul_assoc (A * P) Bᴴ,
      ← Matrix.mul_assoc Bᴴ B Aᴴ, h, Matrix.one_mul]

/-- The aligned frame is fixed by the word, even for different parent
window families. The endpoint before alignment still involves the window. -/
theorem aligned_independent (V W : ParentDirections) (hV : UnitaryDirections V)
    (hW : UnitaryDirections W) (k : ℕ) (j : Word k) :
    aligned V k j = aligned W k j := by
  rw [aligned_eq V hV, aligned_eq W hW]

#print axioms aligned_step
#print axioms aligned_eq
#print axioms on_unit
#print axioms passive
#print axioms relative
#print axioms aligned_independent
end
end PalomarChallenge.AlignedShell
