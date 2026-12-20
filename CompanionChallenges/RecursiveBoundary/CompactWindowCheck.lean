module
public import Solution.JointBase
@[expose] public section
/-! Boundary recursion and recovery for the endpoints of OAQF 058365e.
S.II.2(i,iii), D039, G012. In twoBlock and recoverNext the previous
grade is k+1 and the receiving grade is k+2, so both windows exist.
The code uses the release's recursively constructed endpoints. It does
not assume or prove their identification with a support advance. -/
namespace LocalWindowCheck
open PalomarChallenge
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option maxHeartbeats 800000
/-- Compare with the unaligned parent extended by the Pauli branch. -/
def stepDiff (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  tensorCoordinates k (boundaryEndpoint V (k+1) (j,μ)) *
   (boundaryEndpoint V k j ⊗ₖ windowLeft μ)ᴴ

theorem compactStep (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    stepDiff V k j μ = boundaryAlignment V k j ⊗ₖ childWindow V k j μ := by
  unfold stepDiff
  rw [boundaryEndpoint, map_mul, map_mul]
  simp only [liftWindow, extendComparison, StarAlgEquiv.apply_symm_apply,
    Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, one_mul, mul_one]
  rw [mul_assoc, (boundaryEndpoint_unitary V hv k j).2, mul_one,
    mul_assoc, (windowLeft_unitary μ).2, mul_one]
#print axioms compactStep

/-- Any diagonal block of the older prefix, in tensor coordinates. -/
def twoBlock (V : ParentDirections) (k : ℕ) (j : Word (k+1)) (μ : Fin 4)
    (p : FrameIndex k × FrameIndex k) : Operator (WindowIndex × WindowIndex) :=
  fun a b => stepDiff V (k+1) j μ ((operatorStepIndex k).symm (p, a.1),a.2)
                                  ((operatorStepIndex k).symm (p, b.1),b.2)

theorem twoBlock_eq (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word (k+1)) (μ : Fin 4) (p : FrameIndex k × FrameIndex k) :
    twoBlock V k j μ p =
      (precedingWindow V (k+1) j)ᴴ ⊗ₖ childWindow V (k+1) j μ := by
  have align : tensorCoordinates k (boundaryAlignment V (k+1) j) =
      (1 : Superoperator (FrameIndex k)) ⊗ₖ (precedingWindow V (k+1) j)ᴴ := by
    obtain ⟨x,y⟩ := j
    exact (tensorCoordinates k).apply_symm_apply _
  ext ⟨a,b⟩ ⟨c,d⟩
  unfold twoBlock
  rw [compactStep V hv]
  change tensorCoordinates k (boundaryAlignment V (k+1) j) (p,a) (p,c) *
    childWindow V (k+1) j μ b d = _
  rw [align]
  simp [Matrix.kroneckerMap_apply]

/-- Normalized partial trace over the preceding four-dimensional window. -/
def trOld (X : Operator (WindowIndex × WindowIndex)) : WindowOperator :=
  fun i j => (∑ a : WindowIndex, X (a,i) (a,j)) / 4

theorem recoverNext (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word (k+1)) (μ : Fin 4) (p : FrameIndex k × FrameIndex k) :
    trOld ((precedingWindow V (k+1) j ⊗ₖ (1 : WindowOperator)) * twoBlock V k j μ p) =
    childWindow V (k+1) j μ := by
  have u : IsMatrixUnitary (precedingWindow V (k+1) j) := by
    obtain ⟨x,y⟩ := j
    exact childWindow_unitary V hv k x y
  rw [twoBlock_eq V hv, ← Matrix.mul_kronecker_mul, u.2, one_mul]
  ext a b
  simp [trOld, Matrix.kroneckerMap_apply, WindowIndex, Finset.sum_const, nsmul_eq_mul]
#print axioms twoBlock_eq
#print axioms recoverNext

/-- Test an independently supplied endpoint in the same coordinates, with the
parent endpoint already matched. This equivalence does not supply an endpoint
from RealizedAdvance. One needs to prove the left side for that endpoint. -/
theorem checkEndpoint (V : ParentDirections) (hv : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) (X : Superoperator (FrameIndex (k+1))) :
    tensorCoordinates k X * (boundaryEndpoint V k j ⊗ₖ windowLeft μ)ᴴ =
      boundaryAlignment V k j ⊗ₖ childWindow V k j μ ↔
    X = boundaryEndpoint V (k+1) (j,μ) := by
  rw [← compactStep V hv k j μ]
  unfold stepDiff
  constructor
  · intro h
    have h' := congrArg (fun Z => Z * (boundaryEndpoint V k j ⊗ₖ windowLeft μ)) h
    simp only [mul_assoc, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      (boundaryEndpoint_unitary V hv k j).1, (windowLeft_unitary μ).1,
      Matrix.one_kronecker_one, mul_one] at h'
    exact (tensorCoordinates k).injective h'
  · intro h
    rw [h]
#print axioms checkEndpoint
end
end LocalWindowCheck
