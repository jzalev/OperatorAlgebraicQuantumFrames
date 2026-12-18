module
public import PassiveLayer
@[expose] public section

/-!
# The already composed k-step circuit in the instantaneous frame

The Pauli word basis identifies the existing record register with the
grade-k operator space. All maps below are changes of coordinates of the
existing circuit. The last tensor factor is the same four-dimensional
window. No preparation or choice of stimulus enters the calculation.
-/
namespace PalomarChallenge.PresentCircuit
open Part8Draft Part9Draft Part9Draft.FutureMarginal BranchNetwork AlignedShell
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def basis (k : ℕ) : Matrix (Coord k) (Word k) ℂ := fun a j => ray k j a

theorem orthonormal (k : ℕ) : (basis k)ᴴ * basis k = 1 := by
  ext i j
  rw [Matrix.one_apply]
  exact ray_inner k i j

theorem complete (k : ℕ) : basis k * (basis k)ᴴ = 1 := by
  rw [← PauliShell.resolution]
  ext a b
  rw [Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← normalized_word]
  rfl

theorem address (k : ℕ) (j : Word k) :
    basis k * Matrix.single j j (1:ℂ) * (basis k)ᴴ = frameCorner k j := by
  rw [← normalized_word]
  ext a b
  rw [Matrix.mul_apply,Finset.sum_eq_single j]
  · rw [Matrix.mul_single_apply_same, mul_one]
    rfl
  · intro i _ hi
    rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hi,zero_mul]
  · simp

/-- Word coordinates to operator coordinates, then expression relative to j. -/
def chart (V : ParentDirections) (k : ℕ) (j : Word k) :=
  (aligned V k j)ᴴ * basis k

theorem chart_laws (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    (chart V k j)ᴴ * chart V k j = 1 ∧ chart V k j * (chart V k j)ᴴ = 1 ∧
    chart V k j * Matrix.single j j (1:ℂ) * (chart V k j)ᴴ =
      normalizedCorner (1 : Operator (FrameIndex k)) := by
  have hu := aligned_unitary V hV k j
  simp only [chart, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  refine ⟨?_,?_,?_⟩
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (aligned V k j),hu.2,Matrix.one_mul,orthonormal]
  · rw [Matrix.mul_assoc,← Matrix.mul_assoc (basis k),complete, Matrix.one_mul,hu.1]
  · rw [show (aligned V k j)ᴴ * basis k * Matrix.single j j (1:ℂ) * ((basis k)ᴴ * aligned V k j) =
        (aligned V k j)ᴴ * (basis k * Matrix.single j j (1:ℂ) * (basis k)ᴴ) * aligned V k j by
          simp only [Matrix.mul_assoc], address,← on_unit V hV k j,adjointAction]
    simp only [Matrix.mul_assoc,hu.1,Matrix.mul_one]
    rw [← Matrix.mul_assoc, hu.1,Matrix.one_mul]

def coordinates (V : ParentDirections) (k : ℕ) (j : Word k) :=
  chart V k j ⊗ₖ (1 : WindowOperator)

theorem coordinates_unitary (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    (coordinates V k j)ᴴ * coordinates V k j = 1 ∧
    coordinates V k j * (coordinates V k j)ᴴ = 1 := by
  obtain ⟨h₁,h₂,_⟩ := chart_laws V hV k j
  simp only [coordinates, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,h₁,h₂,Matrix.one_mul, Matrix.one_kronecker_one, and_self]

def present (V : ParentDirections) (k : ℕ) (j : Word k) :=
  coordinates V k j * network V 0 () k * (coordinates V k j)ᴴ

theorem full_circuit (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    IsMatrixUnitary (present V k j) ∧
    (coordinates V k j)ᴴ * present V k j * coordinates V k j = network V 0 () k := by
  obtain ⟨h₁,h₂⟩ := coordinates_unitary V hV k j
  have h := network_of_directions V 0 () hV k
  let W := coordinates V k j
  let N := network V 0 () k
  have cancel (M L : Circuit k) :
      W * M * Wᴴ * (W * L * Wᴴ) = W * (M * L) * Wᴴ := by
    have e : Wᴴ * W = 1 := h₁
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, e, Matrix.one_mul]
  have adj : (W * N * Wᴴ)ᴴ = W * Nᴴ * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc]
  change IsMatrixUnitary (W * N * Wᴴ) ∧ Wᴴ * (W * N * Wᴴ) * W = N
  have e : Wᴴ * W = 1 := h₁
  have f : W * Wᴴ = 1 := h₂
  have hn : IsMatrixUnitary N := h
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [adj,cancel,hn.1,Matrix.mul_one,f]
  · rw [adj,cancel,hn.2,Matrix.mul_one,f]
  · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.one_mul,Matrix.mul_assoc,e,Matrix.mul_one]

/-- Fix the window indices of the actual circuit. The full j-history
compression of each resulting matrix is equivalent to the complete
family of passive branch-flow comparisons, including off-diagonal pairs. -/
def slice (V : ParentDirections) (k : ℕ) (a b : WindowIndex) : Superoperator (FrameIndex k) :=
  basis k * (network V 0 () k).submatrix (fun u => (u,a)) (fun v => (v,b)) * (basis k)ᴴ

theorem slice_entry (V : ParentDirections) (k : ℕ) (j : Word k)
    (a b : WindowIndex) (u v : Coord k) :
    present V k j (u,a) (v,b) =
      ((aligned V k j)ᴴ * slice V k a b * aligned V k j) u v := by
  rw [present, slice, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ (basis k)ᴴ]
  change _ = (chart V k j * ((network V 0 () k).submatrix (fun u => (u,a)) (fun v => (v,b))) * ((basis k)ᴴ * aligned V k j)) u v
  rw [show (basis k)ᴴ * aligned V k j = (chart V k j)ᴴ by
    rw [chart,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]]
  rcases b with ⟨b,d⟩
  fin_cases b <;> fin_cases d <;> simp [Matrix.mul_apply,Fintype.sum_prod_type,coordinates,Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply,Matrix.one_apply]

theorem same_history (V W : ParentDirections) (k : ℕ) (j : Word k) (a b : WindowIndex) :
    piHistory k j * slice V k a b * piHistory k j =
    piHistory k j * slice W k a b * piHistory k j ↔
    ∀ r s : Fin (k+1),
      let P := historyCorner k j 0
      let U := cumulativeFlow k j r.val
      let T := cumulativeFlow k j s.val
      P * (Uᴴ * slice V k a b * T) * P = P * (Uᴴ * slice W k a b * T) * P :=
  PassiveFlow.compression_iff k j _ _

#print axioms chart_laws
#print axioms full_circuit
#print axioms slice_entry
#print axioms same_history
end
end PalomarChallenge.PresentCircuit
