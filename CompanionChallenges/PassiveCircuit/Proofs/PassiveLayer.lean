module
public import AlignedShell
public import PauliRephase
public import PauliShell
public import FourierLayer
public import PassiveFlow
public import WindowControl
public import NetworkTail
@[expose] public section

/-!
# One and the same S.V.0 layer in the frame of an instantaneous Pauli word

An entry a,b below indexes the fresh register and window. Reading all such
entries gives the entire operator-valued layer. The prefix index stays
an operator throughout. There is no change in the dynamics or preparation.
-/
namespace PalomarChallenge.PassiveLayer
open Part8Draft Part9Draft BranchNetwork FourierLayer AlignedShell
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev Slot := Fin 4 × WindowIndex

/-- The a,b slice of the direct sum, with the prefix basis expressed as
the normalized Hilbert-Schmidt Pauli rays. -/
def slice (n : ℕ) (G : Word n → Gate) (a b : Slot) : Superoperator (FrameIndex n) :=
  ∑ i : Word n, (G i a b) • frameCorner n i

theorem on_line (n : ℕ) (G : Word n → Gate) (a b : Slot) (j : Word n) :
    slice n G a b * frameCorner n j = G j a b • frameCorner n j := by
  simp [slice,Finset.sum_mul,ObserverInduction.leaf_product,smul_ite]

theorem direct_sum (n : ℕ) (G : Word n → Gate) (a b : Slot) (i j : Word n) :
    frameCorner n i * slice n G a b * frameCorner n j =
      (controlled n G ((i,a.1),a.2) ((j,b.1),b.2)) • frameCorner n j := by
  rw [Matrix.mul_assoc,on_line,Matrix.mul_smul,ObserverInduction.leaf_product]
  change _ = (if i = j then G i a b else 0) • frameCorner n j
  by_cases h : i = j <;> simp [h]

theorem modes (n : ℕ) (G : Word n → Gate) (a b : Slot) :
    slice n G a b =
      ∑ s : Word n, coefficient n G s a b • barred (Q n s) := by
  have eq (j : Word n) : slice n G a b * frameCorner n j =
      (∑ s : Word n, coefficient n G s a b • barred (Q n s)) * frameCorner n j := by
    rw [on_line, Finset.sum_mul]
    simp_rw [Matrix.smul_mul,PauliRephase.eigenline,smul_smul]
    rw [← Finset.sum_smul]
    have h := congrArg (fun D : Gate => D a b) (resolve n G j)
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at h
    rw [← h]
    simp only [FourierLayer.sign,mul_comm]
  have h := congrArg (fun X : Word n → Superoperator (FrameIndex n) => ∑ j, X j) (funext eq)
  simpa only [← Finset.mul_sum,PauliShell.resolution,Matrix.mul_one] using h

/-- The frame change acts on every Pauli mode of the layer at once. -/
theorem reexpress (V : ParentDirections) (hV : UnitaryDirections V)
    (n : ℕ) (j : Word n) (G : Word n → Gate) (a b : Slot) :
    (aligned V n j)ᴴ * slice n G a b * aligned V n j =
      ∑ s : Word n, (sign n s j * coefficient n G s a b) • barred (Q n s) := by
  rw [aligned_eq V hV,modes,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro s _
  rw [Matrix.mul_smul,Matrix.smul_mul,PauliRephase.rephase,smul_smul,mul_comm]
  rfl

/-- The identity-line block in the passive coordinates is exactly the
gate at j, simultaneously for all register and window entries. -/
theorem unit_block (V : ParentDirections) (hV : UnitaryDirections V)
    (n : ℕ) (j : Word n) (G : Word n → Gate) (a b : Slot) :
    let C := normalizedCorner (1 : Operator (FrameIndex n))
    ((aligned V n j)ᴴ * slice n G a b * aligned V n j) * C = G j a b • C := by
  let A := aligned V n j
  let C := normalizedCorner (1 : Operator (FrameIndex n))
  have hu : Aᴴ * A = 1 := (aligned_unitary V hV n j).1
  have h := on_line n G a b j
  rw [← on_unit V hV n j,adjointAction] at h
  change slice n G a b * (A * C * Aᴴ) = G j a b • (A * C * Aᴴ) at h
  have e := congrArg (fun M => Aᴴ * M * A) h
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc,hu,Matrix.mul_one] at e
  rw [← Matrix.mul_assoc Aᴴ A,hu,Matrix.one_mul] at e
  simpa only [Matrix.mul_assoc] using e

theorem actual_layer (V : ParentDirections) (hV : UnitaryDirections V)
    (n : ℕ) (j : Word n) (a b : Slot) :
    let G := gates V 0 () n
    let C := normalizedCorner (1 : Operator (FrameIndex n))
    let D := ((aligned V n j)ᴴ * slice n G a b * aligned V n j)
    D = (∑ s : Word n, (sign n s j * coefficient n G s a b) • barred (Q n s)) ∧
      D * C = closedDilation (V n j) a b • C := by
  refine ⟨reexpress V hV n j _ a b,?_⟩
  rw [unit_block V hV]
  change closedDilation (V (0+n) (appendWord (k:=0) () n j)) a b • _ = _
  rw [NetworkTail.empty_prefix V n j]

#print axioms actual_layer
#print axioms direct_sum
end
end PalomarChallenge.PassiveLayer
