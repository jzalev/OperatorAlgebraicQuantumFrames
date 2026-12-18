module
public import WindowControl
@[expose] public section

/-!
# The binary gates of the four-way Pauli recording shift

The label order is t, x, y, z = 00, 01, 10, 11. This is an encoding of the
ordered Pauli basis. Register addition is cyclic modulo four. No multiplication
law on the Pauli matrices is used to implement that addition.

The controls of the carry are the low window bit and the old low register bit.
The full window is preserved by the shift. The subsequent receiving orientation
is a separate gate controlled by the output register.
-/
namespace PalomarChallenge.WindowBinaryShift
open WindowControl
open scoped Matrix BigOperators Kronecker
set_option autoImplicit false

abbrev Bit := Fin 2
def hi (r : Fin 4) : Bit := ⟨r.val / 2, by omega⟩
def lo (r : Fin 4) : Bit := ⟨r.val % 2, by omega⟩
def pack (h l : Bit) : Fin 4 := ⟨2 * h.val + l.val, by omega⟩

def cnot (c q : Bit) : Bit := q + c
def ccnot (a b q : Bit) : Bit := q + a * b

/-- Two CNOTs with no carry implement bitwise XOR. -/
def noCarry (r n : Fin 4) : Fin 4 :=
  pack (cnot (hi r) (hi n)) (cnot (lo r) (lo n))

/-- CCNOT first, before the low register bit changes, then the two CNOTs. -/
def threeGates (r n : Fin 4) : Fin 4 :=
  let u := ccnot (lo r) (lo n) (hi n)
  let v := cnot (hi r) u
  let w := cnot (lo r) (lo n)
  pack v w

theorem all_inputs : ∀ r n : Fin 4, threeGates r n = r + n := by decide

theorem blank_agrees : ∀ r : Fin 4, threeGates r 0 = noCarry r 0 := by decide

theorem x_on_x : threeGates 1 1 = 2 ∧ noCarry 1 1 = 0 := by decide

theorem carry_criterion : ∀ r n : Fin 4,
    threeGates r n ≠ noCarry r n ↔ lo r = 1 ∧ lo n = 1 := by decide

noncomputable section
def shiftGate (r : Fin 4) : Operator (Fin 4) :=
  fun m n => if m = threeGates r n then 1 else 0

theorem shift_eq (r : Fin 4) : shiftGate r = shift r := by
  ext m n : 1
  rw [shift_entry, shiftGate, all_inputs]

/-- Equality of the full linear operators in the actual window basis.
Thus the basis-state calculation also applies to coherent inputs. -/
theorem split_eq :
    split = ∑ r : Fin 4, shiftGate r ⊗ₖ pauliLine r := by
  simp only [split, shift_eq]

theorem closed_gate (V : WindowOperator) (hV : IsMatrixUnitary V) :
    closedDilation V =
      (∑ m : Fin 4, Matrix.single m m (1:ℂ) ⊗ₖ (windowLeft m)ᴴ) *
      ((∑ r : Fin 4, shiftGate r ⊗ₖ pauliLine r) * ((1 : Operator (Fin 4)) ⊗ₖ V)) := by
  rw [gate_split V hV, register_controls, split_eq]

#print axioms all_inputs
#print axioms blank_agrees
#print axioms x_on_x
#print axioms carry_criterion
#print axioms shift_eq
#print axioms split_eq
#print axioms closed_gate
end
end PalomarChallenge.WindowBinaryShift
