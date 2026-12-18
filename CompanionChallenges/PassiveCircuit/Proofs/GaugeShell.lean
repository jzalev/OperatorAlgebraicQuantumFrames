module
public import PauliShell
@[expose] public section

/-! S.I.2(ii,v,vi). A leaf coordinate is a word in the matched ordered
Pauli basis. Its length is a fixed-length code cost for the entire shell. -/
namespace PalomarChallenge.GaugeShell
open Part9Draft FutureMarginal PauliShell
open scoped Matrix BigOperators
set_option autoImplicit false

/-- The shell consists of the represented Pauli rays. A common unitary
and independent nonzero representatives preserve their distinction. -/
theorem ordered_shell (k : ℕ) :
    (∀ j : Word k, hsLength (Q k j) = Real.sqrt (2^k) ∧
      ‖point k j‖ = 1 ∧ (frameCorner k j).rank = 1 ∧ (piHistory k j).rank = k+1) ∧
    (∑ j : Word k, frameCorner k j) = 1 ∧
    (∀ (U : Superoperator (FrameIndex k)), IsMatrixUnitary U →
      ∀ z : Word k → ℂ, (∀ j, z j ≠ 0) → ∀ i j : Word k,
        normalizedCorner (act U (z i • Q k i)) =
        normalizedCorner (act U (z j • Q k j)) ↔ i = j) ∧
    Nat.card (Set.range (frameCorner k)) = 4^k ∧
    IsLeast {n : ℕ | ∃ f : Word k → Word n, Function.Injective f} k :=
  ⟨fun j => ⟨(lengths k j).1, unit_point k j, corner_rank k j, piHistory_rank k j⟩,
    resolution k, phase_and_common_basis k, shell_count k,
    ⟨⟨id, Function.injective_id⟩, fun _ ⟨f,hf⟩ => address_length f hf⟩⟩

#print axioms ordered_shell
end PalomarChallenge.GaugeShell
