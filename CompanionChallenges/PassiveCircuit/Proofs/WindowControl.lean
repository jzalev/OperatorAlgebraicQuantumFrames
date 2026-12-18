module
public import BranchNetwork
@[expose] public section
/-!
# The window is the four-way control of the recording shift

S.V.0(i) in the original register-first order. The control projections
are the Pauli lines after V, or equivalently the actual C028 effects
before V. The receiving orientation is a second operation, controlled
by the output register. Every identity holds on all register columns.
-/
namespace PalomarChallenge.WindowControl
open BranchNetwork
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

/-- The original register uses subtraction modulo four. -/
def shift (r : Fin 4) : Operator (Fin 4) :=
  fun μ ν => if μ - ν = r then 1 else 0

theorem shift_entry (r μ ν : Fin 4) : shift r μ ν = if μ = r + ν then 1 else 0 := by
  simp only [shift, sub_eq_iff_eq_add]

theorem shift_unitary (r : Fin 4) : IsMatrixUnitary (shift r) := by
  have hu : (shift r)ᴴ * shift r = 1 := by
    ext i j : 1
    rw [Matrix.mul_apply, Finset.sum_eq_single (r+i)]
    · simp [Matrix.conjTranspose_apply,shift_entry,Matrix.one_apply]
    · intro k _ hk
      simp [Matrix.conjTranspose_apply,shift_entry,hk]
    · simp
  exact ⟨hu, mul_eq_one_comm.mp hu⟩

def split : Gate := ∑ r : Fin 4, shift r ⊗ₖ pauliLine r

theorem split_entry (μ ν : Fin 4) (a b : WindowIndex) :
    split (μ,a) (ν,b) = pauliLine (μ-ν) a b := by
  simp [split, Matrix.sum_apply, Matrix.kroneckerMap_apply, shift, ite_mul]

theorem original_dilation :
    split = flatten BoundaryV2.measurementDilation := by
  ext ⟨μ,a⟩ ⟨ν,b⟩ : 1
  rw [split_entry]
  rfl

theorem split_unitary : IsMatrixUnitary split := by
  rw [original_dilation]
  constructor
  · rw [← flatten_adj, ← flatten_mul, BoundaryV2.measurementDilation_unitary.1, flatten_identity]
  · rw [← flatten_adj, ← flatten_mul, BoundaryV2.measurementDilation_unitary.2, flatten_identity]

/-- Fixing a Pauli line determines the shift without changing that line. -/
theorem window_controls (r : Fin 4) :
    split * ((1 : Operator (Fin 4)) ⊗ₖ pauliLine r) = shift r ⊗ₖ pauliLine r := by
  rw [split, Matrix.sum_mul, Finset.sum_eq_single r]
  · rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, pauliLine_product, ite_eq_left rfl]
  · intro s _ h
    rw [← Matrix.mul_kronecker_mul, pauliLine_product, ite_eq_right h, Matrix.kronecker_zero]
  · simp

/-- The output register controls the expression in each receiving frame. -/
theorem register_controls :
    orient = ∑ μ : Fin 4, (Matrix.single μ μ (1:ℂ)) ⊗ₖ (windowLeft μ)ᴴ := by
  ext ⟨μ,a⟩ ⟨ν,b⟩ : 1
  rw [Matrix.sum_apply, Finset.sum_eq_single μ]
  · by_cases h : μ = ν <;>
      simp [orient,blocks,Matrix.blockDiagonal_apply,Matrix.kroneckerMap_apply,
        h]
  · intro s _ h
    simp [Matrix.kroneckerMap_apply,h]
  · simp

theorem gate_split (V : WindowOperator) (hV : IsMatrixUnitary V) :
    closedDilation V = orient * (split * ((1 : Operator (Fin 4)) ⊗ₖ V)) := by
  let U : ChallengeIV.U4 := ⟨V,hV⟩
  have hp : flatten (WindowPauliDilation.parent U) = (1 : Operator (Fin 4)) ⊗ₖ V := by
    ext ⟨μ,a⟩ ⟨ν,b⟩ : 1
    by_cases h : μ = ν <;>
      simp [flatten,WindowPauliDilation.parent,Matrix.diagonal_apply,
        Matrix.kroneckerMap_apply, h, U]
  rw [gate_formula U, WindowPauliDilation.closed, flatten_mul, hp, original_dilation]

/-- Move the control to the input side. These are exactly the effects of C028. -/
theorem effect_control (V : WindowOperator) (hV : IsMatrixUnitary V) :
    closedDilation V = orient * (((1 : Operator (Fin 4)) ⊗ₖ V) *
      ∑ r : Fin 4, shift r ⊗ₖ measurementEffect V r) := by
  rw [gate_split V hV, split]
  apply congrArg (fun Z : Gate => orient * Z)
  rw [Matrix.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, ((measurement_completeness V hV).1 r).1,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV.2, Matrix.one_mul]

/-- All four lines of the input, for every register input. -/
theorem effect_shift (V : WindowOperator) (hV : IsMatrixUnitary V) (r : Fin 4) :
    closedDilation V * ((1 : Operator (Fin 4)) ⊗ₖ measurementEffect V r) =
      orient * (shift r ⊗ₖ (pauliLine r * V)) := by
  have e : V * measurementEffect V r = pauliLine r * V := by
    rw [((measurement_completeness V hV).1 r).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      hV.2, Matrix.one_mul]
  rw [gate_split V hV, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, e]
  rw [Matrix.mul_kronecker_mul, ← Matrix.mul_assoc split, window_controls,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The existing four-term Pauli Fourier formula gives each full block,
including the receiving orientation and a nonblank input register. -/
theorem fourier_block (V : ChallengeIV.U4) (μ ν : Fin 4) :
    dilationBlock (closedDilation (V : WindowOperator)) μ ν =
      (windowLeft μ)ᴴ * ((1/4 : ℂ) • ∑ r : Fin 4,
      WindowPauliAdjoints.signs r (μ-ν) • WindowPauliDilation.direction V r) := by
  rw [← WindowPauliDilation.fourier_effect]
  change (windowLeft μ)ᴴ * pauliLine (μ-ν) * (V : WindowOperator) =
    (windowLeft μ)ᴴ * (pauliLine (μ-ν) * (V : WindowOperator))
  rw [Matrix.mul_assoc]

/-- Pulling a record projector through a gate reads the corresponding row. -/
theorem row_pair (U : Gate) (μ ν ξ : Fin 4) :
    dilationBlock (Uᴴ * (E μ μ ⊗ₖ (1 : WindowOperator)) * U) ν ξ =
      (dilationBlock U μ ν)ᴴ * dilationBlock U μ ξ := by
  have hp : ∀ a b, (Uᴴ * (E μ μ ⊗ₖ (1 : WindowOperator))) (ν,a) b =
      if b.1 = μ then star (U (μ,b.2) (ν,a)) else 0 := by
    rintro a ⟨τ,b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single μ]
    · by_cases h : τ = μ <;> simp [E, Matrix.kroneckerMap_apply,
        Matrix.one_apply,Matrix.conjTranspose_apply,h,Ne.symm]
    · intro i _ hi
      simp [E, Matrix.kroneckerMap_apply, Ne.symm hi]
    · simp
  ext a b : 1
  change (Uᴴ * (E μ μ ⊗ₖ (1 : WindowOperator)) * U) (ν,a) (ξ,b) = _
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single μ]
  · simp only [hp]
    rw [Matrix.mul_apply]
    rfl
  · intro i _ hi
    simp [hp, hi]
  · simp

/-- The passive observable on any input register sector ν is the actual
C028 effect with label μ-ν. In particular ν=0 gives the ordinary result. -/
theorem passive (V : WindowOperator) (hV : IsMatrixUnitary V) (μ ν ξ : Fin 4) :
    dilationBlock ((closedDilation V)ᴴ * (E μ μ ⊗ₖ (1 : WindowOperator)) *
      closedDilation V) ν ξ =
      if ν = ξ then measurementEffect V (μ-ν) else 0 := by
  rw [row_pair]
  change ((windowLeft μ)ᴴ * pauliLine (μ-ν) * V)ᴴ *
    ((windowLeft μ)ᴴ * pauliLine (μ-ξ) * V) = _
  have hu : windowLeft μ * (windowLeft μ)ᴴ = 1 := (BoundaryV2.windowBranch_unitary μ).2
  have hs : (pauliLine (μ-ν))ᴴ = pauliLine (μ-ν) :=
    BoundaryV2.pauliLine_selfadjoint _
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hs]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (windowLeft μ) (windowLeft μ)ᴴ, hu,
    Matrix.one_mul, ← Matrix.mul_assoc (pauliLine (μ-ν)) (pauliLine (μ-ξ)),
    pauliLine_product, sub_right_inj]
  rw [((measurement_completeness V hV).1 (μ-ν)).1]
  by_cases h : ν = ξ <;> simp [h,Matrix.mul_assoc]

#print axioms row_pair
#print axioms passive
#print axioms shift_unitary
#print axioms split_unitary
#print axioms window_controls
#print axioms register_controls
#print axioms gate_split
#print axioms effect_control
#print axioms effect_shift
#print axioms fourier_block
end
end PalomarChallenge.WindowControl
