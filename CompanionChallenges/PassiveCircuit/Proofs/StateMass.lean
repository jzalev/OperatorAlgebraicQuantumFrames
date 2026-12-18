module
public import Solution.JointBase
public import Mathlib.Analysis.Matrix.PosDef
@[expose] public section

/-!
# Trace conservation at a one-step cut of the retained joint state

The represented history (h,ell), the total horizon k+(L+1), and the
carrier multiplicity m are unchanged. The trace is retained before
conditioning. No positive branch mass is assumed for the conservation
law. A probability law is extracted only at a positive parent.
-/
namespace PalomarChallenge.StateMass
open Part8Draft Part9Draft
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def mass (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) : ℝ :=
  (Matrix.trace (jointState V h ell k j L m)).re

/-- Unitarity for the precise comparison appearing in G020. -/
theorem comparison_unitary (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) :
    IsMatrixUnitary (stepComparison V k j L m μ) := by
  let B := barred (childWindow V k j μ)
  have hB : IsMatrixUnitary B := barred_unitary (childWindow_unitary V hV k j μ)
  have hc : ∀ n, IsMatrixUnitary (copyMap B n) := by
    intro n
    induction n with
    | zero => constructor <;> simp [copyMap]
    | succ n ih =>
      change IsMatrixUnitary (B ⊗ₖ copyMap B n)
      constructor <;> simp only [Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, hB.1, hB.2, ih.1, ih.2, Matrix.one_kronecker_one]
  change IsMatrixUnitary ((1 : Operator (Word L)) ⊗ₖ copyMap B m)
  constructor <;> simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, (hc m).1, (hc m).2,
    Matrix.one_kronecker_one]

theorem child_trace (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) :
    Matrix.trace (jointState V h ell (k+1) (j,μ) L m) =
      Matrix.trace (selectedIncoming V h ell k j L m μ) := by
  rw [jointState_next, adjointAction, Matrix.trace_mul_cycle,
    (comparison_unitary V hV k j L m μ).1, Matrix.one_mul]

private def cut (L : ℕ) : Fin 4 × Word L ≃ Word (L+1) where
  toFun p := firstWord L p.1 p.2
  invFun := splitFirst L
  left_inv := fun ⟨μ,η⟩ => splitFirst_firstWord L μ η
  right_inv := firstWord_splitFirst L

/-- Partition of the diagonal by the first symbol of a continuation. -/
theorem selected_sum (V : ParentDirections)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :
    (∑ μ : Fin 4, Matrix.trace (selectedIncoming V h ell k j L m μ)) =
      Matrix.trace (jointState V h ell k j (L+1) m) := by
  let f := fun ξ : Word (L+1) => ∑ a : Copies SourceIndex m,
    jointState V h ell k j (L+1) m (ξ,a) (ξ,a)
  have hc := Equiv.sum_comp (cut L) f
  rw [Fintype.sum_prod_type] at hc
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]
  exact hc

theorem trace_sum (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :
    (∑ μ : Fin 4, Matrix.trace (jointState V h ell (k+1) (j,μ) L m)) =
      Matrix.trace (jointState V h ell k j (L+1) m) := by
  simp only [child_trace V hV, selected_sum]

theorem mass_nonneg (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :
    0 ≤ mass V h ell k j L m :=
  (jointState_positive V hV h ell k j L m).trace_nonneg.1

theorem mass_zero_iff (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :
    mass V h ell k j L m = 0 ↔ jointState V h ell k j L m = 0 := by
  have hs := jointState_positive V hV h ell k j L m
  rw [← hs.trace_eq_zero_iff]
  exact ⟨fun h₀ => Complex.ext h₀ hs.trace_nonneg.2.symm, fun h₀ => congrArg Complex.re h₀⟩

theorem mass_sum (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :
    (∑ μ : Fin 4, mass V h ell (k+1) (j,μ) L m) = mass V h ell k j (L+1) m := by
  simpa only [mass, Complex.re_sum] using congrArg Complex.re (trace_sum V hV h ell k j L m)

theorem conditional_law (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (hp : 0 < mass V h ell k j (L+1) m) :
    (∀ μ : Fin 4, 0 ≤ mass V h ell (k+1) (j,μ) L m / mass V h ell k j (L+1) m) ∧
    (∑ μ : Fin 4, mass V h ell (k+1) (j,μ) L m / mass V h ell k j (L+1) m) = 1 := by
  refine ⟨fun μ => div_nonneg (mass_nonneg V hV h ell _ _ _ _) hp.le, ?_⟩
  rw [← Finset.sum_div, mass_sum V hV, div_self hp.ne']

#print axioms trace_sum
#print axioms mass_zero_iff
#print axioms conditional_law
end
end PalomarChallenge.StateMass
