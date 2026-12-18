module
public import BranchPath
@[expose] public section

/-! Finite selected histories with the normalization already used in S.V.3(vii).
No division by the trace defines a physical state on a null history. -/
namespace PalomarChallenge.ConditionalPath
open Part8Draft Part9Draft StateMass BranchPath
open PartVMeasurementPOVM (normalize normalize_trace normalize_positive weighted_normalize)
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (V : ParentDirections) (hV : UnitaryDirections V) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L m : ℕ)

def ratio : ℝ :=
  mass V h ell (k+n) (appendWord j n ζ) L m / mass V h ell k j (n+L) m

theorem advance_smul (c : ℂ) (R : Operator (Space (n+L) m)) :
    advance V k j n ζ L m (c • R) = c • advance V k j n ζ L m R := by
  have hi : cut n ζ L m (c • R) = c • cut n ζ L m R := rfl
  rw [advance,hi,advance,adjointAction,adjointAction,Matrix.mul_smul,Matrix.smul_mul]

include hV

theorem ofReal_mass :
    (mass V h ell k j L m : ℂ) = (jointState V h ell k j L m).trace :=
  Complex.ext rfl (jointState_positive V hV h ell k j L m).trace_nonneg.2

theorem density (hp : 0 < mass V h ell k j L m) :
    (normalize (jointState V h ell k j L m)).PosSemidef ∧
    (normalize (jointState V h ell k j L m)).trace = 1 := by
  have hs := jointState_positive V hV h ell k j L m
  exact ⟨normalize_positive _ hs, normalize_trace _
    (mt (mass_zero_iff V hV h ell k j L m).mpr hp.ne') hs⟩

/-- The trace of the actual selected contribution determines its relative weight. -/
theorem weight (_hp : 0 < mass V h ell k j (n+L) m) :
    (advance V k j n ζ L m (normalize (jointState V h ell k j (n+L) m))).trace =
      (ratio V h ell k j n ζ L m : ℂ) := by
  rw [PartVMeasurementPOVM.normalize,advance_smul,selected_path,Matrix.trace_smul,smul_eq_mul,ratio,
    Complex.ofReal_div,ofReal_mass V hV,ofReal_mass V hV,div_eq_inv_mul]

/-- At a null child the complete selected operator vanishes. -/
theorem null_path (hz : mass V h ell (k+n) (appendWord j n ζ) L m = 0) :
    advance V k j n ζ L m (normalize (jointState V h ell k j (n+L) m)) = 0 := by
  rw [PartVMeasurementPOVM.normalize,advance_smul,selected_path,(mass_zero_iff V hV h ell _ _ L m).mp hz,smul_zero]

/-- Positive inputs and outputs are the only places where a normalized update is asserted. -/
theorem update (hp : 0 < mass V h ell k j (n+L) m)
    (hq : 0 < mass V h ell (k+n) (appendWord j n ζ) L m) :
    (ratio V h ell k j n ζ L m : ℂ)⁻¹ •
      advance V k j n ζ L m (normalize (jointState V h ell k j (n+L) m)) =
      normalize (jointState V h ell (k+n) (appendWord j n ζ) L m) := by
  have hn : (ratio V h ell k j n ζ L m : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos hq hp).ne'
  apply (inv_smul_eq_iff₀ hn).mpr
  rw [← weight V hV h ell k j n ζ L m hp]
  rw [PartVMeasurementPOVM.normalize,advance_smul,selected_path,Matrix.trace_smul,smul_eq_mul,mul_smul]
  exact congrArg (_ • ·) (weighted_normalize _ (jointState_positive V hV h ell _ _ L m))

/-- All passive tests characterize the normalized child, including off-diagonal entries. -/
theorem passive_unique (hp : 0 < mass V h ell k j (n+L) m)
    (hq : 0 < mass V h ell (k+n) (appendWord j n ζ) L m) (Y : Operator (Space L m)) :
    (∀ X, Matrix.trace (Y * X) =
      Matrix.trace (((ratio V h ell k j n ζ L m : ℂ)⁻¹ •
        cut n ζ L m (normalize (jointState V h ell k j (n+L) m))) *
        adjointAction (carry V k j n ζ L m)ᴴ X)) ↔
    Y = normalize (jointState V h ell (k+n) (appendWord j n ζ) L m) := by
  rw [← update V hV h ell k j n ζ L m hp hq]
  simpa only [advance,PartVRepresentedSource.restriction,adjointAction,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_smul,Matrix.smul_mul] using
    PartVRepresentedSource.restriction_unique (carry V k j n ζ L m)ᴴ
      ((ratio V h ell k j n ζ L m : ℂ)⁻¹ •
        cut n ζ L m (normalize (jointState V h ell k j (n+L) m))) Y
end
end PalomarChallenge.ConditionalPath
