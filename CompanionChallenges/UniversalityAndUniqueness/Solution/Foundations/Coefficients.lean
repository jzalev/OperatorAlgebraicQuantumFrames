module
public import Solution.MeasurementRecovery
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.EventTests
@[expose] public section

/-!
# Coefficient rigidity at one record and after reduction

Both coefficients may be tested at any single leaf. The proof uses only
the derived intrinsic Ricci and defect matrices and an invertible event
basis. No field or coefficient identity is part of the antecedent.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part9Draft.ArcFamily Part9Draft.MeasurementRecovery
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- An invertible event basis allows cancellation of the common congruence. -/
private theorem basis_cancel (D : EventMatrix) (hd : D.det ≠ 0) (X Y : EventMatrix) :
    (D⁻¹)ᵀ * X * D⁻¹ = (D⁻¹)ᵀ * Y * D⁻¹ ↔ X = Y := by
  have h := Matrix.nonsing_inv_mul D (isUnit_iff_ne_zero.mpr hd)
  have ht : Dᵀ * (D⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, h, Matrix.transpose_one]
  have undo (Z : EventMatrix) : Dᵀ * ((D⁻¹)ᵀ * Z * D⁻¹) * D = Z := by
    calc
      _ = (Dᵀ * (D⁻¹)ᵀ) * Z * (D⁻¹ * D) := by noncomm_ring
      _ = Z := by rw [h, ht, Matrix.one_mul, Matrix.mul_one]
  constructor
  · intro eq
    exact (undo X).symm.trans ((congrArg (fun Z => Dᵀ * Z * D) eq).trans (undo Y))
  · rintro rfl
    rfl

/-- At one record with invertible event basis and the prescribed arc transport, two
matrix entries force the coefficients (1/2, 1). Those values satisfy the full
tensor identity. -/
theorem single_record_coefficients (p : Arc) (g : EventRepresentation)
    (k : ℕ) (j : Word k) (L : ℕ) (η : Word L)
    (hd : (eventBasis g k j L η).det ≠ 0)
    (ht : g.transport (k+L) (appendWord j L η) = transport p) (a κ : ℝ) :
    leafRicci g k j L η - (a * leafScalar g k j L η) • leafMetric g k j L η =
      κ • leafSource (parent p) g k j L η ↔ a = 1/2 ∧ κ = 1 := by
  have hs : leafScalar g k j L η = 2 * r p := by
    rw [← scalar p k j L η, leafScalar_intrinsic _ _ _ _ _ hd,
      leafScalar_intrinsic _ _ _ _ _ ((realizes_geometry p).nondegenerate k j L η),
      intrinsicRicci_value p g _ _ ht, intrinsicRicci_value p (geometry p) _ _ rfl]
  rw [hs, leafRicci_intrinsic _ _ _ _ _ hd]
  unfold leafMetric leafSource intrinsicSource sourceCoefficients
  rw [intrinsicRicci_value p g _ _ ht, source_value p, ← Matrix.smul_mul,
    ← Matrix.mul_smul, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.smul_mul,
    ← Matrix.mul_smul, basis_cancel _ hd]
  constructor
  · intro eq
    have h11 := congrArg (fun M : EventMatrix => M 1 1) eq
    have h00 := congrArg (fun M : EventMatrix => M 0 0) eq
    norm_num [minkowskiForm, Matrix.diagonal_apply, Matrix.smul_apply] at h11 h00
    have ha : a = 1/2 := by
      apply mul_right_cancel₀ (rpos p).ne'
      linarith
    refine ⟨ha, ?_⟩
    rw [ha] at h00
    apply mul_right_cancel₀ (rpos p).ne'
    linarith
  · rintro ⟨rfl,rfl⟩
    ext i l
    fin_cases i <;> fin_cases l <;>
      norm_num [minkowskiForm, Matrix.diagonal_apply, Matrix.smul_apply] <;> ring

variable {V : ParentDirections} {g : EventRepresentation}

/-- An ordered realization fixes the two coefficients at every record. -/
theorem ordered_coefficients (ho : Ordered V g) (hg : RealizesGeometry V g)
    (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (a κ : ℝ) :
    leafRicci g k j L η - (a * leafScalar g k j L η) • leafMetric g k j L η =
      κ • leafSource V g k j L η ↔ a = 1/2 ∧ κ = 1 := by
  obtain ⟨p,rfl,hi⟩ := ordered_parameter ho
  have ht := RecordGeometry.transport_unique hg (realizes_geometry p) hi
  exact single_record_coefficients p g k j L η (hg.nondegenerate k j L η)
    (congrFun (congrFun ht _) _) a κ

/-- The ordered geometry implies the field identity without a field hypothesis. -/
theorem ordered_forces_field (ho : Ordered V g) (hg : RealizesGeometry V g) :
    FieldIdentity V g := by
  unfold FieldIdentity
  rw [sourceNormalization_eq_one]
  refine ⟨one_ne_zero, ?_⟩
  intro k j L η
  simpa only [leafEinstein, one_div, inv_mul_eq_div] using
    (ordered_coefficients ho hg k j L η (1/2) 1).mpr ⟨rfl,rfl⟩

/-- Fix a history and horizon in an ordered geometry and allow both coefficients to
depend on the continuation. Agreement across all normalized positive inputs at
their positive-weight events is equivalent to the prescribed coefficients at every
continuation. -/
theorem ordered_reduced_iff (ho : Ordered V g) (hg : RealizesGeometry V g)
    (k : ℕ) (j : Word k) (L : ℕ) (a κ : Word L → ℝ) :
    AgreeOnEvents (g.events k j L)
      (fun η => leafRicci g k j L η -
        (a η * leafScalar g k j L η) • leafMetric g k j L η)
      (fun η => κ η • leafSource V g k j L η) ↔
    ∀ η, a η = 1/2 ∧ κ η = 1 := by
  rw [agreeOnEvents_iff, funext_iff]
  exact forall_congr' (fun η => ordered_coefficients ho hg k j L η (a η) (κ η))

end
end PalomarChallenge.Uniqueness
