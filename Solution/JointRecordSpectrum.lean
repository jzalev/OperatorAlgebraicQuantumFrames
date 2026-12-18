module
public import Solution.EdgeIntegration
public import Solution.MeasurementRecovery
@[expose] public section

/-!
# One step as the joint spectrum of the four C028 effects

Start with the recording blocks. No displacement vectors, distances,
branch probabilities or scale parameters occur in the input. All joint
eigenvalues, including those invisible on the specified initial state,
are classified. The ordered comparison of successive frames remains
explicit. The older predicate Calibrated is recovered as an equivalence.
-/
namespace PalomarChallenge.Part9Draft.RecordGeometry
open Part8Draft ArcFamily
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {U : WindowOperator}

theorem effect_prod (hu : IsMatrixUnitary U) (i j : Fin 4) :
    measurementEffect U i * measurementEffect U j =
      if i = j then measurementEffect U j else 0 := by
  have h := (measurement_completeness U hu).1
  rw [(h i).1, (h j).1, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ U Uᴴ,
    hu.2, Matrix.mul_one, Matrix.mul_assoc Uᴴ, pauliLine_product]
  split
  · subst i; rfl
  · simp

theorem effect_nonzero (hu : IsMatrixUnitary U) (i : Fin 4) :
    measurementEffect U i ≠ 0 := by
  intro he
  have hi : U * measurementEffect U i * Uᴴ = pauliLine i := by
    rw [((measurement_completeness U hu).1 i).1, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hu.2, Matrix.one_mul, Matrix.mul_assoc, hu.2, Matrix.mul_one]
  rw [he, Matrix.mul_zero, Matrix.zero_mul] at hi
  have h := congrArg markedPauliCoordinates hi
  rw [map_zero, ColumnBridge.line_pauli] at h
  have hev := congrArg (fun M : Operator (Fin 4) => M i i) h
  simp at hev

/-- The tuple x acts by its components on a nonzero simultaneous eigenspace.
X may be any nonzero matrix with range in that space. -/
def JointValue (U : WindowOperator) (x : EventPoint) : Prop :=
  ∃ X : WindowOperator, X ≠ 0 ∧ ∀ i, measurementEffect U i * X = (x i : ℂ) • X

theorem effect_eigenvalue (hu : IsMatrixUnitary U) (μ : Fin 4) (x : EventPoint) :
    (∀ i, measurementEffect U i * measurementEffect U μ =
      (x i : ℂ) • measurementEffect U μ) ↔ x = Pi.single μ 1 := by
  have h (i : Fin 4) : measurementEffect U i * measurementEffect U μ =
      ((Pi.single μ 1 : EventPoint) i : ℂ) • measurementEffect U μ := by
    rw [effect_prod hu]
    by_cases he : i = μ <;> simp [he]
  constructor
  · intro hx
    funext i
    exact Complex.ofReal_injective (smul_left_injective ℂ (effect_nonzero hu μ)
      ((hx i).symm.trans (h i)))
  · rintro rfl
    exact h

/-- Exhaustion, even if the eigenspace and the labelling are not supplied. -/
theorem joint_values (hu : IsMatrixUnitary U) (x : EventPoint) :
    JointValue U x ↔ ∃! μ : Fin 4, x = Pi.single μ 1 := by
  constructor
  · rintro ⟨X,hX,h⟩
    have hh : ∃ μ, measurementEffect U μ * X ≠ 0 := by
      by_contra! hb
      apply hX
      rw [← Matrix.one_mul X, ← (measurement_completeness U hu).2, Finset.sum_mul]
      simp [hb]
    obtain ⟨μ,hμ⟩ := hh
    have hx : x = Pi.single μ 1 := by
      funext i
      apply Complex.ofReal_injective
      apply smul_left_injective ℂ hμ
      change (x i : ℂ) • (measurementEffect U μ * X) =
        ((Pi.single μ 1 : EventPoint) i : ℂ) • (measurementEffect U μ * X)
      rw [← Matrix.mul_smul, ← h, ← Matrix.mul_assoc, effect_prod hu]
      by_cases he : i = μ
      · subst i
        simp
      · simp [he, Ne.symm he]
    refine ⟨μ, hx, ?_⟩
    intro ν hν
    by_contra hn
    have h1 := congrFun (hx.symm.trans hν) ν
    simp [hn] at h1
  · rintro ⟨μ,hμ,_⟩
    exact ⟨measurementEffect U μ, effect_nonzero hu μ,
      (effect_eigenvalue hu μ x).mpr hμ⟩

/-- The only compatibility required of the one-hop coefficients is that
they be the simultaneous eigenvalues on the selected effect. -/
def Spectral (V : ParentDirections) (g : EventRepresentation) : Prop :=
  ∀ k j μ i, measurementEffect (V k j) i * measurementEffect (V k j) μ =
    (g.events k j 1 ((),μ) i : ℂ) • measurementEffect (V k j) μ

theorem spectral_iff {V : ParentDirections} (hv : UnitaryDirections V) (g : EventRepresentation) :
    Spectral V g ↔ Calibrated g := by
  rw [calibrated_iff]
  exact forall_congr' fun k => forall_congr' fun j => forall_congr' fun μ =>
    effect_eigenvalue (hv k j) μ _

theorem spectral_edges {V : ParentDirections} (hv : UnitaryDirections V)
    {g : EventRepresentation} (hg : RealizesGeometry V g) :
    Spectral V g ↔ ∀ k j, EdgeLaw g.transport k j (g.events k j) :=
  (spectral_iff hv g).trans (calibration_iff_edges hg)

/-- The original ordered family has exactly one representation of the C028
joint spectrum compatible with the frame update. -/
theorem unique_spectral_arc (p : Arc) :
    ∃! g : EventRepresentation, RealizesGeometry (parent p) g ∧
      g.tangent = (geometry p).tangent ∧ Spectral (parent p) g := by
  simp_rw [spectral_iff (parent_unitary p)]
  exact unique_realization (realizes_geometry p) (arc_calibrated p)

end
end PalomarChallenge.Part9Draft.RecordGeometry
