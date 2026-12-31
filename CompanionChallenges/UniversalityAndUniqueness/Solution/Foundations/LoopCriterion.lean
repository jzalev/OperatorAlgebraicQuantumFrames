module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.Vocabulary
public import CompanionChallenges.UniversalityAndUniqueness.Solution.Foundations.VariableColumns
public import Solution.WindowExhaustion
@[expose] public section

/-!
# Existence from the local column parameters

Every quantity in LoopTest is computed from the input table. It has no
event data or field equation as input. The stationary case gives a
witness at every parameter. In general the first two steps must agree
with the closed product of the two local transports.
-/
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements Part9Draft.ArcFamily
open Part9Draft.ExclusionChain Part9Draft.MeasurementRecovery Part9Draft.ParentRecovery
open Part9Draft.RecordGeometry
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable (P : (k : ℕ) → Word k → Arc)

/-- The prescribed constant arc supplies a witness for the loop test. -/
theorem constant_loop (p : Arc) : LoopTest (fun _ _ => p) :=
  (realizes_geometry p).successive_loop

/-- Every parent selected from an arc row is unitary. -/
private theorem unitary_rows : UnitaryDirections (rowParents P) :=
  fun k j => parent_unitary (P k j) k j

/-- An ordered fit requires the measured table to satisfy the loop test. -/
theorem loop_of_fit {V : ParentDirections} {g : EventRepresentation}
    (h : Fits (columns (rowParents P)) V g) : LoopTest P := by
  have hv := h.decode.symm.trans (decode_columns (unitary_rows P))
  subst V
  intro k j μ ν v
  have hi : g.tangent k j = tangent (P k j) := by
    apply LinearMap.ext
    intro x
    rw [h.axes, rowParents, read_axes, tangent_form]
  have ht : g.transport k j = transport (P k j) :=
    (local_transfer h k j (p := P k j) rfl).1
  have hl := h.geometry.successive_loop k j μ ν v
  rw [hi, tangentLoop, ht] at hl
  unfold tangentLoop
  exact hl

/-- The row transports and tangents assemble a geometry once the compatibility
tests hold. -/
private theorem assemble_geometry (V : ParentDirections) (T : Transports) (ι : Tangents)
    (hf : ∀ k j, Function.Injective (ι k j))
    (ht : ∀ k j, ι k j ![1,0,0,0] = pauliLine 0)
    (hi : ∀ k j μ, (T k j μ).det ≠ 0)
    (hm : ∀ k j μ, (T k j μ)ᵀ * minkowskiForm * T k j μ = minkowskiForm)
    (hs : ∀ k j μ v, act (barred (childWindow V k j μ)) (ι k j v) =
      ι k j (T k j μ *ᵥ v))
    (hl : ∀ k j μ ν v, act (barred (successiveWindowLoop V k j μ ν)) (ι k j v) =
      ι k j (tangentLoop (rootedRepresentation T ι) k j μ ν *ᵥ v))
    (hr : ∀ k j, RiemannSymmetries (fun a b μ ν => ∑ z, minkowskiForm a z *
      (T k j μ * T k j ν - T k j ν * T k j μ) z b)) :
    RealizesGeometry V (rootedRepresentation T ι) := by
  have hb : ∀ k j n η, (eventBasis (rootedRepresentation T ι) k j n η).det ≠ 0 :=
    fun k j n η => rooted_basis_invertible T hi ι n k j η
  refine ⟨fun _ _ => rfl, rooted_coordinate_advance T hi ι, hb,
    hf, ht, hs, hi, hm, hl, ?_, ?_⟩
  · intro k j n η ξ _
    exact (rooted_metric T hi hm ι n k j η).trans (rooted_metric T hi hm ι n k j ξ).symm
  · intro k j n η
    apply leaf_riemann_symmetries_of_intrinsic _ k j n η (hb k j n η)
    convert hr (k+n) (appendWord j n η) using 1
    funext a b μ ν
    simp [intrinsicLoweredRiemann, tangentCurvature, minkowskiForm,
      Matrix.diagonal_apply, ite_mul, rootedRepresentation]

/-- Each measured transport has nonzero determinant for the recursive update. -/
private theorem row_inv (k : ℕ) (j : Word k) (μ : Fin 4) :
    (transport (P k j) μ).det ≠ 0 := by
  have hd := (realizes_geometry (P k j)).step_invertible k j μ
  simp only [geometry, rootedRepresentation] at hd
  exact hd

/-- One arc parent fixes the corresponding child action at that history. -/
private theorem action_from_entry (q : Arc) (U : ParentDirections) (k : ℕ) (j : Word k)
    (he : U k j = parent q k j) (μ : Fin 4) (v : EventPoint) :
    act (barred (childWindow U k j μ)) (tangent q v) =
    tangent q (transport q μ *ᵥ v) := by
  have hw : childWindow U k j μ = childWindow (parent q) k j μ := by
    rw [childWindow, childWindow, he]
  rw [hw]
  exact ArcFamily.step_action q k j μ v

/-- The one-entry action identity holds at every history of the varying table. -/
private theorem row_step (k : ℕ) (j : Word k) (μ : Fin 4) (v : EventPoint) :
    act (barred (childWindow (rowParents P) k j μ)) (tangent (P k j) v) =
    tangent (P k j) (transport (P k j) μ *ᵥ v) :=
  action_from_entry (P k j) (rowParents P) k j rfl μ v

/-- The loop test suffices for the measured rows to realize the prescribed
geometry. -/
theorem geometry_from_loop (hl : LoopTest P) :
    RealizesGeometry (rowParents P) (rowGeometry P) :=
  assemble_geometry (rowParents P) (fun k j => transport (P k j)) (fun k j => tangent (P k j))
    (fun k j => tangent_injective (P k j)) (fun k j => temporal_line (P k j))
    (row_inv P) (fun k j => transport_lorentz (P k j)) (row_step P) hl
    (fun k j => intrinsic_riemann (P k j))

/-- The loop test supplies an ordered fit of the measured parent and geometry. -/
theorem fit_from_loop (hl : LoopTest P) :
    Fits (columns (rowParents P)) (rowParents P) (rowGeometry P) := by
  refine ⟨unitary_rows P,rfl,geometry_from_loop P hl,?_,?_⟩
  · apply (spectral_iff_reproduces (unitary_rows P) _).mp
    exact (spectral_iff (unitary_rows P) _).mpr (rooted_calibrated _ _)
  · intro k j v
    change tangent (P k j) v = ∑ i, (v i : ℂ) • readAxes (parent (P k j) k j) i
    rw [read_axes, tangent_form]

/-- For the prescribed table of arc columns, the loop test holds exactly when one
parent family and event representation fit the data. Existence follows by
construction and the earlier column uniqueness result excludes a second pair. -/
theorem loop_iff_unique :
    LoopTest P ↔ ∃! W : ParentDirections × EventRepresentation,
      Fits (columns (rowParents P)) W.1 W.2 := by
  constructor
  · intro hl
    have h := fit_from_loop P hl
    exact ⟨(rowParents P,rowGeometry P), h, fun W e =>
      Prod.ext (ExclusionChain.unique e h).1 (ExclusionChain.unique e h).2⟩
  · rintro ⟨W,h,_⟩
    exact loop_of_fit P h

/-- Compatible rows force the field identity and marked sector and generator tests.
-/
theorem law_from_loop (hl : LoopTest P) :
    FieldIdentity (rowParents P) (rowGeometry P) ∧
    CanonicalDefectDecomposition (rowParents P) ∧
    Matched.DetectsAction (rowParents P) ∧ Moving.DetectsGenerators (rowParents P) := by
  have h := variable_joint_law (fit_from_loop P hl) (fun k j => ⟨P k j,rfl⟩)
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

open WindowExhaustion
/-- Every inherited diagonal block of a lifted window recovers that window. -/
theorem sampled_lift (k : ℕ) (U : WindowOperator) (z : Address k) :
    sampledWindow k (PalomarChallenge.liftWindow k U) z = U := by
  ext a b
  simp [sampledWindow, PalomarChallenge.liftWindow, Matrix.kroneckerMap_apply]

/-- Inherited-unit preservation and one complete arc column fix the whole unitary
comparison. -/
theorem comparison_forced (k : ℕ) (j : Word k) (M : Superoperator (FrameIndex (k+1)))
    (hm : IsMatrixUnitary M ∧ WindowExhaustion.Preserves k M)
    (z : Address k) (hc : closedColumn (sampledWindow k M z) = column (P k j)) :
    M = PalomarChallenge.liftWindow k (rowParents P k j) := by
  obtain ⟨U,⟨hu,he⟩,_⟩ := (unique_window_iff k M).mp hm
  rw [he, sampled_lift] at hc
  have eq : U = parent (P k j) k j :=
    parent_unique hu (parent_unitary (P k j) k j) hc
  exact he.trans (congrArg (PalomarChallenge.liftWindow k) eq)

/-- Assume the full comparison matrices pass the unitary, inherited-action and
sampled-column tests at every history. The loop test then characterizes existence
of a unique compatible pair and every competitor equals the pair constructed from
the table. -/
theorem full_comparison_criterion
    (M : (k : ℕ) → Word k → Superoperator (FrameIndex (k+1)))
    (hm : ∀ k j, IsMatrixUnitary (M k j) ∧ WindowExhaustion.Preserves k (M k j))
    (hz : ∀ k j, ∃ z : Address k, closedColumn (sampledWindow k (M k j) z) = column (P k j)) :
    let compatible := fun W : ParentDirections × EventRepresentation =>
      (∀ k j, M k j = PalomarChallenge.liftWindow k (W.1 k j)) ∧
      Fits (columns W.1) W.1 W.2
    (LoopTest P ↔ ∃! W, compatible W) ∧
    ∀ W, compatible W → W = (rowParents P, rowGeometry P) := by
  intro compatible
  have he (k : ℕ) (j : Word k) : M k j = PalomarChallenge.liftWindow k (rowParents P k j) := by
    obtain ⟨z,hz'⟩ := hz k j
    exact comparison_forced P k j _ (hm k j) z hz'
  have recover (W) (hw : compatible W) : W.1 = rowParents P := by
    funext k j
    exact window_injective k ((hw.1 k j).symm.trans (he k j))
  have fit (W) (hw : compatible W) : Fits (columns (rowParents P)) W.1 W.2 := by
    rw [← recover W hw]
    exact hw.2
  have rigid (W) (hw : compatible W) : W = (rowParents P,rowGeometry P) := by
    have h := fit W hw
    have hc := fit_from_loop P (loop_of_fit P h)
    exact Prod.ext (recover W hw) (ExclusionChain.unique h hc).2
  refine ⟨⟨?_,?_⟩,rigid⟩
  · intro hl
    exact ⟨(rowParents P,rowGeometry P),⟨he,fit_from_loop P hl⟩,rigid⟩
  · rintro ⟨W,hw,_⟩
    exact loop_of_fit P (fit W hw)

end
end PalomarChallenge.Uniqueness
