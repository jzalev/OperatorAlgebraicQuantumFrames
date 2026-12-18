module
public import Solution.BranchEvaluation
public import Solution.ParentRecovery
@[expose] public section

/-!
# From an ordered window action to a unique calibrated event representation

There are two separate inputs. G026 fixes the real comparison through an
injective ordered tangent map. Calibration identifies a local displacement
with the definite one-step record evaluation. From these inputs G025 forces
the affine recursion at all depths. The last result uses the actual complex
recording column as data within the ordered arc convention.
-/

namespace PalomarChallenge.Part9Draft.RecordGeometry
open Part8Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Transports := (k : ℕ) → Word k → Fin 4 → EventMatrix
abbrev Tangents := (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator

variable {V : ParentDirections} {g h : EventRepresentation}

/-- Injectivity of the ordered tangent representation recovers each column
of the real transport from the action of the same child window. -/
theorem transport_unique (hg : RealizesGeometry V g) (hh : RealizesGeometry V h)
    (hi : g.tangent = h.tangent) : g.transport = h.transport := by
  funext k j μ
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply hg.tangent_injective k j
  rw [← hg.step_action, hi, hh.step_action]

/-- Read a diagonal entry of the actual matrix update. -/
theorem diagonal_update (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (n : ℕ) (μ : Fin 4) (η : Word n) :
    g.events (k+1) (j,μ) n η =
      g.transport k j μ *ᵥ
        (g.events k j (n+1) (firstWord n μ η) - g.events k j 1 ((),μ)) := by
  funext α
  have hd := congrArg (fun A : Operator (Word n) => A η η) (hg.update k j n μ α)
  simp only [advanceEventObservable, coordinateObservable, Matrix.diagonal_apply_eq,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one] at hd
  apply Complex.ofReal_injective
  simpa only [Matrix.mulVec, dotProduct, Pi.sub_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_sub] using hd

/-- The original equations leave this translation equal to the one-hop
position, with no prescribed numerical value at this stage. -/
theorem affine_update (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (n : ℕ) (μ : Fin 4) (η : Word n) :
    g.events k j (n+1) (firstWord n μ η) =
      g.events k j 1 ((),μ) +
        (g.transport k j μ)⁻¹ *ᵥ g.events (k+1) (j,μ) n η := by
  rw [diagonal_update hg k j n μ η, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg.step_invertible k j μ)),
    Matrix.one_mulVec, add_comm (g.events k j 1 ((),μ)), sub_add_cancel]

theorem rooted_calibrated (T : Transports) (ι : Tangents) :
    Calibrated (rootedRepresentation T ι) := by
  apply (calibrated_iff _).mpr
  intro k j μ
  change Pi.single μ 1 + (T k j μ)⁻¹ *ᵥ (0 : EventPoint) = _
  rw [Matrix.mulVec_zero, add_zero]

theorem arc_calibrated (p : ArcFamily.Arc) : Calibrated (ArcFamily.geometry p) :=
  rooted_calibrated (fun _ _ => ArcFamily.transport p) (fun _ _ => ArcFamily.tangent p)

/-- The entire path recursion is a conclusion here. -/
theorem forced_positions (hg : RealizesGeometry V g) (hc : Calibrated g)
    (n k : ℕ) (j : Word k) (η : Word n) :
    g.events k j n η = rootedEventPosition g.transport n k j η := by
  have hu := (calibrated_iff g).mp hc
  induction n generalizing k with
  | zero => cases η; exact hg.origin k j
  | succ n ih =>
    rw [← firstWord_splitFirst n η, affine_update hg, hu, ih]
    simp only [rootedEventPosition, splitFirst_firstWord]

/-- For arbitrary geometries sharing the window and ordered tangent map,
all remaining freedom is detected by the one-step positions at all roots. -/
theorem one_step_complete (hg : RealizesGeometry V g) (hh : RealizesGeometry V h)
    (hi : g.tangent = h.tangent) :
    g = h ↔ ∀ k j μ, g.events k j 1 ((),μ) = h.events k j 1 ((),μ) := by
  constructor
  · rintro rfl
    exact fun _ _ _ => rfl
  intro hone
  have ht := transport_unique hg hh hi
  have he : g.events = h.events := by
    funext k j n η
    induction n generalizing k with
    | zero =>
      cases η
      exact (hg.origin k j).trans (hh.origin k j).symm
    | succ n ih =>
      rw [← firstWord_splitFirst n η, affine_update hg, affine_update hh, hone, ht, ih]
  calc
    g = (⟨g.events, g.tangent, g.transport⟩ : EventRepresentation) := rfl
    _ = (⟨h.events, h.tangent, h.transport⟩ : EventRepresentation) := by rw [he, hi, ht]
    _ = h := rfl

theorem representation_unique (hg : RealizesGeometry V g) (hh : RealizesGeometry V h)
    (hi : g.tangent = h.tangent) (cg : Calibrated g) (ch : Calibrated h) : g = h := by
  apply (one_step_complete hg hh hi).mpr
  intro k j μ
  exact ((calibrated_iff g).mp cg k j μ).trans ((calibrated_iff h).mp ch k j μ).symm

theorem unique_realization (hg : RealizesGeometry V g) (cg : Calibrated g) :
    ∃! h : EventRepresentation, RealizesGeometry V h ∧
      h.tangent = g.tangent ∧ Calibrated h := by
  refine ⟨g, ⟨hg, rfl, cg⟩, ?_⟩
  rintro h ⟨hh,hi,ch⟩
  exact representation_unique hh hg hi ch cg

/-- Necessary and sufficient for any competitor with this ordered embedding. -/
theorem calibration_exact (hg : RealizesGeometry V g) (cg : Calibrated g)
    (hh : RealizesGeometry V h) (hi : h.tangent = g.tangent) :
    Calibrated h ↔ h = g := by
  constructor
  · exact fun ch => representation_unique hh hg hi ch cg
  · rintro rfl
    exact cg

theorem all_intervals (hg : RealizesGeometry V g) (hh : RealizesGeometry V h)
    (hi : g.tangent = h.tangent) (cg : Calibrated g) (ch : Calibrated h)
    (k : ℕ) (j : Word k) (n : ℕ) (y : EventPoint) :
    geometricIntervalComponents g k j n y = geometricIntervalComponents h k j n y :=
  congrArg (fun u => geometricIntervalComponents u k j n y)
    (representation_unique hg hh hi cg ch)

/-- An admissible arc column is supplied without an event query. The ordered
tangent convention is explicit. This predicate contains no rooted path sum. -/
def FitsColumn (C : ParentRecovery.Column) (g : EventRepresentation) : Prop :=
  ∃ p : ArcFamily.Arc, ParentRecovery.column p = C ∧
    RealizesGeometry (ArcFamily.parent p) g ∧
    g.tangent = (fun _ _ => ArcFamily.tangent p) ∧ Calibrated g

theorem column_exists_unique (C : ParentRecovery.Column)
    (hC : ∃ p : ArcFamily.Arc, ParentRecovery.column p = C) :
    ∃! g : EventRepresentation, FitsColumn C g := by
  obtain ⟨p,hp⟩ := hC
  refine ⟨ArcFamily.geometry p, ⟨p,hp,ArcFamily.realizes_geometry p,rfl,arc_calibrated p⟩, ?_⟩
  rintro h ⟨q,hq,hh,hi,ch⟩
  have he : q = p := ParentRecovery.parameter_unique (hq.trans hp.symm)
  subst q
  exact representation_unique hh (ArcFamily.realizes_geometry p) hi ch (arc_calibrated p)

/-- The raw data are full complex operators at each history, with their relative
phases. The ordered identification is fixed, while the real transports, paths
and intervals are all determined by the conclusions. -/
theorem system_unique (hv : UnitaryDirections V) (hg : RealizesGeometry V g)
    (cg : Calibrated g) :
    ∃! W : ParentDirections × EventRepresentation, UnitaryDirections W.1 ∧
      (∀ k j, closedColumn (W.1 k j) = closedColumn (V k j)) ∧
      RealizesGeometry W.1 W.2 ∧ W.2.tangent = g.tangent ∧ Calibrated W.2 := by
  refine ⟨(V,g), ⟨hv, fun _ _ => rfl, hg, rfl, cg⟩, ?_⟩
  rintro ⟨U,h⟩ ⟨hu,hcol,hh,hi,ch⟩
  have hUV : U = V := by
    funext k j
    exact ParentRecovery.parent_unique (hu k j) (hv k j) (hcol k j)
  subst U
  exact Prod.ext rfl (representation_unique hh hg hi ch cg)

end
end PalomarChallenge.Part9Draft.RecordGeometry
