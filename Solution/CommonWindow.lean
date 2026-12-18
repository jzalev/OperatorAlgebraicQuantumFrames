module
public import Solution.JointRecordSpectrum
public import Solution.ConditionedClass
public import Solution.PairedPlanes
public import Solution.SectorIdentity
public import Solution.ZeroCompression
@[expose] public section

/-!
# The same ordered window for the three comparisons

All statements below use the supplied algebraic definitions. The unique
label comes from the six-face class. The comparison is specialized to that
label. No uniqueness of a lift of the group action is needed or asserted.
-/
namespace PalomarChallenge.Part9Draft.CommonWindow
open Part8Draft ArcFamily GaugeStatements RecordGeometry GramRecovery MeasurementRecovery
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Three input operators tested on the temporal line. The sum does not
specify a spatial partner or read any event coordinates. -/
def reading (V : ParentDirections) (k : ℕ) (j : Word k) : ℝ :=
  ∑ s : Fin 3, (Matrix.trace (pauliLine σt * rightGram V k j σt s.succ)).re

/-- The measured excitation and every projection belong to the same family. -/
def weight (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : ℝ :=
  (hsLength (act c.val (act (windowDefect V k j σx σy) (pauliUnit σt σz)))) ^ 2

theorem weight_eq (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) :
    weight V k j c = SectorIdentity.contribution V k j c := by
  have h : pauliUnit 0 3 = SectorIdentity.temporalZ := by
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (pauliUnit 0 3) =
      markedPauliCoordinates (markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit 0 3))
    rw [pauliUnit_entry, StarAlgEquiv.apply_symm_apply]
    rfl
  rw [weight, show σt = 0 from rfl, show σz = 3 from rfl, h]
  rfl

theorem source_sectors (p : Arc) (k : ℕ) (j : Word k) :
    (intrinsicSource (parent p) k j 0 0)^2 =
      ∑ c : TypeAt (parent p) k j, weight (parent p) k j c := by
  simp_rw [weight_eq]
  exact (SectorIdentity.source_sector_identity p k j 0 ()).1

theorem source_sector_unique (p : Arc) (k : ℕ) (j : Word k) :
    ∃! c : TypeAt (parent p) k j, 0 < weight (parent p) k j c := by
  simp_rw [weight_eq]
  exact SectorIdentity.unique_contributor p k j

theorem ordered_unitary {V : ParentDirections} {g : EventRepresentation} (ho : Ordered V g) :
    UnitaryDirections V := by
  obtain ⟨p, rfl, _⟩ := ordered_parameter ho
  exact parent_unitary p

/-- Among ordered arc representations, equal readings on any two selected
windows imply identity of every parent and the full event representation. -/
theorem from_reading {U V : ParentDirections} {g h : EventRepresentation}
    (og : Ordered U g) (oh : Ordered V h) (sg : Spectral U g) (sh : Spectral V h)
    (hg : RealizesGeometry U g) (hh : RealizesGeometry V h)
    {k l : ℕ} {j : Word k} {i : Word l} (e : reading U k j = reading V l i) :
    U = V ∧ g = h := by
  obtain ⟨p,rfl,hg'⟩ := ordered_parameter og
  obtain ⟨q,rfl,hh'⟩ := ordered_parameter oh
  have hpq : p = q := arc_of_temporalReading
    ((temporalReading_trace (parent p) k j).trans
      (e.trans (temporalReading_trace (parent q) l i).symm))
  subst q
  exact ⟨rfl, representation_unique hg hh (hg'.trans hh'.symm)
    ((spectral_iff (parent_unitary p) _).mp sg) ((spectral_iff (parent_unitary p) _).mp sh)⟩

theorem arc_spectral (p : Arc) : Spectral (parent p) (geometry p) :=
  (spectral_iff (parent_unitary p) _).mpr (arc_calibrated p)

theorem reading_level (c : Level) (k : ℕ) (j : Word k) :
    c.val^2 = reading (parent (atLevel c)) k j * (8 - reading (parent (atLevel c)) k j) := by
  have ha := temporal_curvature (atLevel c) k j 0 ()
  rw [invariant c, temporalReading_trace] at ha
  exact ha

theorem spectral_tests (c : Level) (tests : Set (Operator (Fin 4)))
    (hc : CoherentRecords.Couples tests) :
    ∃! W : ParentDirections × EventRepresentation, Ordered W.1 W.2 ∧
      Spectral W.1 W.2 ∧ RealizesGeometry W.1 W.2 ∧
      ∀ F ∈ tests, measured W.1 F = measured (parent (atLevel c)) F := by
  refine ⟨(parent (atLevel c),geometry (atLevel c)), ⟨ordered_level c,
    arc_spectral _,realizes_geometry _,fun _ _ => rfl⟩,?_⟩
  rintro ⟨U,g⟩ ⟨ho,hs,hg,hd⟩
  have eq := pair_from_tests (U := U) (g := g) hc ho (ordered_level c)
    ((spectral_iff (ordered_unitary ho) g).mp hs) (arc_calibrated _) hg (realizes_geometry _) hd
  exact Prod.ext eq.1 eq.2

theorem spectral_columns (p : Arc) :
    ∃! W : ParentDirections × EventRepresentation, UnitaryDirections W.1 ∧
      (∀ k j, closedColumn (W.1 k j) = closedColumn (parent p k j)) ∧
      RealizesGeometry W.1 W.2 ∧ W.2.tangent = (geometry p).tangent ∧ Spectral W.1 W.2 := by
  refine ⟨(parent p,geometry p), ⟨parent_unitary p, fun _ _ => rfl, realizes_geometry p,
    rfl, arc_spectral p⟩,?_⟩
  rintro ⟨U,g⟩ ⟨hu,hcol,hg,hi,hs⟩
  have e : U = parent p := by
    funext k j
    exact ParentRecovery.parent_unique (hu k j) (parent_unitary p k j) (hcol k j)
  subst U
  exact Prod.ext rfl (representation_unique hg (realizes_geometry p) hi
    ((spectral_iff (parent_unitary p) _).mp hs) (arc_calibrated p))

def Partner (V : ParentDirections) (s : Fin 4) : Prop :=
  s ≠ σt ∧ ∀ k j, 0 < (Matrix.trace (pauliLine σt * rightGram V k j σt s)).re

theorem partner_iff (p : Arc) (s : Fin 4) :
    Partner (parent p) s ↔ s = 3 := by
  constructor
  · rintro ⟨hs,h⟩
    have hm := h 0 ()
    rw [show σt = 0 from rfl, ← temporal_entry_trace, temporal_positive_iff p 0 () s hs, temporal_profile] at hm
    exact hm.resolve_left hs
  · rintro rfl
    refine ⟨by decide, fun k j => ?_⟩
    rw [show σt = 0 from rfl, ← temporal_entry_trace, temporal_positive_iff p k j 3 (by decide), temporal_profile]
    exact Or.inr rfl

theorem selected_class (p : Arc) (s : Fin 4) (hs : Partner (parent p) s)
    (k : ℕ) (j : Word k) :
    ConditionedClass.picked (ConditionedClass.signature (parent p) k j) 0 = {0,s} ∧
    pauliLine 0 + windowLeft s * pauliLine 0 * windowLeft s = plane (parent p) k j := by
  rw [(partner_iff p s).mp hs, ConditionedClass.actual_temporal_class,
    PairedPlanes.exchange_temporal 3 |>.2, plane_recovered]
  exact ⟨rfl,rfl⟩

/-- Conditioning selects the partner before the lift is chosen. -/
theorem selected_comparison (p : Arc) :
    ∃! s : Fin 4, Partner (parent p) s ∧
      ∃ M : Matched.MarkedComparison (parent p) s,
        Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M := by
  obtain ⟨S,r,V,g,rfl,_,_,_,_,_,_,ha⟩ := (phase_challenge p ℕ).2
  exact ⟨3,⟨(partner_iff p 3).mpr rfl,ha 3 (by decide)⟩,
    fun s hs => (partner_iff p s).mp hs.1⟩

end
end PalomarChallenge.Part9Draft.CommonWindow
