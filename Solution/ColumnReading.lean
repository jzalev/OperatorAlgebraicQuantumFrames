module
public import Solution.OrderedReading
@[expose] public section
/-! The selected column test reads the coefficients of the ordered tangent
directly from the input matrix. No competitor supplies a comparison with
the witness tangent. The rule is for the specified Pauli representatives. -/
namespace PalomarChallenge.Part9Draft.MeasurementRecovery
open Part8Draft ArcFamily OrderedReading
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

def readAxes (U : WindowOperator) := let z := Matrix.trace (pauliUnit σx σy * U); orderedAxes z.re z.im

theorem matrix_element (U : WindowOperator) :
    Matrix.trace (pauliUnit σx σy * U) = coefficient U 1 2 := by
  have he (X : WindowOperator) : Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
    simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] using
      markedPauliCoordinates_pairing (1 : WindowOperator) X
  rw [← he, map_mul, pauliUnit_entry, Matrix.trace_single_mul, one_smul]
  rfl

theorem read_axes (p : Arc) (k : ℕ) (j : Word k) :
    readAxes (parent p k j) = orderedAxes p.A p.B := by
  simp [readAxes,matrix_element,coefficient_value]

theorem read_iff (p : Arc) (g : EventRepresentation) :
    (∀ k j v, g.tangent k j v = ∑ i, (v i : ℂ) • readAxes (parent p k j) i) ↔
      Reads (parent p) g.tangent := by
  rw [reads_iff]
  constructor
  · intro h
    funext k j
    apply LinearMap.ext
    intro v
    rw [h, read_axes]
    exact (tangent_form p v).symm
  · intro h k j v
    rw [h, read_axes]
    exact tangent_form p v

theorem unique_column_reading (p : Arc) :
    ∃! W : ParentDirections × EventRepresentation, UnitaryDirections W.1 ∧
      (∀ k j, closedColumn (W.1 k j) = closedColumn (parent p k j)) ∧
      RealizesGeometry W.1 W.2 ∧
      (∀ k j v, W.2.tangent k j v = ∑ i, (v i : ℂ) • readAxes (W.1 k j) i) ∧
      RecordGeometry.Spectral W.1 W.2 := by
  have eq (U : ParentDirections) (hu : UnitaryDirections U)
      (h : ∀ k j, closedColumn (U k j) = closedColumn (parent p k j)) : U = parent p :=
    funext fun k => funext fun j => ParentRecovery.parent_unique (hu k j) (parent_unitary p k j) (h k j)
  obtain ⟨⟨U,g⟩,⟨hu,hc,hg,hr,hs⟩,uniq⟩ := unique_from_columns p
  change UnitaryDirections U at hu
  have e := eq U hu hc
  subst U
  refine ⟨(parent p,g),⟨hu,hc,hg,(read_iff p g).mpr hr,hs⟩,?_⟩
  rintro ⟨V,a⟩ ⟨hv,hc',ha,hr',hs'⟩
  have e := eq V hv hc'
  subst V
  exact uniq (parent p,a) ⟨hv,hc',ha,(read_iff p a).mp hr',hs'⟩
end
end PalomarChallenge.Part9Draft.MeasurementRecovery
