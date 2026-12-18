module
public import Solution.MeasurementRecovery
public import Solution.PairedPlanes
public import Solution.JointRecordSpectrum
@[expose] public section

/-!
# Reading the ordered tangent from the Pauli window

In fixed normalized Pauli coordinates, one entry of the parent has positive
imaginary part. Its input and output lines order the complementary pair.
The six face signatures distinguish the partner of the temporal line.
The tangent prescription below uses just these readings and the existing
left Pauli action. It does not ask for a scale, rotation or phase parameter.

The theorem identifies the witness and the unique solution **of this
prescription**. It makes no uniqueness claim among arbitrary tangent rules
or under independent rephasings of the Pauli representatives.
-/

namespace PalomarChallenge.Part9Draft.OrderedReading
open Part8Draft ArcFamily MeasurementRecovery PairedPlanes GramRecovery
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In the parent matrix the input is the column and the outcome is the row. -/
def coefficient (U : WindowOperator) (i o : Fin 4) : ℂ :=
  markedPauliCoordinates U o i

abbrev Labels := Fin 4 × Fin 4 × Fin 4

/-- An ordered triple of labels read from the parent and its faces.
Its components are the input, outcome, and the non-temporal partner. -/
def Identifies (V : ParentDirections) (k : ℕ) (j : Word k) (m : Labels) : Prop :=
  0 < (coefficient (V k j) m.1 m.2.1).im ∧
    m.2.2 ≠ 0 ∧ MatchesTemporal V k j m.2.2

theorem coefficient_value (p : Arc) (k : ℕ) (j : Word k) :
    coefficient (parent p k j) 1 2 = (p.A : ℂ) + p.B * Complex.I := by
  change markedPauliCoordinates (parent p 0 ()) 2 1 = _
  rw [ColumnBridge.parent_pauli]
  rfl

theorem input_outcome (p : Arc) (k : ℕ) (j : Word k) (i o : Fin 4) :
    0 < (coefficient (parent p k j) i o).im ↔ i = 1 ∧ o = 2 := by
  change 0 < (markedPauliCoordinates (parent p 0 ()) o i).im ↔ _
  rw [ColumnBridge.parent_pauli]
  fin_cases i <;> fin_cases o <;> norm_num [ColumnBridge.swap,phase,p.hb]

theorem identifies_iff (p : Arc) (k : ℕ) (j : Word k) (m : Labels) :
    Identifies (parent p) k j m ↔ m = (1,2,3) := by
  rcases m with ⟨i,o,s⟩
  simp only [Identifies,input_outcome,temporal_profile,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨hi,ho⟩,hs,h⟩
    exact ⟨hi,ho,h.resolve_left hs⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨⟨rfl,rfl⟩,by decide,Or.inr rfl⟩

theorem labels_unique (p : Arc) (k : ℕ) (j : Word k) :
    ∃! m : Labels, Identifies (parent p) k j m :=
  ⟨(1,2,3), (identifies_iff p k j _).mpr rfl, fun _ => (identifies_iff p k j _).mp⟩

/-- These quadratures use the actual phase of left Pauli multiplication.
The phase of the window entry itself supplies both real coefficients
of the final diagonal operator. -/
def axes (s : Fin 4) (z : ℂ) : Fin 4 → WindowOperator :=
  let J := windowLeft s
  let P := pauliLine 0
  ![P, P * J + J * P, Complex.I • (J * P - P * J),
    (-1 / (z.im : ℂ)) • P + ((z.re : ℂ) / z.im) • (J * P * J)]

private theorem temporal_products (s : Fin 4) :
    pauliLine 0 * windowLeft s = pauliUnit 0 s ∧
    windowLeft s * pauliLine 0 = pauliUnit s 0 := by
  have h : pauliLine 0 * windowLeft s = (windowLeft s)ᴴ * pauliLine s := by
    rw [left_selfadjoint, ← (exchange_temporal s).2,
      ← mul_assoc, ← mul_assoc, left_involutive, one_mul]
  have adj : (pauliLine 0)ᴴ = pauliLine 0 := by
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (pauliLine 0)ᴴ = markedPauliCoordinates (pauliLine 0)
    rw [← Matrix.star_eq_conjTranspose, map_star, ColumnBridge.line_pauli,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  have h0 : pauliLine 0 * windowLeft s = pauliUnit 0 s := by
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (pauliLine 0 * windowLeft s) = markedPauliCoordinates (pauliUnit 0 s)
    rw [h, ColumnBridge.orientation, pauliUnit_entry]
  refine ⟨h0,?_⟩
  have h1 : windowLeft s * pauliLine 0 = (pauliUnit 0 s)ᴴ := by
    rw [← h0, Matrix.conjTranspose_mul, left_selfadjoint, adj]
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (windowLeft s * pauliLine 0) = markedPauliCoordinates (pauliUnit s 0)
  rw [h1, ← Matrix.star_eq_conjTranspose, map_star, pauliUnit_entry,
    Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one, pauliUnit_entry]

theorem axes_eq (p : Arc) (k : ℕ) (j : Word k) {m : Labels}
    (h : Identifies (parent p) k j m) :
    axes m.2.2 (coefficient (parent p k j) m.1 m.2.1) = orderedAxes p.A p.B := by
  rw [(identifies_iff p k j m).mp h]
  dsimp only
  rw [coefficient_value]
  unfold axes orderedAxes
  dsimp only
  rw [(exchange_temporal 3).2, (temporal_products 3).1, (temporal_products 3).2]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_im, Complex.I_re, Complex.add_re, Complex.mul_re, mul_one,
    mul_zero, zero_add, add_zero, sub_zero, smul_sub, neg_smul]
  rw [sub_eq_add_neg (Complex.I • pauliUnit 3 0), add_comm (Complex.I • pauliUnit 3 0)]
  rfl

/-- The label triple orders the components of a test vector before applying
the four operators. -/
def read (U : WindowOperator) (m : Labels) (v : EventPoint) : WindowOperator :=
  let L := axes m.2.2 (coefficient U m.1 m.2.1)
  (v 0 : ℂ) • L 0 + (v m.1 : ℂ) • L 1 + (v m.2.1 : ℂ) • L 2 + (v m.2.2 : ℂ) • L 3

theorem read_eq (p : Arc) (k : ℕ) (j : Word k) {m : Labels}
    (h : Identifies (parent p) k j m) (v : EventPoint) :
    read (parent p k j) m v = tangent p v := by
  unfold read
  rw [axes_eq p k j h, (identifies_iff p k j m).mp h, tangent_form, Fin.sum_univ_four]

/-- Express the tangent prescription using only the input operators. -/
def Reads (V : ParentDirections) (ι : RecordGeometry.Tangents) : Prop :=
  ∀ k j, ∃ m, Identifies V k j m ∧ ∀ v, ι k j v = read (V k j) m v

theorem reads_iff (p : Arc) (ι : RecordGeometry.Tangents) :
    Reads (parent p) ι ↔ ι = (geometry p).tangent := by
  constructor
  · intro h
    funext k j
    obtain ⟨m,hm,hv⟩ := h k j
    apply LinearMap.ext
    intro v
    exact (hv v).trans (read_eq p k j hm v)
  · rintro rfl k j
    obtain ⟨m,hm,_⟩ := labels_unique p k j
    exact ⟨m,hm,fun v => (read_eq p k j hm v).symm⟩

theorem tangent_unique (p : Arc) :
    ∃! ι : RecordGeometry.Tangents, Reads (parent p) ι :=
  ⟨(geometry p).tangent, (reads_iff p _).mpr rfl, fun _ => (reads_iff p _).mp⟩

/-- Replace equality to the witness tangent by the operator reading rule.
The one-hop values come from the joint spectrum on the selected effect. -/
theorem unique_spectral_reading (p : Arc) :
    ∃! g : EventRepresentation, RealizesGeometry (parent p) g ∧
      Reads (parent p) g.tangent ∧ RecordGeometry.Spectral (parent p) g := by
  simp_rw [reads_iff p]
  exact RecordGeometry.unique_spectral_arc p

/-- A competitor supplies neither the parameter nor a tangent comparison
with the witness. All blank recording columns are specified as operators.
Uniqueness is among realizations obeying the two stated reading rules. -/
theorem unique_from_columns (p : Arc) :
    ∃! W : ParentDirections × EventRepresentation,
      UnitaryDirections W.1 ∧
      (∀ k j, closedColumn (W.1 k j) = closedColumn (parent p k j)) ∧
      RealizesGeometry W.1 W.2 ∧ Reads W.1 W.2.tangent ∧ RecordGeometry.Spectral W.1 W.2 := by
  obtain ⟨g,⟨hg,hr,hs⟩,hu⟩ := unique_spectral_reading p
  refine ⟨(parent p,g),⟨parent_unitary p,fun _ _ => rfl,hg,hr,hs⟩,?_⟩
  rintro ⟨V,w⟩ ⟨hv,he,hw,hrw,hsw⟩
  have e : V = parent p := by
    funext k j
    exact ParentRecovery.parent_unique (hv k j) (parent_unitary p k j) (he k j)
  change RealizesGeometry V w at hw
  change Reads V w.tangent at hrw
  change RecordGeometry.Spectral V w at hsw
  subst V
  exact Prod.ext rfl (hu w ⟨hw,hrw,hsw⟩)

end
end PalomarChallenge.Part9Draft.OrderedReading
