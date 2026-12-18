module
public import Solution.ArcTypeCount
@[expose] public section

/-!
# The intrinsic temporal source resolved into the actual retained types

For any unitary family the D053 central resolution splits the squared
Hilbert–Schmidt length of every defect image. For the arc, one Pauli
matrix unit on the xy face gives exactly the square of the temporal
source. The terms depend on the window and its actual type projections.
They involve no preparation, occupation numbers or event coordinates.
-/

namespace PalomarChallenge.Part9Draft.SectorIdentity
open Part8Draft ArcFamily SpatialDefectSource
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

/-- Parseval's identity on an actual D052 defect image. The sum is over
the selected D053 projections themselves, including any degeneracies. -/
theorem defect_resolution (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) (hμν : μ < ν) (X : WindowOperator) :
    (∑ c : TypeAt V k j,
      (hsLength (act c.val (act (windowDefect V k j μ ν) X)))^2) =
      (hsLength (act (windowDefect V k j μ ν) X))^2 := by
  let Y := act (windowDefect V k j μ ν) X
  obtain ⟨hproj, _, _, _, hfix⟩ := derived_type_resolution V hV k j
  have hsum : (∑ c : TypeAt V k j, act c.val Y) = Y := by
    rw [Finset.sum_coe_sort (retainedTypes V k j) (fun P => act P Y)]
    rw [← act_sum _ (fun P => P) Y]
    exact hfix μ ν hμν X
  have h : (∑ c : TypeAt V k j, pairing (act c.val Y) Y) = pairing Y Y := by
    unfold pairing
    rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Matrix.conjTranspose_sum, hsum]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← pairing_self_eq_hsLength_sq]
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro c _
  rw [projection_overlap _ (hproj c), pairing_self_eq_hsLength_sq]

/-- The window matrix whose normalized Pauli coordinates have a single
unit entry in the temporal row and the z column. -/
def temporalZ : WindowOperator :=
  markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit 0 3)

/-- The particular D052 defect excitation used below. -/
def excitation (V : ParentDirections) (k : ℕ) (j : Word k) : WindowOperator :=
  act (windowDefect V k j 1 2) temporalZ

/-- On this arc the measured amplitude accounts for the full matrix.
There is no residual component orthogonal to the tested matrix unit. -/
theorem excitation_coordinates (p : Arc) (k : ℕ) (j : Word k) :
    markedPauliCoordinates (excitation (parent p) k j) =
      Matrix.single 0 3 (defectAmplitude (windowDefect (parent p) k j) 1 2 3) := by
  have hd := (pauli_face p k j ⟨(1,2), by decide⟩).trans
    (BoundaryV2.spatialSwapPlaquette_isDiagonal _ _)
  change markedPauliCoordinates
    (plaquette (childWindow (parent p) k j 1) (childWindow (parent p) k j 2)) = _ at hd
  have h : ∃ c : ℂ, markedPauliCoordinates (excitation (parent p) k j) =
      c • BoundaryV2.boundaryMatrixUnit 0 3 := by
    unfold excitation temporalZ windowDefect plaquetteDefect
    rw [act_sub, act_one, barred_apply]
    simp only [adjointAction, map_sub, map_mul, ← Matrix.star_eq_conjTranspose, map_star,
      hd, StarAlgEquiv.apply_symm_apply]
    change ∃ c : ℂ, BoundaryV2.adjointAction (Matrix.diagonal _)
      (BoundaryV2.boundaryMatrixUnit 0 3) - BoundaryV2.boundaryMatrixUnit 0 3 =
      c • BoundaryV2.boundaryMatrixUnit 0 3
    rw [BoundaryV2.adjointAction_diagonal_boundaryMatrixUnit]
    have hs (z : ℂ) : ∃ c : ℂ,
        z • BoundaryV2.boundaryMatrixUnit 0 3 - BoundaryV2.boundaryMatrixUnit 0 3 =
        c • BoundaryV2.boundaryMatrixUnit 0 3 :=
      ⟨z - 1, by rw [sub_smul, one_smul]⟩
    exact hs _
  obtain ⟨c,hc⟩ := h
  change _ = Matrix.single 0 3 (markedPauliCoordinates (excitation (parent p) k j) 0 3)
  rw [hc]
  ext a b
  simp [BoundaryV2.boundaryMatrixUnit, Matrix.single_apply, Matrix.smul_apply]

/-- The xy defect has squared length r² in the original window coordinates. -/
theorem excitation_value (p : Arc) (k : ℕ) (j : Word k) :
    (hsLength (excitation (parent p) k j))^2 = (r p)^2 := by
  have ha := plane_amplitudes p k j 0
  change ‖defectAmplitude (windowDefect (parent p) k j) 1 2 3‖ = r p at ha
  apply Complex.ofReal_injective
  rw [← pairing_self_eq_hsLength_sq, ← markedPauliCoordinates_pairing,
      excitation_coordinates, Matrix.conjTranspose_single, Matrix.single_mul_single_same]
  simp [Matrix.trace, Matrix.diag, Matrix.single_apply,
    Complex.conj_mul', ha]

/-- One squared length per actual retained sector. -/
def contribution (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : ℝ :=
  (hsLength (act c.val (excitation V k j)))^2

theorem contribution_nonneg (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) :
    0 ≤ contribution V k j c := sq_nonneg _

/-- The same parent supplies the signed source, all projections in the
sector sum and the curvature at every continuation. -/
theorem source_sector_identity (p : Arc) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    (intrinsicSource (parent p) k j 0 0)^2 =
        (∑ c : TypeAt (parent p) k j, contribution (parent p) k j c) ∧
    (∑ c : TypeAt (parent p) k j, contribution (parent p) k j c) =
        (leafScalar (geometry p) k j L η)^2 / 4 ∧
    0 < (∑ c : TypeAt (parent p) k j, contribution (parent p) k j c) := by
  have hsum : (∑ c : TypeAt (parent p) k j, contribution (parent p) k j c) = (r p)^2 :=
    (defect_resolution _ (parent_unitary p) k j 1 2 (by decide) temporalZ).trans
      (excitation_value p k j)
  unfold intrinsicSource sourceCoefficients
  rw [ArcFamily.source_value, hsum, ArcFamily.scalar]
  exact ⟨by simp, by ring, pow_pos (rpos p) _⟩

/-- At least one retained sector responds to this fixed excitation.
This is a positivity statement for a matrix image, independent of any
regional count in a prepared state. -/
theorem positive_contribution (p : Arc) (k : ℕ) (j : Word k) :
    ∃ c : TypeAt (parent p) k j, 0 < contribution (parent p) k j c := by
  by_contra! h
  exact (source_sector_identity p k j 0 ()).2.2.not_ge (Finset.sum_nonpos fun c _ => h c)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The actual sector containing the ordered temporal-to-z matrix unit
acquires its opposite orientation precisely at the endpoint. -/
def sourceCells (p : Arc) : Finset BoundaryV2.SwapTableCell :=
  if 2 * r p = 4 then {(0,3), (3,0)} else {(0,3)}

theorem source_row (p : Arc) :
    BoundaryV2.swapPhaseCellProjector (sourceCells p) ∈ activeRows p := by
  by_cases h : 2 * r p = 4
  · rw [sourceCells, ite_eq_left h]
    exact at_peak p h (0,3) (by decide)
  · rw [sourceCells, ite_eq_right h, rows p false (by simp [h]),
        ← (classes (0,3) (by decide)).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩))

/-- This is a member of the original `TypeAt` subtype. -/
def sourceType (p : Arc) (k : ℕ) (j : Word k) : TypeAt (parent p) k j :=
  (typeAtEquivRows p k j).symm ⟨_, source_row p⟩

theorem sourceType_coordinates (p : Arc) (k : ℕ) (j : Word k) :
    sectorCoordinates (sourceType p k j).val =
    BoundaryV2.swapPhaseCellProjector (sourceCells p) :=
  congrArg Subtype.val ((typeAtEquivRows p k j).apply_symm_apply ⟨_,source_row p⟩)

theorem source_row_rank (p : Arc) (k : ℕ) (j : Word k) :
    (sectorCoordinates (sourceType p k j).val).rank = if 2 * r p = 4 then 2 else 1 := by
  rw [sourceType_coordinates, BoundaryV2.swapPhaseCellProjector_rank, sourceCells]
  split <;> decide

/-- The same rank statement on the original retained projection. -/
theorem sourceType_rank (p : Arc) (k : ℕ) (j : Word k) :
    (sourceType p k j).val.rank = if 2 * r p = 4 then 2 else 1 := by
  rw [← sectorCoordinates_rank, source_row_rank]

private def cell : SourceOperator := twoSided (pauliLine 0) (pauliLine 3)

private theorem pauli_diagonal (s : Fin 4) :
    markedPauliCoordinates (pauliLine s) = Matrix.single s s 1 :=
  BoundaryV2.boundaryInPauliCoordinates_pauliLine s

private theorem source_contains_cell (p : Arc) (k : ℕ) (j : Word k) :
    (sourceType p k j).val * cell = cell := by
  have hc : sectorCoordinates cell = Matrix.single (0,3) (0,3) 1 := by
    rw [cell, sectorCoordinates_twoSided, pauli_diagonal, pauli_diagonal,
        BoundaryV2.twoSided, Matrix.transpose_single]
    simpa only [one_mul] using Matrix.single_kronecker_single
      (0 : Fin 4) (0 : Fin 4) (3 : Fin 4) (3 : Fin 4) (1 : ℂ) 1
  apply (show Function.Injective sectorCoordinates from sectorCoordinates.injective)
  rw [map_mul, hc, sourceType_coordinates, BoundaryV2.swapPhaseCellProjector]
  have hi : (0,3) ∈ sourceCells p := by unfold sourceCells; split <;> decide
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases h : (0,3) = i
  · subst i
    rw [ite_eq_left hi, one_mul]
  · simp [h]

private theorem cell_fixes (p : Arc) (k : ℕ) (j : Word k) :
    act cell (excitation (parent p) k j) = excitation (parent p) k j := by
  apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
  rw [cell, act_twoSided, map_mul, map_mul, pauli_diagonal, pauli_diagonal,
    excitation_coordinates, Matrix.single_mul_single_same, Matrix.single_mul_single_same,
    one_mul, mul_one]

theorem sourceType_fixes (p : Arc) (k : ℕ) (j : Word k) :
    act (sourceType p k j).val (excitation (parent p) k j) = excitation (parent p) k j := by
  have h := congrArg (fun A => act A (excitation (parent p) k j)) (source_contains_cell p k j)
  simpa only [act_mul, cell_fixes] using h

theorem source_contribution (p : Arc) (k : ℕ) (j : Word k) :
    contribution (parent p) k j (sourceType p k j) = (r p)^2 := by
  rw [contribution, sourceType_fixes, excitation_value]

theorem other_contribution (p : Arc) (k : ℕ) (j : Word k) (c : TypeAt (parent p) k j)
    (hne : c ≠ sourceType p k j) : contribution (parent p) k j c = 0 := by
  have h := (derived_type_resolution _ (parent_unitary p) k j).2.1 c _ hne
  have hz : act c.val (excitation (parent p) k j) = 0 := by
    rw [← sourceType_fixes p k j, ← act_mul, h]
    ext a b
    simp [act]
  simp [contribution, hz, hsLength, pairing]

/-- A positivity test identifies this retained projection without naming a sector. -/
theorem positive_iff_sourceType (p : Arc) (k : ℕ) (j : Word k) (c : TypeAt (parent p) k j) :
    0 < contribution (parent p) k j c ↔ c = sourceType p k j := by
  constructor
  · intro hc
    by_contra hn
    rw [other_contribution p k j c hn] at hc
    exact lt_irrefl _ hc
  · rintro rfl
    rw [source_contribution]
    exact pow_pos (rpos p) _

/-- Precisely one retained type has a positive contribution. At the
endpoint the type has two Pauli matrix units but is still just one type. -/
theorem unique_contributor (p : Arc) (k : ℕ) (j : Word k) :
    ∃! c : TypeAt (parent p) k j, 0 < contribution (parent p) k j c := by
  exact ⟨sourceType p k j, (positive_iff_sourceType p k j _).mpr rfl,
    fun c hc => (positive_iff_sourceType p k j c).mp hc⟩

end
end PalomarChallenge.Part9Draft.SectorIdentity
