module
public import Solution.SectorIdentity
public import Solution.ZeroCompression
public import Solution.MeasurementRecovery
@[expose] public section

/-!
# A separate preparation on the same recording operators

At the root take k = L = 0 and m = 1. Replace only the D033 input by
a density matrix ρ. The D054 inclusion, D055 compression, D056 comparison
and D058 count stay fixed. The temporal input gives exactly the submitted
formula. The z input is an additional preparation. At the endpoint
R = 4 it gives a nonzero count for the source type in any region
containing the root event. The theorem possible_iff quantifies over
input densities. It does not assert that the prescribed input evolves
into the z input.
-/

namespace PalomarChallenge.Part9Draft.PreparedRecord
open Part8Draft ArcFamily ColumnBridge MeasurementRecovery SectorIdentity
open scoped Matrix Kronecker BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Root D033 on four successive recording blocks, regrouped as in D054. -/
def record (V : ParentDirections) (ρ : WindowOperator) : Operator RecordIndex :=
  fun a b => Matrix.trace (continuation V 0 () 4 (recordWord a) * ρ *
    (continuation V 0 () 4 (recordWord b))ᴴ)

/-- Root D055 compression with the singleton indices suppressed. -/
def compressed (V : ParentDirections) (ρ : WindowOperator) : SourceOperator :=
  (retainedInclusion V 0 ())ᴴ * record V ρ * retainedInclusion V 0 ()

/-- Restore both singleton factors so the original D058 count applies verbatim. -/
def state (V : ParentDirections) (ρ : WindowOperator) :
    Operator (Word 0 × Copies SourceIndex 1) :=
  (1 : Operator Unit) ⊗ₖ (compressed V ρ ⊗ₖ (1 : Operator Unit))

def regional (V : ParentDirections) (ρ : WindowOperator) (c : TypeAt V 0 ())
    (x : EventQuery 0) (M : Set EventPoint) : ℂ :=
  Matrix.trace (state V ρ * regionalCount V 0 () c 0 () 0 1 x M)

theorem temporal_record (V : ParentDirections) :
    jointRecord V 0 () 0 1 =
      (1 : Operator Unit) ⊗ₖ (record V (pauliLine 0) ⊗ₖ (1 : Operator Unit)) := by
  ext ⟨⟨⟩,r,⟨⟩⟩ ⟨⟨⟩,s,⟨⟩⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, one_mul, mul_one]
  rcases r with ⟨⟨a,b⟩,c,d⟩
  rcases s with ⟨⟨e,f⟩,g,h⟩
  rfl

/-- Restore the exact D055 tensor shape for every prepared input before
specializing to the prescribed one. -/
theorem raw_prepared (V : ParentDirections) (ρ : WindowOperator) :
    let R := (1 : Operator (Word 0)) ⊗ₖ copyMap (retainedInclusion V 0 ()) 1
    Rᴴ * (show Operator (Word 0 × Copies RecordIndex 1) from
      (1 : Operator Unit) ⊗ₖ (record V ρ ⊗ₖ (1 : Operator Unit))) * R =
      state V ρ := by
  dsimp only
  rw [copyMap, copyMap]
  change (((1 : Operator Unit) ⊗ₖ
    (retainedInclusion V 0 () ⊗ₖ (1 : Operator Unit)))ᴴ *
    ((1 : Operator Unit) ⊗ₖ (record V ρ ⊗ₖ (1 : Operator Unit))) *
    ((1 : Operator Unit) ⊗ₖ (retainedInclusion V 0 () ⊗ₖ (1 : Operator Unit)))) = _
  simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]
  rfl

theorem temporal_raw (V : ParentDirections) :
    rawCarrierState V 0 () 0 () 0 1 = state V (pauliLine 0) := by
  rw [rawCarrierState, temporal_record]
  exact raw_prepared V (pauliLine 0)

private theorem root_carrier (V : ParentDirections) :
    carrierFrame V 0 () 0 () 1 = 1 := by
  simp [carrierFrame, rootPath, barred, twoSided, copyMap]

/-- On the prescribed input the prepared formula is the actual D056 joint state. -/
theorem temporal_state (V : ParentDirections) :
    state V (pauliLine 0) = jointState V 0 () 0 () 0 1 := by
  rw [jointState, temporal_raw, root_carrier, Matrix.one_kronecker_one]
  simp [adjointAction]

theorem temporal_regional (V : ParentDirections) (c : TypeAt V 0 ())
    (x : EventQuery 0) (M : Set EventPoint) :
    regional V (pauliLine 0) c x M = regionalValue V 0 () c 0 () 0 1 x M := by
  rw [regional, temporal_state]
  rfl

theorem regional_trace (V : ParentDirections) (ρ : WindowOperator) (c : TypeAt V 0 ())
    (x : EventQuery 0) (M : Set EventPoint) (hx : x () ∈ M) :
    regional V ρ c x M = Matrix.trace (compressed V ρ * c.val) := by
  have hproj : eventProjection 0 x M = (1 : Operator Unit) := by
    ext ⟨⟩ ⟨⟩
    simp [eventProjection, hx]
  rw [regional, regionalCount, countInFrame, root_carrier, hproj, state]
  simp only [adjointAction, Part8Draft.count, Matrix.one_mul,
    Matrix.conjTranspose_one, Matrix.mul_one, Matrix.kronecker_zero, add_zero]
  change Matrix.trace (((1 : Operator Unit) ⊗ₖ (compressed V ρ ⊗ₖ (1 : Operator Unit))) *
    ((1 : Operator Unit) ⊗ₖ (c.val ⊗ₖ (1 : Operator Unit)))) = _
  simp [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

theorem line_valid (μ : Fin 4) :
    IsProjection (pauliLine μ) ∧ Matrix.trace (pauliLine μ) = 1 := by
  refine ⟨⟨BoundaryV2.pauliLine_selfadjoint μ, by simp [pauliLine_product]⟩, ?_⟩
  have he : Matrix.trace (markedPauliCoordinates (pauliLine μ)) =
      Matrix.trace (pauliLine μ) := by
    simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul]
      using markedPauliCoordinates_pairing 1 (pauliLine μ)
  rw [← he, line_pauli]
  simp [Matrix.trace,Matrix.diag,Matrix.single_apply]

variable (p : Arc)

/-- At the prepared input only the first z block survives. -/
theorem z_block (μ : Fin 4) :
    recordedBlock (parent p 0 ()) μ * pauliLine 3 =
      if μ = 3 then pauliUnit 0 3 else 0 := by
  apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
  rw [map_mul, block_pauli, line_pauli]
  fin_cases μ <;> norm_num [pauliUnit_entry, ColumnBridge.swap]

theorem z_block_eq : recordedBlock (parent p 0 ()) 3 = pauliUnit 0 3 := by
  apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
  rw [block_pauli, pauliUnit_entry]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_four, ColumnBridge.swap]

private theorem after_z (μ : Fin 4) :
    recordedBlock (parent p 0 ()) μ * pauliUnit 0 3 =
      if μ = 0 then pauliUnit 0 3 else 0 := by
  have h : pauliLine 0 * pauliUnit 0 3 = pauliUnit 0 3 := by
    apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
    rw [map_mul, line_pauli, pauliUnit_entry, Matrix.single_mul_single_same, one_mul]
  nth_rw 1 [← h]
  rw [← Matrix.mul_assoc, root_block]
  split <;> simp [h]

def zttt : RecordIndex := ((3,0),(0,0))

theorem z_path (a : RecordIndex) :
    continuation (parent p) 0 () 4 (recordWord a) * pauliLine 3 =
      if a = zttt then pauliUnit 0 3 else 0 := by
  rcases a with ⟨⟨s,b⟩,c,d⟩
  let K := recordedBlock (parent p 0 ())
  change K d * (K c * (K b * (K s * 1))) * pauliLine 3 = _
  dsimp only [K]
  rw [Matrix.mul_one, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, z_block]
  by_cases hs : s = 3
  · subst s
    rw [ite_eq_left rfl, after_z]
    by_cases hb : b = 0
    · subst b
      rw [ite_eq_left rfl, after_z]
      by_cases hc : c = 0
      · subst c
        rw [ite_eq_left rfl, after_z]
        simp [zttt]
      · simp [hc,zttt]
    · simp [hb,zttt]
  · simp [hs,zttt]

theorem z_record :
    record (parent p) (pauliLine 3) = Matrix.single zttt zttt 1 := by
  have h : pauliUnit 0 3 * (pauliUnit 0 3)ᴴ = pauliLine 0 := by
    apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
    rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
      pauliUnit_entry, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
      one_mul, line_pauli]
  ext a b
  let K := fun a => continuation (parent p) 0 () 4 (recordWord a)
  have hρ := (line_valid 3).1
  change Matrix.trace (K a * pauliLine 3 * (K b)ᴴ) = _
  have e : K a * pauliLine 3 * (K b)ᴴ =
      (K a * pauliLine 3) * (K b * pauliLine 3)ᴴ := by
    rw [Matrix.conjTranspose_mul, hρ.1, ← Matrix.mul_assoc, Matrix.mul_assoc _ (pauliLine 3) (pauliLine 3),
      hρ.2]
  rw [e]
  dsimp only [K]
  rw [z_path, z_path]
  by_cases ha : a = zttt <;> by_cases hb : b = zttt <;>
    simp [ha,hb,h,(line_valid 0).2,Ne.symm]

theorem z_column_row (a : WindowIndex) :
    pauliColumn (parent p 0 ()) (3,0) a = pauliCoordinates 3 a := by
  have hk : recordedBlock (parent p 0 ()) 3 = (windowLeft 3)ᴴ * pauliLine 3 := by
    apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
    rw [z_block_eq, pauliUnit_entry, orientation]
  have he (b : WindowIndex) : closedColumn (parent p 0 ()) (3,b) a =
      ((windowLeft 3)ᴴ * pauliLine 3) b a := by
    exact congrArg (fun M : WindowOperator => M b a)
      (((closed_dilation _ (parent_unitary p 0 ())).2 3).trans hk)
  rw [pauliColumn, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, he]
  rcases a with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliCoordinates, pauliLine, rawOuter, Matrix.vecMulVec_apply, vec,
      Fintype.sum_prod_type, Fin.sum_univ_two, pauli, Matrix.one_apply, windowLeft,
      leftAction, twoSided, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply] <;> ring

def zCell : SourceOperator := twoSided (pauliLine 3) (pauliLine 0)

private theorem single_pullback {ι κ : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι κ ℂ) (i : ι) (a b : κ) :
    (Aᴴ * Matrix.single i i (1 : ℂ) * A) a b = star (A i a) * A i b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · simp [Matrix.mul_apply, Matrix.single_apply, Matrix.conjTranspose_apply, mul_ite]
  · intro j _ h
    simp [Matrix.mul_apply, Ne.symm h]
  · simp

theorem full_inclusion :
    (sourceInclusion (parent p 0 ()))ᴴ * record (parent p) (pauliLine 3) *
      sourceInclusion (parent p 0 ()) = zCell := by
  rw [z_record]
  ext a b
  rw [single_pullback, sourceInclusion, zttt, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.map_apply]
  dsimp only
  rw [z_column_row, z_column_row, temporal_column_row, temporal_column_row]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [pauliCoordinates, vec, zCell, twoSided, pauliLine, rawOuter, Matrix.vecMulVec_apply]
  ring_nf
  rw [inv_pow, show (Real.sqrt 2 : ℂ)^4 = 4 by
    rw [show 4 = (2:ℕ) * 2 from rfl, pow_mul, hsq]
    norm_num]
  ring

/-- The retained sector selected by the zttt record. -/
def zCells : Finset BoundaryV2.SwapTableCell :=
  if 2 * r p = 4 then {(0,3), (3,0)} else {(3,0)}

theorem z_row :
    BoundaryV2.swapPhaseCellProjector (zCells p) ∈ activeRows p := by
  by_cases h : 2 * r p = 4
  · rw [zCells, ite_eq_left h]
    exact at_peak p h (3,0) (by decide)
  · rw [zCells, ite_eq_right h, rows p false (by simp [h]),
        ← (classes (3,0) (by decide)).1]
    exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩))

def zType : TypeAt (parent p) 0 () :=
  (typeAtEquivRows p 0 ()).symm ⟨_, z_row p⟩

theorem zType_coordinates :
    sectorCoordinates (zType p).val = BoundaryV2.swapPhaseCellProjector (zCells p) :=
  congrArg Subtype.val ((typeAtEquivRows p 0 ()).apply_symm_apply ⟨_,z_row p⟩)

theorem zType_source : zType p = sourceType p 0 () ↔ 2 * r p = 4 := by
  have he : zType p = sourceType p 0 () ↔ zCells p = sourceCells p := by
    constructor
    · intro h
      exact projectors_injective ((zType_coordinates p).symm.trans
        ((congrArg (fun c : TypeAt (parent p) 0 () => sectorCoordinates c.val) h).trans
          (sourceType_coordinates p 0 ())))
    · intro h
      apply Subtype.ext
      apply (show Function.Injective sectorCoordinates from sectorCoordinates.injective)
      rw [zType_coordinates, h, sourceType_coordinates]
  rw [he, zCells, sourceCells]
  by_cases h : 2 * r p = 4 <;> simp [h]

theorem zType_contains_cell : (zType p).val * zCell = zCell := by
  have hc : sectorCoordinates zCell = Matrix.single (3,0) (3,0) 1 := by
    rw [zCell, sectorCoordinates_twoSided, line_pauli, line_pauli,
        BoundaryV2.twoSided, Matrix.transpose_single]
    simpa only [one_mul] using Matrix.single_kronecker_single
      (3 : Fin 4) (3 : Fin 4) (0 : Fin 4) (0 : Fin 4) (1 : ℂ) 1
  apply (show Function.Injective sectorCoordinates from sectorCoordinates.injective)
  rw [map_mul, hc, zType_coordinates, BoundaryV2.swapPhaseCellProjector]
  have hi : (3,0) ∈ zCells p := by unfold zCells; split <;> decide
  ext i j
  rw [Matrix.diagonal_mul]
  by_cases h : (3,0) = i
  · subst i
    rw [ite_eq_left hi, one_mul]
  · simp [h]

theorem zCell_valid : IsProjection zCell ∧ Matrix.trace zCell = 1 := by
  have ht := line_valid 0
  have hz := line_valid 3
  have hr : (pauliLine 0)ᵀ = pauliLine 0 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
      norm_num [pauliLine, vec, rawOuter, Matrix.vecMulVec_apply, pauli, Matrix.one_apply]
  rw [zCell, twoSided, hr]
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [Matrix.conjTranspose_kronecker, ht.1.1, hz.1.1]
  · rw [← Matrix.mul_kronecker_mul, ht.1.2, hz.1.2]
  · rw [Matrix.trace_kronecker, ht.2, hz.2, one_mul]

theorem support_fixes : typeSupport (parent p) 0 () * zCell = zCell := by
  have h : typeSupport (parent p) 0 () =
      ∑ c : TypeAt (parent p) 0 (), c.val := by
    rw [Finset.sum_coe_sort (retainedTypes (parent p) 0 ()) (fun P => P)]
    rfl
  rw [h, Finset.sum_mul, Finset.sum_eq_single (zType p)]
  · exact zType_contains_cell p
  · intro d _ hne
    have he := (derived_type_resolution (parent p) (parent_unitary p) 0 ()).2.1 d _ hne
    rw [← zType_contains_cell p, ← Matrix.mul_assoc, he, Matrix.zero_mul]
  · simp

/-- Restricting to the retained sectors preserves the entire rank-one state. -/
theorem compressed_z : compressed (parent p) (pauliLine 3) = zCell := by
  have hs := (derived_type_resolution (parent p) (parent_unitary p) 0 ()).2.2.1.1
  have hr := congrArg Matrix.conjTranspose (support_fixes p)
  rw [Matrix.conjTranspose_mul, zCell_valid.1.1, hs] at hr
  rw [compressed, retainedInclusion, Matrix.conjTranspose_mul, hs]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ _ (record _ _), Matrix.mul_assoc _ _ (sourceInclusion _),
    full_inclusion, support_fixes, hr]

/-- The restored one-carrier joint state is normalized and positive. -/
theorem state_z : (state (parent p) (pauliLine 3)).PosSemidef ∧
    Matrix.trace (state (parent p) (pauliLine 3)) = 1 := by
  rw [state, compressed_z]
  change ((1 : Operator Unit) ⊗ₖ (zCell ⊗ₖ (1 : Operator Unit))).PosSemidef ∧
    Matrix.trace ((1 : Operator Unit) ⊗ₖ (zCell ⊗ₖ (1 : Operator Unit))) = 1
  constructor
  · have hp := Matrix.posSemidef_conjTranspose_mul_self
      ((1 : Operator Unit) ⊗ₖ (zCell ⊗ₖ (1 : Operator Unit)))
    simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, zCell_valid.1.1,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, zCell_valid.1.2] using hp
  · simp [Matrix.trace_kronecker, zCell_valid.2]

/-- Exactly one actual retained sector has unit count in every region containing the root. -/
theorem regional_z (c : TypeAt (parent p) 0 ()) (x : EventQuery 0) (M : Set EventPoint)
    (hx : x () ∈ M) :
    regional (parent p) (pauliLine 3) c x M = if c = zType p then 1 else 0 := by
  rw [regional_trace _ _ _ _ _ hx, compressed_z, Matrix.trace_mul_comm]
  by_cases hc : c = zType p
  · rw [ite_eq_left hc, hc, zType_contains_cell, zCell_valid.2]
  · have he := (derived_type_resolution (parent p) (parent_unitary p) 0 ()).2.1 c _ hc
    rw [ite_eq_right hc, ← zType_contains_cell p, ← Matrix.mul_assoc, he, Matrix.zero_mul,
      Matrix.trace_zero]


theorem line_density (μ : Fin 4) :
    (pauliLine μ).PosSemidef ∧ Matrix.trace (pauliLine μ) = 1 := by
  have h := line_valid μ
  exact ⟨by simpa only [h.1.1, h.1.2] using
    Matrix.posSemidef_conjTranspose_mul_self (pauliLine μ), h.2⟩

/-- No occupied type is supplied. Its unit count identifies it among the
actual retained central projections of this same parent. -/
theorem unique_occupied (x : EventQuery 0) (M : Set EventPoint) (hx : x () ∈ M) :
    ∃! c : TypeAt (parent p) 0 (), regional (parent p) (pauliLine 3) c x M = 1 := by
  refine ⟨zType p, ?_, ?_⟩
  · dsimp only
    rw [regional_z p _ x M hx, ite_eq_left rfl]
  · intro c hc
    rw [regional_z p _ x M hx] at hc
    by_contra hn
    rw [ite_eq_right hn] at hc
    exact zero_ne_one hc

/-- The defect contribution and the unit count select the same sector exactly
at the endpoint. Away from it the two orientations belong to distinct types. -/
theorem occupied_contributor_iff (x : EventQuery 0) (M : Set EventPoint) (hx : x () ∈ M) :
    (∃ c : TypeAt (parent p) 0 (), 0 < contribution (parent p) 0 () c ∧
      regional (parent p) (pauliLine 3) c x M = 1) ↔
      leafScalar (geometry p) 0 () 0 () = 4 := by
  rw [scalar, ← zType_source]
  constructor
  · rintro ⟨c,hc,hr⟩
    have h := (positive_iff_sourceType p 0 () c).mp hc
    have hj := unique_occupied p x M hx
    have hz : regional (parent p) (pauliLine 3) (zType p) x M = 1 := by
      rw [regional_z p _ x M hx, ite_eq_left rfl]
    exact (hj.unique hz hr).trans h
  · intro he
    exact ⟨zType p, (positive_iff_sourceType p 0 () _).mpr he, by
      rw [regional_z p _ x M hx, ite_eq_left rfl]⟩

/-- At the peak the original blank-input record and the separate z preparation
give zero and unit count in the very same contributing sector. The source is
unchanged. This is a coincidence of sector labels, not a source law. -/
theorem endpoint_comparison (hp : 2 * r p = 4) :
    let V := parent p
    let x := (geometry p).events 0 () 0
    let c := sourceType p 0 ()
    intrinsicSource V 0 () 0 0 = -2 ∧
    contribution V 0 () c = 4 ∧
    regionalValue V 0 () c 0 () 0 1 x {0} = 0 ∧
    regional V (pauliLine 3) c x {0} = 1 := by
  dsimp only
  have hr : r p = 2 := by linarith
  have hx : (geometry p).events 0 () 0 () ∈ ({0} : Set EventPoint) :=
    (realizes_geometry p).origin 0 ()
  refine ⟨?_, ?_, EmptyCompression.regional_zero_all p 0 () _ 0 () 0 1 _ _, ?_⟩
  · rw [(EmptyCompression.source_without_occupation p 0 () 0 () 0 1 (by decide)).1, hr]
  · rw [source_contribution, hr]
    norm_num
  · rw [regional_z p _ _ _ hx, ite_eq_left ((zType_source p).mpr hp).symm]


/-! ## Arbitrary preparations and the opposite orientation

The source projection records the ordered pair (t,z), with the reverse
orientation added at the endpoint. On these two lines the full D054
isometry carries the matrix-unit projections to single record projections.
The first line requires a z in the third position, which is impossible
after the first recording block has reset the window to t.
-/

def ttzt : RecordIndex := ((0,0),(3,0))
def tCell : SourceOperator := twoSided (pauliLine 0) (pauliLine 3)

theorem t_inclusion :
    (sourceInclusion (parent p 0 ()))ᴴ * Matrix.single ttzt ttzt (1 : ℂ) *
      sourceInclusion (parent p 0 ()) = tCell := by
  ext a b
  rw [single_pullback, sourceInclusion, ttzt, Matrix.kroneckerMap_apply,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.map_apply]
  dsimp only
  rw [z_column_row, z_column_row, temporal_column_row, temporal_column_row]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [pauliCoordinates, vec, tCell, twoSided, pauliLine, rawOuter, Matrix.vecMulVec_apply]
  ring_nf
  rw [inv_pow, show (Real.sqrt 2 : ℂ)^4 = 4 by
    rw [show 4 = (2:ℕ) * 2 from rfl, pow_mul, hsq]
    norm_num]
  ring

/-- No norm is lost pulling back this record line. Orthogonality to
the image therefore has squared norm zero. -/
private theorem recover_single {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℂ) (hA : Aᴴ * A = 1) (i : ι) (B : Matrix κ κ ℂ)
    (hB : Matrix.trace B = 1) (h : Aᴴ * Matrix.single i i (1 : ℂ) * A = B) :
    A * B * Aᴴ = Matrix.single i i 1 := by
  let D := Matrix.single i i (1 : ℂ)
  let P := A * Aᴴ
  have hP : P * P = P := by
    unfold P
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]
  have hP' : Pᴴ = P := by simp [P]
  have hD : D * D = D := by simp [D,Matrix.single_mul_single_same]
  have hD' : Dᴴ = D := by simp [D]
  have htr : Matrix.trace (P * D) = 1 := by
    rw [← h] at hB
    exact (Matrix.trace_mul_cycle Aᴴ D A).symm.trans hB
  have htr' : Matrix.trace D = 1 := by simp [D, Matrix.trace, Matrix.diag, Matrix.single_apply]
  have ht : Matrix.trace (D * P * D) = 1 := by
    rw [Matrix.trace_mul_cycle D P D, hD, Matrix.trace_mul_comm, htr]
  have hzero : (1 - P) * D = 0 := by
    apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    have hQ : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hP,sub_self,sub_zero]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hD', hP',
      Matrix.mul_assoc, ← Matrix.mul_assoc (1 - P), hQ, ← Matrix.mul_assoc,
      Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hD, Matrix.trace_sub, ht, htr', sub_self]
  rw [Matrix.sub_mul,Matrix.one_mul,sub_eq_zero] at hzero
  have hd := congrArg Matrix.conjTranspose hzero
  rw [Matrix.conjTranspose_mul, hD', hP'] at hd
  rw [← h]
  change A * (Aᴴ * D * A) * Aᴴ = D
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ A Aᴴ]
  change P * D * P = D
  rw [← hzero, ← hd]

theorem source_cells_split :
    (sourceType p 0 ()).val = tCell + if 2 * r p = 4 then zCell else 0 := by
  have hc (a b : Fin 4) : sectorCoordinates (twoSided (pauliLine a) (pauliLine b)) =
      Matrix.single (a,b) (a,b) 1 := by
    rw [sectorCoordinates_twoSided, line_pauli, line_pauli,
        BoundaryV2.twoSided, Matrix.transpose_single]
    simpa only [one_mul] using Matrix.single_kronecker_single a a b b (1 : ℂ) 1
  apply (show Function.Injective sectorCoordinates from sectorCoordinates.injective)
  rw [map_add, sourceType_coordinates, BoundaryV2.swapPhaseCellProjector, tCell, hc,
    sourceCells]
  by_cases h : 2 * r p = 4
  · rw [ite_eq_left h, ite_eq_left h, zCell, hc]
    ext i j
    by_cases hi : i = (0,3)
    · subst i
      simp [Matrix.diagonal_apply, Matrix.single_apply, eq_comm]
    by_cases hj : i = (3,0)
    · subst i
      simp [Matrix.diagonal_apply, Matrix.single_apply, eq_comm]
    simp [Matrix.diagonal_apply, hi, hj, Ne.symm hi, Ne.symm hj]
  · rw [ite_eq_right h, ite_eq_right h, map_zero, add_zero]
    ext i j
    by_cases hi : i = (0,3)
    · subst i
      simp [Matrix.diagonal_apply, Matrix.single_apply, eq_comm]
    simp [Matrix.diagonal_apply, hi, Ne.symm hi]

/-- The full image, in record space, of the unique contributing type. -/
theorem source_record :
    let C := sourceInclusion (parent p 0 ())
    C * (sourceType p 0 ()).val * Cᴴ = Matrix.single ttzt ttzt 1 +
      if 2 * r p = 4 then Matrix.single zttt zttt 1 else 0 := by
  let C := sourceInclusion (parent p 0 ())
  have hc : Cᴴ * C = 1 := sourceInclusion_gram _ (parent_unitary p 0 ())
  have ht : Matrix.trace tCell = 1 := by
    rw [tCell, twoSided, Matrix.trace_kronecker, Matrix.trace_transpose,
      (line_valid 0).2, (line_valid 3).2, one_mul]
  have hz := full_inclusion p
  rw [z_record] at hz
  have h1 := recover_single C hc ttzt tCell ht (t_inclusion p)
  have h2 := recover_single C hc zttt zCell zCell_valid.2 hz
  dsimp only
  rw [source_cells_split, Matrix.mul_add, Matrix.add_mul, h1]
  split
  · rw [h2]
  · simp


private theorem support_type (c : TypeAt (parent p) 0 ()) :
    typeSupport (parent p) 0 () * c.val = c.val := by
  have h : typeSupport (parent p) 0 () =
      ∑ d : TypeAt (parent p) 0 (), d.val := by
    rw [Finset.sum_coe_sort (retainedTypes (parent p) 0 ()) (fun P => P)]
    rfl
  rw [h, Finset.sum_mul, Finset.sum_eq_single c]
  · exact ((derived_type_resolution _ (parent_unitary p) 0 ()).1 c).2
  · intro d _ hne
    exact (derived_type_resolution _ (parent_unitary p) 0 ()).2.1 d c hne
  · simp

theorem record_count (ρ : WindowOperator) (c : TypeAt (parent p) 0 ()) :
    let C := sourceInclusion (parent p 0 ())
    Matrix.trace (compressed (parent p) ρ * c.val) =
      Matrix.trace (C * c.val * Cᴴ * record (parent p) ρ) := by
  obtain ⟨hc,_,hs,_⟩ := derived_type_resolution _ (parent_unitary p) 0 ()
  have hr := congrArg Matrix.conjTranspose (support_type p c)
  rw [Matrix.conjTranspose_mul, (hc c).1, hs.1] at hr
  let C := sourceInclusion (parent p 0 ())
  let S := typeSupport (parent p) 0 ()
  let D := record (parent p) ρ
  change Matrix.trace ((C * S)ᴴ * D * (C * S) * c.val) = Matrix.trace (C * c.val * Cᴴ * D)
  rw [Matrix.conjTranspose_mul, hs.1, Matrix.mul_assoc _ (C * S) c.val,
    Matrix.mul_assoc C S c.val, support_type, Matrix.trace_mul_cycle]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc C c.val, hr]

theorem record_ttzt (ρ : WindowOperator) :
    record (parent p) ρ ttzt ttzt = 0 := by
  let K := recordedBlock (parent p 0 ())
  have h0 : K 0 = pauliLine 0 := temporal_record_block p 0 ()
  have h3 : K 3 * pauliLine 0 = 0 := by
    rw [show K 3 = recordedBlock (parent p 0 ()) 3 from rfl, root_block]
    simp
  have he : continuation (parent p) 0 () 4 (recordWord ttzt) = 0 := by
    change K 0 * (K 3 * (K 0 * (K 0 * 1))) = 0
    rw [Matrix.mul_one, h0, (line_valid 0).1.2, h3, Matrix.mul_zero]
  simp [record, he]

theorem record_zttt (ρ : WindowOperator) :
    record (parent p) ρ zttt zttt = Matrix.trace (pauliLine 3 * ρ) := by
  let K := recordedBlock (parent p 0 ())
  have h : K 0 * pauliUnit 0 3 = pauliUnit 0 3 := by
    rw [show K 0 = recordedBlock (parent p 0 ()) 0 from rfl, after_z, ite_eq_left rfl]
  have he : continuation (parent p) 0 () 4 (recordWord zttt) = pauliUnit 0 3 := by
    change K 0 * (K 0 * (K 0 * (K 3 * 1))) = pauliUnit 0 3
    rw [Matrix.mul_one, show K 3 = pauliUnit 0 3 from z_block_eq p, h, h, h]
  have hK : (pauliUnit 0 3)ᴴ * pauliUnit 0 3 = pauliLine 3 := by
    apply (show Function.Injective markedPauliCoordinates from markedPauliCoordinates.injective)
    rw [map_mul, ← Matrix.star_eq_conjTranspose, map_star, Matrix.star_eq_conjTranspose,
      pauliUnit_entry, Matrix.conjTranspose_single, star_one, Matrix.single_mul_single_same,
      one_mul, line_pauli]
  simp only [record, he]
  rw [Matrix.trace_mul_cycle, hK]

/-- Exact value for every input, before a state or an ensemble is selected.
For normalized positive inputs the endpoint value is the z population. -/
theorem source_count (ρ : WindowOperator) (x : EventQuery 0) (M : Set EventPoint)
    (hx : x () ∈ M) :
    regional (parent p) ρ (sourceType p 0 ()) x M =
      if 2 * r p = 4 then Matrix.trace (pauliLine 3 * ρ) else 0 := by
  rw [regional_trace _ _ _ _ _ hx, record_count]
  have h := source_record p
  dsimp only at h
  rw [h, Matrix.add_mul, Matrix.trace_add, Matrix.trace_single_mul, record_ttzt, smul_zero,
    zero_add]
  split
  · rw [Matrix.trace_single_mul, one_smul, record_zttt]
  · rw [Matrix.zero_mul, Matrix.trace_zero]

/-- A choice of input density can give the contributing type a nonzero
root count exactly at the peak. This quantifies over all input densities,
while fixing the original four recording blocks and the retained sectors. -/
theorem possible_iff (x : EventQuery 0) (M : Set EventPoint) (hx : x () ∈ M) :
    (∃ ρ : WindowOperator, ρ.PosSemidef ∧ Matrix.trace ρ = 1 ∧
      regional (parent p) ρ (sourceType p 0 ()) x M ≠ 0) ↔
      leafScalar (geometry p) 0 () 0 () = 4 := by
  rw [scalar]
  constructor
  · rintro ⟨ρ,_,_,hc⟩
    by_contra h
    rw [source_count p ρ x M hx, ite_eq_right h] at hc
    exact hc rfl
  · intro h
    refine ⟨pauliLine 3, (line_density 3).1, (line_density 3).2, ?_⟩
    rw [source_count p _ x M hx, ite_eq_left h, (line_valid 3).1.2, (line_valid 3).2]
    exact one_ne_zero

end
end PalomarChallenge.Part9Draft.PreparedRecord
