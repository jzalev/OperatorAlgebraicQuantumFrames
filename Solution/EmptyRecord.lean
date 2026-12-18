module
public import Solution.ColumnBridge
@[expose] public section

/-!
# Compression of the temporal record

The row of the actual four-symbol recording inclusion at tttt is the
functional given by the temporal Pauli projector. On the spatial-swap
arc it vanishes after restriction to the retained defect support.
-/
namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem temporal_record_block (p : Arc) (k : ℕ) (j : Word k) :
    recordedBlock (parent p k j) 0 = pauliLine 0 := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (recordedBlock (parent p 0 ()) 0) =
    markedPauliCoordinates (pauliLine 0)
  rw [ColumnBridge.block_pauli, ColumnBridge.line_pauli]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [ColumnBridge.swap, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_four]

theorem temporal_column_row (p : Arc) (k : ℕ) (j : Word k) (a : WindowIndex) :
    pauliColumn (parent p k j) (0,0) a = pauliCoordinates 0 a := by
  have he (b : WindowIndex) : closedColumn (parent p k j) (0,b) a = pauliLine 0 b a := by
    exact congrArg (fun M : WindowOperator => M b a)
      (((closed_dilation _ (parent_unitary p k j)).2 0).trans (temporal_record_block p k j))
  rw [pauliColumn, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, he]
  rcases a with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    norm_num [pauliCoordinates, pauliLine, rawOuter, Matrix.vecMulVec_apply, vec,
      Fintype.sum_prod_type, Fin.sum_univ_two, pauli, Matrix.one_apply] <;> ring

theorem temporal_inclusion_row (p : Arc) (k : ℕ) (j : Word k) (a : SourceIndex) :
    sourceInclusion (parent p k j) ((0,0),(0,0)) a = star (vec (pauliLine 0) a) := by
  rw [sourceInclusion, Matrix.kroneckerMap_apply, Matrix.map_apply,
    temporal_column_row, temporal_column_row]
  have hsq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp [pauliCoordinates, vec, pauliLine, rawOuter, Matrix.vecMulVec_apply]
  ring_nf
  rw [inv_pow, hsq]
  ring

/-- This row vanishes at every represented frame. -/
theorem zero_retained_record (p : Arc) (h : ℕ) (ell : Word h) (a : SourceIndex) :
    retainedInclusion (parent p) h ell ((0,0),(0,0)) a = 0 := by
  have hp := (derived_type_resolution (parent p) (parent_unitary p) h ell).2.2.1.1
  have hz := congrArg (fun M : WindowOperator => M a.1 a.2)
    (swap_kills_diagonal p h ell 0)
  change (typeSupport (parent p) h ell *ᵥ vec (pauliLine 0)) a = 0 at hz
  rw [retainedInclusion, Matrix.mul_apply]
  rw [← star_zero (R := ℂ), ← hz, Matrix.mulVec, dotProduct, star_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [temporal_inclusion_row, star_mul]
  exact congrArg (fun M : SourceOperator => star (vec (pauliLine 0) b) * M b a) hp.symm

end
end PalomarChallenge.Part9Draft.ArcFamily
