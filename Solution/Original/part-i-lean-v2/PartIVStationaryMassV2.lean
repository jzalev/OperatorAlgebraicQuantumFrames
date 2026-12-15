module
public import PartIVStationarySpectrumV2
@[expose] public section

/-!
# Part IV: stationary rectangular spectrum

The marked `M_(3,2)` carrier is formed by restricting each already projected
stationary defect sample.  Its Gram operators are therefore positive by
construction. This file connects the rectangular calculation to the
two-sided spatial compression of IV.3. The separate linking matrix acts on
the sum of the left and right carriers.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
open scoped BigOperators Matrix ComplexOrder

def stationarySpatialRestriction (M : BoundaryMatrix) : Operator (Fin 3) :=
  fun a b => M a.succ b.succ

def stationaryCharacterPlusIndex (s : Fin 4) : Fin 2 → Fin 4 :=
  ![0, s]

def stationaryCharacterPlusRestriction
    (s : Fin 4) (M : BoundaryMatrix) : Operator (Fin 2) :=
  fun a b => M (stationaryCharacterPlusIndex s a)
    (stationaryCharacterPlusIndex s b)

def stationaryRank32Restriction
    (s : Fin 4) (M : BoundaryMatrix) : RectangularDefect 3 2 :=
  fun a b => M a.succ (stationaryCharacterPlusIndex s b)

/-- The actual rectangular sample obtained after the stationary defect has
been projected into the rooted marked corner. -/
def stationaryRank32DefectSample
    (V : BoundaryMatrix) (s : Fin 4)
    (a : StationaryProjectedSampleIndex) : RectangularDefect 3 2 :=
  stationaryRank32Restriction s (stationaryProjectedDefectSample V s a)

def stationaryRank32LeftQuadratic
    (V : BoundaryMatrix) (s : Fin 4) : Operator (Fin 3) :=
  rectangularLeftGram (stationaryRank32DefectSample V s)

def stationaryRank32RightQuadratic
    (V : BoundaryMatrix) (s : Fin 4) : Operator (Fin 2) :=
  rectangularRightGram (stationaryRank32DefectSample V s)

def stationaryRank32LinkingQuadratic
    (V : BoundaryMatrix) (s : Fin 4) : Operator (Fin 3 ⊕ Fin 2) :=
  rectangularLinkingQuadratic (stationaryRank32DefectSample V s)

/-- The IV.3 operator on the spatial carrier, obtained by compressing the
sum of both products of every selected sample. -/
def stationarySpatialQuadratic (V : BoundaryMatrix) (s : Fin 4) :
    Operator (Fin 3) :=
  stationarySpatialRestriction
    (quadraticDefectMatrix (stationaryProjectedDefectSample V s))

theorem stationarySpatialQuadratic_eq_grams
    (V : BoundaryMatrix) (s : Fin 4) :
    stationarySpatialQuadratic V s =
      stationarySpatialRestriction
        (stationaryProjectedLeftGram V s + stationaryProjectedRightGram V s) := by
  let X := stationaryProjectedDefectSample V s
  change stationarySpatialRestriction (quadraticDefectMatrix X) =
    stationarySpatialRestriction ((∑ a, X a * (X a)ᴴ) + (∑ a, (X a)ᴴ * X a))
  refine congrArg stationarySpatialRestriction ?_
  rw [quadraticDefectMatrix, Finset.sum_add_distrib]
  exact add_comm _ _

theorem stationarySpatialQuadratic_posSemidef
    (V : BoundaryMatrix) (s : Fin 4) :
    (stationarySpatialQuadratic V s).PosSemidef :=
  (quadraticDefectMatrix_posSemidef (stationaryProjectedDefectSample V s)).submatrix Fin.succ

theorem stationarySpatialQuadratic_root_count
    (V : BoundaryMatrix) (s : Fin 4) :
    (stationarySpatialQuadratic V s).charpoly.roots.card = 3 :=
  three_dimensional_characteristic_root_count (stationarySpatialQuadratic V s)

theorem stationaryRank32LeftQuadratic_posSemidef
    (V : BoundaryMatrix) (s : Fin 4) :
    (stationaryRank32LeftQuadratic V s).PosSemidef := by
  exact rectangularLeftGram_posSemidef (stationaryRank32DefectSample V s)

theorem stationaryRank32RightQuadratic_posSemidef
    (V : BoundaryMatrix) (s : Fin 4) :
    (stationaryRank32RightQuadratic V s).PosSemidef := by
  exact rectangularRightGram_posSemidef (stationaryRank32DefectSample V s)

theorem stationaryRank32Quadratic_trace_eq
    (V : BoundaryMatrix) (s : Fin 4) :
    Matrix.trace (stationaryRank32LeftQuadratic V s) =
      Matrix.trace (stationaryRank32RightQuadratic V s) := by
  exact rectangularGram_trace_eq (stationaryRank32DefectSample V s)

theorem stationaryRank32LeftQuadratic_root_count
    (V : BoundaryMatrix) (s : Fin 4) :
    (stationaryRank32LeftQuadratic V s).charpoly.roots.card = 3 := by
  exact three_dimensional_characteristic_root_count
    (stationaryRank32LeftQuadratic V s)

theorem stationaryRank32LinkingQuadratic_root_count
    (V : BoundaryMatrix) (s : Fin 4) :
    (stationaryRank32LinkingQuadratic V s).charpoly.roots.card = 5 := by
  exact rectangularLinkingQuadratic_root_count
    (stationaryRank32DefectSample V s)

theorem rootedRank32Restriction_left_product
    (s : Fin 4) (hs : s ≠ 0) (X : BoundaryMatrix) :
    stationaryRank32Restriction s (rootedRank32CornerMap s X) *
        (stationaryRank32Restriction s (rootedRank32CornerMap s X))ᴴ =
      stationarySpatialRestriction
        (rootedRank32CornerMap s X * (rootedRank32CornerMap s X)ᴴ) := by
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stationaryRank32Restriction,
        stationarySpatialRestriction, stationaryCharacterPlusIndex,
        rootedRank32CornerMap, rootedSpatialProjector,
        pauliCharacterPlusProjector, pauliFourierCharacter,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]

theorem rootedRank32Restriction_right_product
    (s : Fin 4) (hs : s ≠ 0) (X : BoundaryMatrix) :
    (stationaryRank32Restriction s (rootedRank32CornerMap s X))ᴴ *
        stationaryRank32Restriction s (rootedRank32CornerMap s X) =
      stationaryCharacterPlusRestriction s
        ((rootedRank32CornerMap s X)ᴴ * rootedRank32CornerMap s X) := by
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [stationaryRank32Restriction,
        stationaryCharacterPlusRestriction, stationaryCharacterPlusIndex,
        rootedRank32CornerMap, rootedSpatialProjector,
        pauliCharacterPlusProjector, pauliFourierCharacter,
        Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
        Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four]

theorem stationaryRank32LeftQuadratic_eq_restriction
    (V : BoundaryMatrix) (s : Fin 4) (hs : s ≠ 0) :
    stationaryRank32LeftQuadratic V s =
      stationarySpatialRestriction (stationaryProjectedLeftGram V s) := by
  classical
  rw [stationaryRank32LeftQuadratic, rectangularLeftGram,
    stationaryProjectedLeftGram]
  ext i j
  simp only [Matrix.sum_apply, stationarySpatialRestriction]
  apply Finset.sum_congr rfl
  intro a _
  have h := rootedRank32Restriction_left_product s hs
    (onePlaquetteDifference (stationaryPauliParentPlaquette V a.1)
      (standardBoundaryMatrixUnit a.2))
  simpa only [stationaryRank32DefectSample,
    stationaryProjectedDefectSample, stationarySpatialRestriction] using
      congrArg (fun M => M i j) h

theorem stationaryRank32RightQuadratic_eq_restriction
    (V : BoundaryMatrix) (s : Fin 4) (hs : s ≠ 0) :
    stationaryRank32RightQuadratic V s =
      stationaryCharacterPlusRestriction s
        (stationaryProjectedRightGram V s) := by
  classical
  rw [stationaryRank32RightQuadratic, rectangularRightGram,
    stationaryProjectedRightGram]
  ext i j
  simp only [Matrix.sum_apply, stationaryCharacterPlusRestriction]
  apply Finset.sum_congr rfl
  intro a _
  have h := rootedRank32Restriction_right_product s hs
    (onePlaquetteDifference (stationaryPauliParentPlaquette V a.1)
      (standardBoundaryMatrixUnit a.2))
  simpa only [stationaryRank32DefectSample,
    stationaryProjectedDefectSample,
    stationaryCharacterPlusRestriction] using congrArg (fun M => M i j) h

def stationaryFullRank32LeftExpected (s : Fin 4) : Operator (Fin 3) :=
  stationarySpatialRestriction (stationaryFullProjectedLeftExpected s)

def stationaryFullRank32RightExpected (s : Fin 4) : Operator (Fin 2) :=
  stationaryCharacterPlusRestriction s (stationaryFullProjectedRightExpected s)

theorem stationaryFullRank32LeftQuadratic_exact
    (s : Fin 4) (hs : s ≠ 0) :
    stationaryRank32LeftQuadratic stationaryFullParent s =
      stationaryFullRank32LeftExpected s := by
  rw [stationaryRank32LeftQuadratic_eq_restriction
      stationaryFullParent s hs,
    stationaryFullProjectedLeftGram_exact s hs, stationaryFullRank32LeftExpected]

theorem stationaryFullRank32RightQuadratic_exact
    (s : Fin 4) (hs : s ≠ 0) :
    stationaryRank32RightQuadratic stationaryFullParent s =
      stationaryFullRank32RightExpected s := by
  rw [stationaryRank32RightQuadratic_eq_restriction
      stationaryFullParent s hs,
    stationaryFullProjectedRightGram_exact s hs, stationaryFullRank32RightExpected]

theorem stationaryFullSpatialQuadratic_exact
    (s : Fin 4) (hs : s ≠ 0) :
    stationarySpatialQuadratic stationaryFullParent s =
      stationarySpatialRestriction
        (stationaryFullProjectedLeftExpected s + stationaryFullProjectedRightExpected s) := by
  rw [stationarySpatialQuadratic_eq_grams, stationaryFullProjectedLeftGram_exact s hs,
    stationaryFullProjectedRightGram_exact s hs]

/-- The contribution from the right support survives the spatial restriction
for an actual stationary parent, even after matching the Pauli frame. -/
theorem stationaryFullSpatialQuadratic_ne_left :
    stationarySpatialQuadratic stationaryFullParent 1 ≠
      stationaryRank32LeftQuadratic stationaryFullParent 1 := by
  rw [stationaryFullSpatialQuadratic_exact 1 (by decide),
    stationaryFullRank32LeftQuadratic_exact 1 (by decide)]
  intro h
  have hEntry := congrArg (fun A : Operator (Fin 3) => A 0 0) h
  norm_num [stationarySpatialRestriction, stationaryFullRank32LeftExpected,
    stationaryFullProjectedLeftExpected, stationaryFullProjectedRightExpected,
    Matrix.add_apply, Matrix.smul_apply] at hEntry














end
end BoundaryV2
