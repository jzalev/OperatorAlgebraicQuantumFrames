module
public import ChallengeIV.SampleGrams
public import ChallengeIV.IV3MatrixSums
public import ChallengeIV.IV6Neutral
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
open BoundaryV2
open scoped Matrix BigOperators ComplexOrder

theorem actual_face_leftGram (V : U4) (p : Face) :
    faceLeftGram V p = sampleLeftGram (defect V p.val.1 p.val.2) := rfl

theorem face_leftGram_projected_sum (V : U4) (p : Face) :
    sampleLeftGram (defect V p.val.1 p.val.2) =
      projectedOnePlaquetteLeftGram 1 1 (plaquette V p.val.1 p.val.2) := by
  simp only [sampleLeftGram,projectedOnePlaquetteLeftGram,Fintype.sum_prod_type,
    defect_apply,onePlaquetteDifference,standardMUnit,E,Matrix.one_mul,Matrix.mul_one]

theorem face_rightGram_projected_sum (V : U4) (p : Face) :
    sampleRightGram (defect V p.val.1 p.val.2) =
      projectedOnePlaquetteRightGram 1 1 (plaquette V p.val.1 p.val.2) := by
  simp only [sampleRightGram,projectedOnePlaquetteRightGram,Fintype.sum_prod_type,
    defect_apply,onePlaquetteDifference,standardMUnit,E,Matrix.one_mul,Matrix.mul_one]

/-- Both resolutions in IV.1(vi) use observables derived from the same actual face. -/
theorem actual_face_rightGram_eq_left (V : U4) (p : Face) :
    sampleRightGram (defect V p.val.1 p.val.2) = faceLeftGram V p := by
  rw [face_rightGram_projected_sum,projectedOnePlaquetteRightGram_eq_leftGram
    _ _ _ (Matrix.conjTranspose_one) (Matrix.conjTranspose_one),
    ← face_leftGram_projected_sum,actual_face_leftGram]

theorem face_defect_curvature_leftGram (V : U4) (p : Face) :
    faceLeftGram V p = sampleLeftGram (orderedCurvature V p.val.1 p.val.2) := by
  simpa only [Matrix.one_mul,actual_face_leftGram] using
    (selected_defect_curvature_grams V 1 p.val.1 p.val.2).1

end
end ChallengeIV
