module
public import BoundaryComposition
@[expose] public section
namespace SectorQuadraticSum
open BoundaryV2 ChallengeIV ParentDerivedGeneral ParentDerivedActiveResolution
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

theorem component_square (V : U4) (p : Face) {P : EndM} (hp : P ∈ activeSectors V) :
    (P * faceD V p) * (P * faceD V p)ᴴ = P * faceD V p * (faceD V p)ᴴ := by
  have h := ((mem_active V P).mp hp).1.1
  have hc := (h.central _ (faceD_mem V p)).eq
  have hd := congrArg Matrix.conjTranspose hc
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,h.selfadjoint] at hd
  rw [Matrix.conjTranspose_mul,h.selfadjoint,hd,← Matrix.mul_assoc,
    Matrix.mul_assoc P _ P,← hc,← Matrix.mul_assoc P P,h.idempotent]

theorem action_sum (V : U4) (p : Face) :
    (∑ P ∈ activeSectors V, (P * faceD V p) * (P * faceD V p)ᴴ) =
    faceD V p * (faceD V p)ᴴ := by
  rw [Finset.sum_congr rfl (fun _ h => component_square V p h),
    ← Finset.sum_mul, reconstruction]

theorem face_sum (V : U4) (p : Face) :
    (∑ P ∈ activeSectors V,
      (sampleRightGram (P * faceD V p) + sampleLeftGram (P * faceD V p))) =
    sampleRightGram (faceD V p) + sampleLeftGram (faceD V p) := by
  rw [Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · ext i j
    simp only [Matrix.sum_apply,sample_right_entry]
    rw [Finset.sum_comm]
    simp_rw [← Matrix.sum_apply,action_sum]
  · ext i j
    simp only [Matrix.sum_apply,sample_left_entry]
    rw [Finset.sum_comm]
    simp_rw [← Matrix.sum_apply,action_sum]

theorem sample_formula (V : U4) (P : EndM) :
    quadraticDefectMatrix (selectedSamples V P) = ∑ p : Face,
      (sampleRightGram (P * faceD V p) + sampleLeftGram (P * faceD V p)) := by
  simp only [quadraticDefectMatrix,SampleIndex,Fintype.sum_prod_type,
    selectedSamples,sampleRightGram,sampleLeftGram,faceD,act_composition,Finset.sum_add_distrib]

theorem total_quadratic (V : U4) :
    (∑ P ∈ activeSectors V, spatialQuadratic V P) = spatialQuadratic V 1 := by
  unfold spatialQuadratic
  rw [← Matrix.sum_mul,← Matrix.mul_sum]
  simp_rw [sample_formula]
  rw [Finset.sum_comm]
  simp_rw [face_sum,one_mul]

end
end SectorQuadraticSum
