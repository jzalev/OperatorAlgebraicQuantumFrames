module
public import ExactImage
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

open scoped Classical
set_option maxRecDepth 6000

/-- Both hands use the same single-face quadratic matrix. The faces
selected for the two hands can be different. -/
theorem right_is_left (V : U4) (p : Face) :
    sampleRightGram (defect V p.val.1 p.val.2) = sampleLeftGram (defect V p.val.1 p.val.2) :=
  actual_face_rightGram_eq_left V p

abbrev labels (V : U4) (p : Face) :=
  ↥(Finset.univ.image (sample_left_positive (defect V p.val.1 p.val.2)).isHermitian.eigenvalues)
def res (V : U4) (p : Face) : ProjectionResolution (labels V p) Index :=
  fullSpectralResolution (sample_left_positive (defect V p.val.1 p.val.2)).isHermitian

def width (V : U4) (p : Face) : ℕ := if splitFace V p.val.1 p.val.2 then 2 else 4
def parts (V : U4) (p : Face) : ℕ := if splitFace V p.val.1 p.val.2 then 2 else 1

theorem rank_res (V : U4) (p : Face) (i : labels V p) :
    ((res V p).proj i).rank = width V p :=
  actual_rank_value V p.val.1 p.val.2 (ne_of_lt p.property) i.val i.property

theorem card_res (V : U4) (p : Face) :
    Fintype.card (labels V p) = parts V p := by
  have hr : (∑ i, (res V p).proj i) = 1 := (res V p).sum_eq
  have ht := congrArg Matrix.trace hr
  have h1 : Matrix.trace (1:M) = (4:ℂ) := by norm_num [Matrix.trace,Fintype.card_prod]
  have hh (i : labels V p) : ((res V p).proj i).trace = (width V p : ℂ) := by
    rw [← rank_res V p i]
    exact idempotent_trace_rank (by simpa using (res V p).orthogonal i i)
  rw [Matrix.trace_sum,h1] at ht
  simp only [hh,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at ht
  have hh' : Fintype.card (labels V p) * width V p = 4 := by exact_mod_cast ht
  unfold width at hh'
  unfold parts
  split_ifs at hh' ⊢ <;> omega

theorem scalar_res (V : U4) (p : Face) (h : hull V ≠ ⊤) (i : labels V p) :
    (res V p).proj i = 1 := by
  have h1 : Fintype.card (labels V p) = 1 := by
    have hs : Scalar (sampleLeftGram (defect V p.val.1 p.val.2)) := by
      by_cases h0 : hull V = ⊥
      · exact bottom_scalar V h0 _ _
      · exact (proper_summary V h0 h).2.1 _ _
    rw [card_res]
    simp [parts,splitFace,hs]
  obtain ⟨j,hj⟩ := Fintype.card_eq_one_iff.mp h1
  have ht : (∑ l, (res V p).proj l) = 1 := (res V p).sum_eq
  have hsame (l : labels V p) : (res V p).proj l = (res V p).proj i := by
    rw [hj l,hj i]
  simpa only [hsame,Finset.sum_const,Finset.card_univ,h1,one_smul] using ht

/-- The actual dimension of P_i E Q_n, computed on row vectorizations.
This does not presume that every corner of the carrier is filled. -/
def contribution (V : U4) (p q : Face) (i : labels V p) (n : labels V q) : ℕ :=
  Module.finrank ℂ (Submodule.map
    (cornerProjection (res V p) (res V q) i n).mulVecLin
    (Submodule.map rowVec.toLinearMap (hull V)))

theorem actual_corners (V : U4) (p q : Face) (i : labels V p) (n : labels V q) :
    (cornerProjection (res V p) (res V q) i n).rank = width V p * width V q ∧
    contribution V p q i n =
      if Module.finrank ℂ (hull V) = 16 then width V p * width V q
      else Module.finrank ℂ (hull V) := by
  have hr := joint_corner_rank (res V p) (res V q) i n
  rw [rank_res,rank_res] at hr
  refine ⟨hr,?_⟩
  unfold contribution
  by_cases h : hull V = ⊤
  · have hfull : Module.finrank ℂ (hull V) = 16 := by rw [h,finrank_top,boundaryMatrix_finrank]
    rw [ite_eq_left hfull,h,Submodule.map_top,LinearMap.range_eq_top.mpr rowVec.surjective,
      Submodule.map_top]
    exact hr
  · have hproper : Module.finrank ℂ (hull V) ≠ 16 := by
      by_cases hb : hull V = ⊥
      · rw [hb]; simp
      · rw [(proper_summary V hb h).1]; decide
    rw [ite_eq_right hproper,cornerProjection,scalar_res V p h i,scalar_res V q h n]
    have ho : twoSided (1:M) (1:M) = 1 := by simp [twoSided]
    rw [ho]
    have hid : (1:EndM).mulVecLin = LinearMap.id := by
      ext x
      simp
    rw [hid,Submodule.map_id,rowVec.finrank_map_eq]

theorem six_faces (V : U4) :
    (splitFace V 0 1,splitFace V 0 2,splitFace V 0 3,splitFace V 1 2,
      splitFace V 1 3,splitFace V 2 3) =
    ((bits V).1,(bits V).2.1,(bits V).2.2,(bits V).2.2,(bits V).2.1,(bits V).1) := by
  rw [base_split V 1 2, base_split V 1 3, base_split V 2 3]
  rfl







end
end ActualJointSpectrum
