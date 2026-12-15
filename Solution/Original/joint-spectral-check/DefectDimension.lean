module
public import CrossFaces
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

def rowVec : M ≃ₗ[ℂ] ((Index × Index) → ℂ) where
  toFun := vec
  invFun x := fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cross_rank (V : U4) (P Q : M) (h : Cross V P Q)
    (hp : P*P=P) (hq : Q*Q=Q) (hpq : P*Q=0) (hqp : Q*P=0)
    (ht : P.trace = 2) (hu : Q.trace = 2) :
    Module.finrank ℂ (hull V) = 8 := by
  let D := twoSided P Q + twoSided Q P
  have hi : D*D=D := by
    simp only [D,Matrix.add_mul,Matrix.mul_add,twoSided_mul,hp,hq,hpq,hqp]
    have hz : twoSided (0:M) (0:M) = 0 := by simp [twoSided]
    rw [hz,add_zero,zero_add]
  have ha (X : M) : D *ᵥ rowVec X = rowVec (P*X*Q+Q*X*P) := by
    rw [← act_twoSided,← act_twoSided,map_add]
    exact Matrix.add_mulVec _ _ _
  have hm : Submodule.map rowVec.toLinearMap (hull V) = LinearMap.range D.mulVecLin := by
    ext x
    constructor
    · rintro ⟨X,hx,rfl⟩
      refine ⟨rowVec X,?_⟩
      change D *ᵥ rowVec X = rowVec X
      rw [ha,← (h X).1 hx]
    · rintro ⟨y,rfl⟩
      refine ⟨rowVec.symm (D *ᵥ y), (h _).2 ?_, rowVec.apply_symm_apply _⟩
      apply rowVec.injective
      rw [← ha, rowVec.apply_symm_apply,Matrix.mulVec_mulVec,hi]
  have hr : D.rank = 8 := by
    have he := idempotent_trace_rank hi
    change (twoSided P Q + twoSided Q P).trace = (D.rank:ℂ) at he
    rw [Matrix.trace_add,twoSided,twoSided,Matrix.trace_kronecker,Matrix.trace_kronecker,
      Matrix.trace_transpose,Matrix.trace_transpose,ht,hu] at he
    norm_num at he
    exact_mod_cast he.symm
  rw [← rowVec.finrank_map_eq (hull V),hm]
  exact hr

theorem bottom_scalar (V : U4) (h : hull V = ⊥) (a b : Fin 4) :
    Scalar (sampleLeftGram (defect V a b)) := by
  have hz (X : M) : act (defect V a b) X = 0 := by
    have hm : act (defect V a b) X ∈ hull V :=
      defectSeed_le_completeDefectBimodule _ (Submodule.subset_span ⟨(a,b),X,rfl⟩)
    rwa [h,Submodule.mem_bot] at hm
  exact ⟨0,by simp [sampleLeftGram,hz]⟩

theorem cross_summary (V : U4) (hv : hull V ≠ ⊥) (P : M)
    (hs : Pᴴ=P) (hp : P*P=P) (hn : P≠0) (hm : P≠1) (h : Cross V P (1-P)) :
    Module.finrank ℂ (hull V) = 8 ∧
      (∀ a b, Scalar (sampleLeftGram (defect V a b))) ∧
      (∀ a b c d, Commute (plaquette V a b) (plaquette V c d)) := by
  let Q := 1-P
  have ht : Qᴴ=Q := by simp only [Q,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hs]
  have hn' : Q ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
  have hpq : P*Q=0 := by simp [Q,Matrix.mul_sub,hp]
  have hqp : Q*P=0 := by simp [Q,Matrix.sub_mul,hp]
  have hsum : P+Q=1 := by simp [Q]
  have hq : Q*Q=Q := by
    calc
      _ = Q*(1-P) := rfl
      _ = _ := by rw [Matrix.mul_sub,hqp,Matrix.mul_one,sub_zero]
  have phases := cross_phases V P Q hs ht hn hn' hpq hqp hsum h
  have hnon := mt (zero_bimodule_iff_scalar_faces V).2 hv
  push Not at hnon
  obtain ⟨p,hnon⟩ := hnon
  obtain ⟨z,w,hz,hw,he⟩ := phases p.val.1 p.val.2
  have hzw : z ≠ w := by
    intro hx
    apply hnon z hz
    rw [he,← hx,← smul_add,hsum]
  have hd : star (z-w)*(z-w) ≠ 0 :=
    mul_ne_zero (star_ne_zero.mpr (sub_ne_zero.mpr hzw)) (sub_ne_zero.mpr hzw)
  have hc := centered_scalar V _ _ (ne_of_lt p.property)
  rw [cross_gram V P Q hs ht hsum _ _ _ _ hz hw he] at hc
  obtain ⟨tp,tq⟩ := equal_traces P Q hn hn' hp hq hpq hqp hsum _ hd hc
  refine ⟨cross_rank V P Q h hp hq hpq hqp tp tq,?_,?_⟩
  · intro a b
    obtain ⟨x,y,hx,hy,hxy⟩ := phases a b
    rw [cross_gram V P Q hs ht hsum _ _ _ _ hx hy hxy]
    rw [tp,tq,← smul_add,hsum]
    exact ⟨_,rfl⟩
  · intro a b c d
    obtain ⟨x,y,_,_,h1⟩ := phases a b
    obtain ⟨u,v,_,_,h2⟩ := phases c d
    rw [h1,h2]
    show _ * _ = _ * _
    simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      hp,hq,hpq,hqp,smul_zero,add_zero,zero_add,smul_smul,mul_comm x u,mul_comm y v]

theorem proper_summary (V : U4) (hv : hull V ≠ ⊥) (hw : hull V ≠ ⊤) :
    Module.finrank ℂ (hull V) = 8 ∧
      (∀ a b, Scalar (sampleLeftGram (defect V a b))) ∧
      (∀ a b c d, Commute (plaquette V a b) (plaquette V c d)) := by
  obtain ⟨P,hs,hp,hn,hm,h⟩ :=
    ((actual_bimodule_classification V).resolve_left hv).resolve_right hw
  exact cross_summary V hv P hs hp hn hm h



end
end ActualJointSpectrum
