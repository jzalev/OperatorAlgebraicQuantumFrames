module
public import ParentDerivedFullRank
public import Mathlib.Data.Set.Card
@[expose] public section

/-! Count the minimal sectors and those reached by a face defect
by two linear ranks, with the parent as the only input. -/
namespace ParentDerivedFullRank
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 130000
set_option maxRecDepth 2500

private theorem count_image {D : Type} [AddCommGroup D] [Module ℂ D]
    (V : U4) (f : EndM →ₗ[ℂ] D) (g : EndM → (D →ₗ[ℂ] D))
    (hg : ∀ X Y, g X (f Y) = f (X*Y)) :
    Set.ncard {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧ f P ≠ 0} =
      Module.finrank ℂ ((centre V).map f) := by
  classical
  obtain ⟨s,hs,he,ho⟩ := centralSectorResolution (actualSectorAlgebra V)
  let t := s.filter fun P => f P ≠ 0
  have ht (P : EndM) : P ∈ t ↔
      IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧ f P ≠ 0 := by
    simp only [t,Finset.mem_filter,hs]
  have hh : {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧ f P ≠ 0} =
      (t : Set EndM) := Set.ext fun P => (ht P).symm
  rw [hh,Set.ncard_coe_finset]
  let b : t → D := fun i => f i.val
  have hli : LinearIndependent ℂ b := by
    apply linearIndependent_iff'.mpr
    intro u w hw i hi
    have h := congrArg (g i.val) hw
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at h
    · rw [map_smul,show b i = f i.val from rfl,hg,((ht _).mp i.property).1.1.idempotent] at h
      exact (smul_eq_zero.mp h).resolve_right ((ht _).mp i.property).2
    · intro j _ hji
      rw [map_smul,show b j = f j.val from rfl,hg,ho i.val
        (Finset.mem_filter.mp i.property).1 j.val (Finset.mem_filter.mp j.property).1
          (fun heq => hji (Subtype.ext heq.symm)),map_zero,smul_zero]
  have hb : Submodule.span ℂ (Set.range b) = (centre V).map f := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,((projection_iff V _).mpr ((ht _).mp i.property).1.1).1,rfl⟩
    · rintro _ ⟨X,hx,rfl⟩
      have hsum : f X = ∑ P ∈ s, f (X*P) := by rw [← map_sum,← Finset.mul_sum,he,mul_one]
      rw [hsum]
      apply Submodule.sum_mem
      intro P hP
      obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (central_scalar ((hs P).mp hP) hx)
      rw [← hz,map_smul]
      apply Submodule.smul_mem
      by_cases hf : f P = 0
      · rw [hf]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨P,Finset.mem_filter.mpr ⟨hP,hf⟩⟩,rfl⟩
  rw [← hb,finrank_span_eq_card hli,Fintype.card_coe]

theorem all_count (V : U4) :
    Set.ncard {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P} =
      Module.finrank ℂ (centre V) := by
  have h := count_image V (LinearMap.id : EndM →ₗ[ℂ] EndM)
    (LinearMap.mulLeft ℂ) (fun _ _ => rfl)
  have he : {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧
      (LinearMap.id : EndM →ₗ[ℂ] EndM) P ≠ 0} =
      {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P} :=
    Set.ext fun _ => ⟨And.left,fun hp => ⟨hp,hp.1.nonzero⟩⟩
  rwa [he,Submodule.map_id] at h

def evaluateDefects (V : U4) : EndM →ₗ[ℂ] (Face → EndM) where
  toFun X p := X * faceD V p
  map_add' _ _ := by funext p; exact add_mul _ _ _
  map_smul' _ _ := by funext p; exact smul_mul_assoc _ _ _

def onEachFace (X : EndM) : (Face → EndM) →ₗ[ℂ] (Face → EndM) where
  toFun Y p := X * Y p
  map_add' _ _ := by funext p; exact mul_add _ _ _
  map_smul' z Y := by
    funext p
    dsimp only [Pi.smul_apply,RingHom.id_apply]
    rw [mul_smul_comm]

theorem active_count (V : U4) :
    Set.ncard {P | Active V P} = Module.finrank ℂ ((centre V).map (evaluateDefects V)) := by
  have he (P : EndM) : evaluateDefects V P ≠ 0 ↔ ∃ p : Face, P * faceD V p ≠ 0 := by
    rw [Ne,funext_iff,not_forall]
    rfl
  have h := count_image V (evaluateDefects V) onEachFace
    (by
      intro X Y
      funext p
      simp only [onEachFace,evaluateDefects,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc])
  simp only [he] at h
  exact h



end
end ParentDerivedFullRank

