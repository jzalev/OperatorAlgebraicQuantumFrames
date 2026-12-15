module
public import ParentDerivedTypeKernels
@[expose] public section
/-! Type-by-type rank counts, including the exact filter for nonzero
defect response. The finite image argument adapts ParentDerivedFullCount
to the simultaneous kernels of the three trace forms. -/
namespace ParentDerivedTypeCounts
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 12000

theorem count_image {D : Type} [AddCommGroup D] [Module ℂ D]
    (V : U4) (d m : ℕ) (f : EndM →ₗ[ℂ] D) (g : EndM → (D →ₗ[ℂ] D))
    (hg : ∀ X Y, g X (f Y) = f (X*Y)) :
    Set.ncard {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧ TypeOf V P d m ∧ f P ≠ 0} =
      Module.finrank ℂ ((typed V d m).map f) := by
  classical
  obtain ⟨s,hs,he,ho⟩ := centralSectorResolution (actualSectorAlgebra V)
  let t := s.filter fun P => TypeOf V P d m ∧ f P ≠ 0
  have ht (P : EndM) : P ∈ t ↔
      IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧ TypeOf V P d m ∧ f P ≠ 0 := by
    simp only [t,Finset.mem_filter,hs]
  have hh : {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧ TypeOf V P d m ∧ f P ≠ 0} =
      (t : Set EndM) := Set.ext fun P => (ht P).symm
  rw [hh,Set.ncard_coe_finset]
  let b : t → D := fun i => f i.val
  have hli : LinearIndependent ℂ b := by
    apply linearIndependent_iff'.mpr
    intro u w hw i hi
    have h := congrArg (g i.val) hw
    rw [map_sum,map_zero,Finset.sum_eq_single_of_mem i hi] at h
    · rw [map_smul,show b i = f i.val from rfl,hg,((ht _).mp i.property).1.1.idempotent] at h
      exact (smul_eq_zero.mp h).resolve_right ((ht _).mp i.property).2.2
    · intro j _ hji
      rw [map_smul,show b j = f j.val from rfl,hg,ho i.val
        (Finset.mem_filter.mp i.property).1 j.val (Finset.mem_filter.mp j.property).1
          (fun heq => hji (Subtype.ext heq.symm)),map_zero,smul_zero]
  have hb : Submodule.span ℂ (Set.range b) = (typed V d m).map f := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,rfl⟩
      exact ⟨i.val,typed_mem ((ht _).mp i.property).1 ((ht _).mp i.property).2.1,rfl⟩
    · rintro _ ⟨X,hx,rfl⟩
      have hsum : f X = ∑ P ∈ s, f (X*P) := by rw [← map_sum,← Finset.mul_sum,he,mul_one]
      rw [hsum]
      apply Submodule.sum_mem
      intro P hP
      by_cases hn : X*P = 0
      · rw [hn,map_zero]; exact Submodule.zero_mem _
      have htP := detected ((hs P).mp hP) hx hn
      obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (central_scalar ((hs P).mp hP) (central hx))
      rw [← hz,map_smul]
      apply Submodule.smul_mem
      by_cases hf : f P = 0
      · rw [hf]; exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨P,Finset.mem_filter.mpr ⟨hP,htP,hf⟩⟩,rfl⟩
  rw [← hb,finrank_span_eq_card hli,Fintype.card_coe]


def allCount (V : U4) (d m : ℕ) : ℕ := Module.finrank ℂ (typed V d m)

def activeCount (V : U4) (d m : ℕ) : ℕ :=
  Module.finrank ℂ ((typed V d m).map (evaluateDefects V))

theorem all_exact (V : U4) (d m : ℕ) :
    Set.ncard {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧
      TypeOf V P d m} = allCount V d m := by
  have h := count_image V d m (LinearMap.id : EndM →ₗ[ℂ] EndM)
    (LinearMap.mulLeft ℂ) (fun _ _ => rfl)
  have he : {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧
      TypeOf V P d m ∧ (LinearMap.id : EndM →ₗ[ℂ] EndM) P ≠ 0} =
      {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧ TypeOf V P d m} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.1⟩,fun hp => ⟨hp.1,hp.2,hp.1.1.nonzero⟩⟩
  rw [he,Submodule.map_id] at h
  exact h

theorem active_exact (V : U4) (d m : ℕ) :
    Set.ncard {P | Active V P ∧ TypeOf V P d m} = activeCount V d m := by
  have he (P : EndM) : evaluateDefects V P ≠ 0 ↔ ∃ p : Face, P * faceD V p ≠ 0 := by
    rw [Ne,funext_iff,not_forall]
    rfl
  have h := count_image V d m (evaluateDefects V) onEachFace
    (by
      intro X Y
      funext p
      simp only [onEachFace,evaluateDefects,LinearMap.coe_mk,AddHom.coe_mk,mul_assoc])
  simp only [he] at h
  have hs : {P | Active V P ∧ TypeOf V P d m} =
      {P | IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧
        TypeOf V P d m ∧ ∃ p : Face, P * faceD V p ≠ 0} :=
    Set.ext fun _ => ⟨fun h => ⟨h.1.1,h.2,h.1.2⟩,fun h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩⟩
  rw [hs]
  exact h




end
end ParentDerivedTypeCounts

