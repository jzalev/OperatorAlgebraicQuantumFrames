module
public import ParentDerivedScalarAlgebra
@[expose] public section

/-! The fixed multiplicity is computed on the physical window.
The complementary space is the actual defect seed. -/
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ParentDerivedFullCarrier ParentDerivedFullCommutant
  ParentDerivedFullWords ParentDerivedRepresentation ActualJointSpectrum
  ParentDerivedGeneral ParentDerivedQuadratic CarrierTypes
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

variable {V : U4}

theorem fixed_commutant (V : U4) (X : M) :
    act (T V) X = X ↔ X ∈ commonCommutantSpace V := by
  rw [physical_fixed]
  change _ ↔ X ∈ commonCommutant V
  rw [commutant_membership]
  constructor
  · intro h p
    rcases lt_trichotomy p.1 p.2 with hp|hp|hp
    · exact h ⟨(p.1,p.2),hp⟩
    · rw [hp]
      have ht : plaquette V p.2 p.2 = 1 := by
        unfold plaquette matrixPlaquette
        simp only [mul_assoc,(child_unitary V p.2).2,mul_one]
      rw [ht]
      exact Commute.one_left _
    · rw [plaquette_reverse]
      let q : Face := ⟨(p.2,p.1),hp⟩
      change (W V q)ᴴ * X = X * (W V q)ᴴ
      calc
        _ = (W V q)ᴴ * X * (W V q * (W V q)ᴴ) := by rw [(w_unitary V q).2,mul_one]
        _ = (W V q)ᴴ * (X * W V q) * (W V q)ᴴ := by simp only [mul_assoc]
        _ = _ := by rw [← (h q).eq,← mul_assoc,(w_unitary V q).1,one_mul]
  · exact fun h p => h p.val

def flatten : M ≃ₗ[ℂ] ((Index × Index) → ℂ) where
  toFun := vec
  invFun x := fun i j => x (i,j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem rank_fixed (V : U4) : (T V).rank = Module.finrank ℂ (commonCommutantSpace V) := by
  have he : LinearMap.range (T V).mulVecLin =
      Submodule.map flatten.toLinearMap (commonCommutantSpace V) := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      refine ⟨flatten.symm (T V *ᵥ y),(fixed_commutant _ _).mp ?_,flatten.apply_symm_apply _⟩
      apply flatten.injective
      change T V *ᵥ flatten (flatten.symm (T V *ᵥ y)) = flatten (flatten.symm (T V *ᵥ y))
      rw [flatten.apply_symm_apply, Matrix.mulVec_mulVec,idem]
    · rintro ⟨X,hX,rfl⟩
      exact ⟨flatten X,congrArg flatten ((fixed_commutant V X).mpr hX)⟩
  rw [Matrix.rank,he,flatten.finrank_map_eq]

theorem orthogonal (V : U4) (X Y : M) (hX : act (T V) X = 0)
    (hY : Y ∈ commonCommutantSpace V) : hilbertSchmidtPair Y X = 0 := by
  have ht : T V *ᵥ vec Y = vec Y := congrArg flatten ((fixed_commutant V Y).mpr hY)
  have hz : T V *ᵥ vec X = 0 := by
    change flatten (act (T V) X) = 0
    rw [hX,map_zero]
  have key : star (vec Y) ᵥ* T V = star (vec Y) := by
    have h := congrArg star ht
    rwa [Matrix.star_mulVec,adj] at h
  have eq := Matrix.dotProduct_mulVec (star (vec Y)) (T V) (vec X)
  rw [hz,dotProduct_zero,key] at eq
  have h : star (vec Y) ⬝ᵥ vec X = hilbertSchmidtPair Y X := by
    rw [dotProduct,Fintype.sum_prod_type,Finset.sum_comm]
    rfl
  exact h.symm.trans eq.symm

theorem residual (V : U4) (X : M) :
    act (1 - T V) X ∈ defectSeed (allDefects V) ∧ (act (1 - T V) X).trace = 0 := by
  have hh : act (T V) (act (1-T V) X) = 0 := by
    rw [← act_composition,mul_sub,mul_one,idem,sub_self]
    ext i j
    simp [act]
  constructor
  · rw [seed_eq_fixed_orthogonal,mem_hilbertSchmidtOrthogonal_iff]
    exact fun Y hY => orthogonal V _ Y hh hY
  · have h1 : (1:M) ∈ commonCommutantSpace V := (commonCommutant V).one_mem
    simpa only [hilbertSchmidtPair,Matrix.conjTranspose_one,one_mul] using orthogonal V _ 1 hh h1

theorem fixed_type (h : Shape V 1 1 4) :
    TypeOf V (T V) 1 (Module.finrank ℂ (commonCommutantSpace V)) := by
  have hb : block (actualSectorAlgebra V) (T V) = ℂ ∙ T V := by
    apply le_antisymm
    · rintro _ ⟨X,hX,rfl⟩
      obtain ⟨z,hz,_⟩ := on_fixed h _ hX
      exact Submodule.mem_span_singleton.mpr ⟨z,hz.symm⟩
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨T V,mem V,idem V⟩
  have hd : degree V (T V) = 1 := by
    rw [degree,hb,finrank_span_singleton (nonzero V),Nat.sqrt_one]
  have ht := (determined (minimal h) _ _).mpr ⟨rfl,rfl⟩
  have hm := ht.2.2.1
  rw [hd,one_mul,rank_fixed] at hm
  exact (determined (minimal h) _ _).mpr ⟨hd.symm,hm⟩





end
end ParentDerivedScalar

