module
public import ParentDerivedScalarFixed
@[expose] public section

/-! When the physical algebra is scalar, the represented algebra is
exactly the star algebra of the six actual adjoint actions. Its sole
inactive central summand is the common fixed space. -/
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

theorem gram (h : Shape V 1 1 4) (p : Face) :
    ∃ z : ℂ, faceLeftGram V p = z • (1:M) := by
  obtain ⟨s,hs,ht,hc,hr⟩ := h
  obtain ⟨P,hp⟩ := Finset.card_eq_one.mp hc
  rw [hp,Finset.sum_singleton] at ht
  have hm := (hs P).mp (show P ∈ s by simp [hp])
  have hd : size V P = 1 := (hr P (by simp [hp])).2
  obtain ⟨z,hz⟩ := (ParentDerivedRepresentationGeneric.scalar_iff hm).mp hd
    (faceLeftGram V p) (Generated.gram _)
  rw [ht,one_mul] at hz
  exact ⟨z,hz⟩

def groupAlgebra (V : U4) : StarSubalgebra ℂ EndM :=
  StarAlgebra.adjoin ℂ (Set.range fun p : Face => barredUnitary (W V p))

theorem generated (h : Shape V 1 1 4) :
    actualSectorAlgebra V = groupAlgebra V := by
  apply le_antisymm
  · rw [← quadratic_eq_actual]
    apply StarAlgebra.adjoin_le
    rintro Y ((⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩)
    · obtain ⟨z,hz⟩ := gram h p
      rw [hz,show twoSided (z • (1:M)) (1:M) = z • (1:EndM) by
        simp [twoSided,Matrix.smul_kronecker]]
      exact (groupAlgebra V).smul_mem (groupAlgebra V).one_mem z
    · obtain ⟨z,hz⟩ := gram h p
      rw [hz,show twoSided (1:M) (z • (1:M)) = z • (1:EndM) by
        simp [twoSided,Matrix.kronecker_smul]]
      exact (groupAlgebra V).smul_mem (groupAlgebra V).one_mem z
    · exact StarAlgebra.mem_adjoin_of_mem ℂ ⟨p,rfl⟩
  · apply StarAlgebra.adjoin_le
    rintro Y ⟨p,rfl⟩
    exact w_mem V p

theorem on_fixed (h : Shape V 1 1 4) :
    ∀ X ∈ actualSectorAlgebra V, ScalarAction (T V) X := by
  intro X hx
  rw [generated h] at hx
  unfold groupAlgebra at hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem X hX =>
    obtain ⟨p,rfl⟩ := hX
    exact ⟨1,by rw [one_smul]; exact (invariant V p).1,
      by rw [one_smul]; exact (invariant V p).2⟩
  | algebraMap r =>
    exact ⟨r,by simp [Algebra.algebraMap_eq_smul_one],by simp [Algebra.algebraMap_eq_smul_one]⟩
  | add X Y _ _ hX hY =>
    obtain ⟨z,hz,hz'⟩ := hX
    obtain ⟨w,hw,hw'⟩ := hY
    exact ⟨z+w,by rw [Matrix.add_mul,hz,hw,add_smul],by rw [Matrix.mul_add,hz',hw',add_smul]⟩
  | mul X Y _ _ hX hY =>
    obtain ⟨z,hz,hz'⟩ := hX
    obtain ⟨w,hw,hw'⟩ := hY
    exact ⟨z*w,by rw [Matrix.mul_assoc,hw,Matrix.mul_smul,hz,smul_smul,mul_comm z w],
      by rw [← Matrix.mul_assoc,hz',Matrix.smul_mul,hw',smul_smul]⟩
  | star X _ hX =>
    obtain ⟨z,hz,hz'⟩ := hX
    have aux (A B : EndM) (he : A*B = z • T V) : Bᴴ*Aᴴ = star z • T V := by
      rw [← Matrix.conjTranspose_mul,he,Matrix.conjTranspose_smul,adj]
    exact ⟨star z,by change Xᴴ * T V = _; simpa only [adj] using aux _ _ hz',
      by change T V * Xᴴ = _; simpa only [adj] using aux _ _ hz⟩

theorem minimal (h : Shape V 1 1 4) :
    IsMinimalCentralSectorProjection (actualSectorAlgebra V) (T V) :=
  scalar_minimal (mem V) (adj V) (idem V) (nonzero V) (on_fixed h)

theorem unique_inactive (h : Shape V 1 1 4) (P : EndM) :
    Inactive V P ↔ P = T V := by
  constructor
  · rintro ⟨hp,hd⟩
    have he : T V * P = P := contains V P fun p =>
      ((hp.1.central _ (faceD_mem V p)).eq.symm.trans (hd p))
    exact (minimal h).2 _ hp.1 (((hp.1.central _ (mem V)).eq).trans he)
  · rintro rfl
    exact ⟨minimal h,vanish_right V⟩

theorem exact_active (h : Shape V 1 1 4) (P : EndM) :
    Active V P ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧ P ≠ T V := by
  constructor
  · rintro ⟨hp,p,hn⟩
    exact ⟨hp,fun he => hn (((unique_inactive h P).mpr he).2 p)⟩
  · rintro ⟨hp,hn⟩
    refine ⟨hp,?_⟩
    by_contra! hh
    exact hn ((unique_inactive h P).mp ⟨hp,hh⟩)





end
end ParentDerivedScalar

