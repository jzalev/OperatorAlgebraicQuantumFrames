module
public import ParentDerivedRepresentationTypes
public import ParentDerivedComplete
public import CarrierTypesBound
@[expose] public section

/-! The joint fixed projection of the six adjoint actions is obtained
directly from the kernel of the sum of the six squares. -/
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ParentDerivedFullCarrier ParentDerivedFullCommutant
  ParentDerivedFullWords ParentDerivedRepresentation ActualJointSpectrum
  ParentDerivedGeneral ParentDerivedQuadratic CarrierTypes
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 12000

private theorem spectralProjection_mem_carrierAlgebra
    (A : EndM) (hA : A.IsHermitian) (level : ℝ) :
    hermitianSpectralProjector hA level ∈ StarAlgebra.adjoin ℂ ({A} : Set EndM) := by
  classical
  let φ := Unitary.conjStarAlgAut ℂ EndM hA.eigenvectorUnitary
  let f : Unit → (Index × Index) → ℂ := fun _ i => (hA.eigenvalues i : ℂ)
  let S := StarAlgebra.adjoin ℂ ({A} : Set EndM)
  have hdiag : φ (Matrix.diagonal (f ())) = A := hA.spectral_theorem.symm
  have hle : diagonalTestAlgebra f ≤ S.comap φ.toStarAlgHom := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨⟨⟩, rfl⟩
    change φ (Matrix.diagonal (f ())) ∈ S
    rw [hdiag]
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Set.mem_singleton A)
  change φ (diagonalSpectralProjector hA.eigenvalues level) ∈ S
  by_cases h : ∃ i, hA.eigenvalues i = level
  · obtain ⟨i, hi⟩ := h
    have hP : diagonalSpectralProjector hA.eigenvalues level = diagonalJointSector f i := by
      rw [← hi, diagonalSpectralProjector, diagonalJointSector]
      congr 1
      funext j
      simp [f]
    rw [hP]
    exact hle (diagonalJointSector_mem f i)
  · have hP : diagonalSpectralProjector hA.eigenvalues level = 0 := by
      rw [diagonalSpectralProjector, ← Matrix.diagonal_zero]
      congr 1
      funext i
      exact ite_eq_right (fun hi => h ⟨i, hi⟩)
    rw [hP, map_zero]
    exact zero_mem S



def totalSquare (V : U4) : EndM := ∑ p : Face, (faceD V p)ᴴ * faceD V p

theorem herm (V : U4) : (totalSquare V).IsHermitian := by
  simp only [Matrix.IsHermitian,totalSquare,Matrix.conjTranspose_sum,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

def T (V : U4) : EndM := hermitianSpectralProjector (herm V) 0

theorem mem (V : U4) : T V ∈ actualSectorAlgebra V := by
  have sub : StarAlgebra.adjoin ℂ ({totalSquare V} : Set EndM) ≤ actualSectorAlgebra V := by
    apply StarAlgebra.adjoin_le
    rintro X h
    rw [Set.mem_singleton_iff.mp h]
    unfold totalSquare
    apply (actualSectorAlgebra V).sum_mem
    intro p _
    have hm := (actualSectorAlgebra V).star_mem' (faceD_mem V p)
    rw [Matrix.star_eq_conjTranspose] at hm
    exact (actualSectorAlgebra V).mul_mem hm (faceD_mem V p)
  exact sub (spectralProjection_mem_carrierAlgebra _ (herm V) 0)

theorem adj (V : U4) : (T V)ᴴ = T V := hermitianSpectralProjector_selfadjoint _ _
theorem idem (V : U4) : T V * T V = T V := hermitianSpectralProjector_idempotent _ _

theorem vanishes (V : U4) (p : Face) : faceD V p * T V = 0 := by
  have h : T V * totalSquare V * T V = 0 := by
    simpa only [T,Complex.ofReal_zero,zero_smul] using
      hermitianSpectralProjector_sandwich (herm V) 0
  let f (q : Face) := ((faceD V q * T V)ᴴ * (faceD V q * T V)).trace
  have hh : (∑ q, f q) = 0 := by
    have ht := congrArg Matrix.trace h
    simp only [totalSquare,Finset.mul_sum,Finset.sum_mul,Matrix.trace_sum,Matrix.trace_zero,
      mul_assoc] at ht
    simpa only [f,Matrix.conjTranspose_mul,adj,mul_assoc] using ht
  have hp (q : Face) (_ : q ∈ (Finset.univ : Finset Face)) : 0 ≤ f q :=
    (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg hp).mp hh p (Finset.mem_univ p))

theorem invariant (V : U4) (p : Face) :
    barredUnitary (W V p) * T V = T V ∧ T V * barredUnitary (W V p) = T V := by
  let U := barredUnitary (W V p)
  have h : (U-1)*T V = 0 := vanishes V p
  rw [sub_mul,one_mul,sub_eq_zero] at h
  have hu : Uᴴ * U = 1 := (barredUnitary_unitary (w_unitary V p)).1
  have hh := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,adj] at hh
  refine ⟨h,?_⟩
  change T V * U = T V
  calc
    _ = (T V * Uᴴ) * U := congrArg (fun X => X * U) hh.symm
    _ = _ := by rw [mul_assoc,hu,mul_one]

theorem vanish_right (V : U4) (p : Face) : T V * faceD V p = 0 := by
  change T V * (barredUnitary (W V p)-1) = 0
  rw [mul_sub,(invariant V p).2,mul_one,sub_self]

theorem zero_level {Y : EndM} (hy : Y.IsHermitian) (x : (Index × Index) → ℂ)
    (hx : Y *ᵥ x = 0) : hermitianSpectralProjector hy 0 *ᵥ x = x := by
  classical
  let F := hermitianSpectralProjector hy
  have H := sectorChargeResolution hy (Matrix.conjTranspose_one (n:=Index × Index) (α:=ℂ))
    (one_mul _) (Commute.one_left Y)
  have S : (∑ z ∈ Finset.univ.image hy.eigenvalues, F z) = 1 := by
    simpa only [F,one_mul] using H.1
  have hold (q : ℝ) : F 0 *ᵥ (F q *ᵥ x) = F q *ᵥ x := by
    by_cases hq : q = 0
    · subst q
      rw [Matrix.mulVec_mulVec,show F 0 * F 0 = F 0 from hermitianSpectralProjector_idempotent _ _]
    have hz : F q * Y = (q:ℂ) • F q := by
      rw [← (commute_hermitianChargeProjector hy (Commute.refl Y) q).eq]
      simpa only [F,one_mul] using (H.2.1 q).2.2
    have hz' : (q:ℂ) • (F q *ᵥ x) = 0 := by
      rw [← Matrix.smul_mulVec,← hz,← Matrix.mulVec_mulVec,hx,Matrix.mulVec_zero]
    rw [(smul_eq_zero.mp hz').resolve_left (by exact_mod_cast hq),Matrix.mulVec_zero]
  have hs : (∑ q ∈ Finset.univ.image hy.eigenvalues, F q *ᵥ x) = x := by
    rw [← Matrix.sum_mulVec,S,Matrix.one_mulVec]
  change F 0 *ᵥ x = x
  calc
    _ = F 0 *ᵥ (∑ q ∈ Finset.univ.image hy.eigenvalues, F q *ᵥ x) := by rw [hs]
    _ = x := by rw [Matrix.mulVec_sum]; simp only [hold,hs]




end
end ParentDerivedScalar

