module
public import ParentDerivedFullCommutant
public import ChallengeIV.IV4ChargeResolution
@[expose] public section

/-! Minimal central factors and central sector count by linear rank.
All coefficient spaces here are determined by the one parent. -/
namespace ParentDerivedFullRank
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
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


theorem hermitian_scalar {V : U4} {P Y : EndM}
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (hy : Y ∈ centre V) (hY : Y.IsHermitian) : Y * P ∈ ℂ ∙ P := by
  obtain ⟨hmem,hcom⟩ := (exact_centre V Y).mp hy
  have hm : StarAlgebra.adjoin ℂ ({Y} : Set EndM) ≤ actualSectorAlgebra V := by
    apply StarAlgebra.adjoin_le
    rintro X hx
    rwa [Set.mem_singleton_iff.mp hx]
  have hs := sectorChargeResolution hY hp.1.selfadjoint hp.1.idempotent (hp.1.central Y hmem)
  obtain ⟨q,_,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.1.trans_ne hp.1.nonzero)
  let Q := P * hermitianSpectralProjector hY q
  have hc : IsCentralSectorProjection (actualSectorAlgebra V) Q :=
    ⟨(actualSectorAlgebra V).mul_mem hp.1.mem (hm (spectralProjection_mem_carrierAlgebra Y hY q)),
      (hs.2.1 q).1,(hs.2.1 q).2.1,hn,fun T ht =>
        (sectorChargeProjector_commutes hY (hp.1.central T ht).symm (hcom T ht).symm q).symm⟩
  have hle : Q * P = Q := by
    rw [← (hp.1.central Q hc.mem).eq]
    unfold Q
    rw [← mul_assoc,hp.1.idempotent]
  have he : Y * Q = (q : ℂ) • Q := (hs.2.1 q).2.2
  rw [hp.2 Q hc hle] at he
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

theorem central_scalar {V : U4} {P X : EndM}
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (hx : X ∈ centre V) : X * P ∈ ℂ ∙ P := by
  have hs : Xᴴ ∈ centre V := by
    obtain ⟨hmem,hcom⟩ := (exact_centre V X).mp hx
    exact (exact_centre V _).mpr ⟨star_mem hmem,
      fun A ha => commute_star_comm.mpr (hcom _ (star_mem ha))⟩
  have ha := hermitian_scalar hp ((centre V).add_mem hx hs)
    (by simp [Matrix.IsHermitian,add_comm])
  have hb := hermitian_scalar hp ((centre V).smul_mem Complex.I ((centre V).sub_mem hx hs))
    (by simp [Matrix.IsHermitian,neg_smul,← smul_neg])
  have hd := (ℂ ∙ P).smul_mem (-Complex.I) hb
  rw [smul_mul_assoc,smul_smul,neg_mul,Complex.I_mul_I,neg_neg,one_smul] at hd
  have he := (ℂ ∙ P).add_mem ha hd
  rw [← add_mul,add_add_sub_cancel,← two_smul ℂ,smul_mul_assoc] at he
  simpa [smul_smul] using (ℂ ∙ P).smul_mem ((2:ℂ)⁻¹) he

def centralPart (V : U4) (P : EndM) : Submodule ℂ EndM :=
  (centre V).map (LinearMap.mulRight ℂ P)

theorem minimal_rank (V : U4) (P : EndM) :
    IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ↔
      projection V P ∧ Module.finrank ℂ (centralPart V P) = 1 := by
  have hle (hp : projection V P) : ℂ ∙ P ≤ centralPart V P := by
    rw [Submodule.span_singleton_le_iff_mem]
    exact ⟨P,hp.1,hp.2.2.1⟩
  constructor
  · intro hp
    have he : projection V P := (projection_iff V P).mpr hp.1
    have h : centralPart V P = ℂ ∙ P := by
      refine le_antisymm ?_ (hle he)
      rintro _ ⟨X,hx,rfl⟩
      exact central_scalar hp hx
    exact ⟨he,by rw [h,finrank_span_singleton hp.1.nonzero]⟩
  · rintro ⟨hp,hr⟩
    refine ⟨(projection_iff V P).mp hp,?_⟩
    have he := Submodule.eq_of_le_of_finrank_eq (hle hp)
      ((finrank_span_singleton hp.2.2.2).trans hr.symm)
    intro Q hq hqp
    have hm : Q ∈ ℂ ∙ P := by
      rw [he]
      exact ⟨Q,((projection_iff V Q).mpr hq).1,hqp⟩
    obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hm
    have hf : z • Q = Q := by
      calc
        _ = Q * (z • P) := by rw [mul_smul_comm,hqp]
        _ = Q := by rw [hz,hq.idempotent]
    have h1 := smul_left_injective ℂ hq.nonzero (hf.trans (one_smul ℂ Q).symm)
    rw [h1,one_smul] at hz
    exact hz.symm



end
end ParentDerivedFullRank

