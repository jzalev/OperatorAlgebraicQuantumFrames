module
public import PartVRetainedSource
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import all Mathlib.Topology.Algebra.Star.Real
@[expose] public section

/-! IV.0(iii): coordinate equivalences preserve the derived minimal
central sectors themselves, not just products of chosen matrices. -/
namespace PartIVCentralCovarianceCoverage
open BoundaryV2 ChallengeIV
open PartVRetainedSource
open scoped Matrix
noncomputable section
set_option autoImplicit false
variable {i : Type*} [Fintype i] [DecidableEq i]

def transportedAlgebra (F : Operator i ≃⋆ₐ[ℂ] Operator i)
    (A : StarSubalgebra ℂ (Operator i)) : StarSubalgebra ℂ (Operator i) :=
  A.comap F.symm.toStarAlgHom

theorem transported_mem (F : Operator i ≃⋆ₐ[ℂ] Operator i)
    (A : StarSubalgebra ℂ (Operator i)) (P : Operator i) :
    F P∈transportedAlgebra F A ↔ P∈A := by
  change F.symm (F P)∈A ↔ P∈A
  rw [F.symm_apply_apply]

theorem transported_twice (F : Operator i ≃⋆ₐ[ℂ] Operator i)
    (A : StarSubalgebra ℂ (Operator i)) :
    transportedAlgebra F.symm (transportedAlgebra F A)=A := by
  ext P
  change F.symm (F P)∈A ↔ P∈A
  rw [F.symm_apply_apply]

theorem central_forward (F : Operator i ≃⋆ₐ[ℂ] Operator i)
    (A : StarSubalgebra ℂ (Operator i)) (P : Operator i)
    (hP : IsCentralSectorProjection A P) :
    IsCentralSectorProjection (transportedAlgebra F A) (F P) := by
  refine ⟨(transported_mem F A P).mpr hP.mem,?_,?_,?_,?_⟩
  · change star (F P)=F P
    rw [← map_star]
    exact congrArg F hP.selfadjoint
  · rw [← map_mul,hP.idempotent]
  · intro h
    exact hP.nonzero (F.injective (h.trans (map_zero F).symm))
  · intro Y hY
    have h := hP.central (F.symm Y) hY
    change F P*Y=Y*F P
    have he := congrArg F h.eq
    simpa only [map_mul,F.apply_symm_apply] using he

theorem minimal_forward (F : Operator i ≃⋆ₐ[ℂ] Operator i)
    (A : StarSubalgebra ℂ (Operator i)) (P : Operator i)
    (hP : IsMinimalCentralSectorProjection A P) :
    IsMinimalCentralSectorProjection (transportedAlgebra F A) (F P) := by
  refine ⟨central_forward F A P hP.1,?_⟩
  intro Q hQ hQP
  have hback := central_forward F.symm (transportedAlgebra F A) Q hQ
  rw [transported_twice] at hback
  have hprod : F.symm Q*P=F.symm Q := by
    have h := congrArg F.symm hQP
    simpa only [map_mul,F.symm_apply_apply] using h
  have he := hP.2 (F.symm Q) hback hprod
  simpa only [F.apply_symm_apply] using congrArg F he

theorem minimal_iff (F : Operator i ≃⋆ₐ[ℂ] Operator i)
    (A : StarSubalgebra ℂ (Operator i)) (P : Operator i) :
    IsMinimalCentralSectorProjection (transportedAlgebra F A) (F P) ↔
      IsMinimalCentralSectorProjection A P := by
  constructor
  · intro h
    have hb := minimal_forward F.symm (transportedAlgebra F A) (F P) h
    simpa only [transported_twice,F.symm_apply_apply] using hb
  · exact minimal_forward F A P

def sectorEquiv (F : Operator i ≃⋆ₐ[ℂ] Operator i)
    (A : StarSubalgebra ℂ (Operator i)) :
    {P // IsMinimalCentralSectorProjection A P} ≃
      {Q // IsMinimalCentralSectorProjection (transportedAlgebra F A) Q} where
  toFun P := ⟨F P.val,minimal_forward F A P.val P.property⟩
  invFun Q := ⟨F.symm Q.val,by
    have h := minimal_forward F.symm (transportedAlgebra F A) Q.val Q.property
    simpa only [transported_twice] using h⟩
  left_inv P := Subtype.ext (F.symm_apply_apply P.val)
  right_inv Q := Subtype.ext (F.apply_symm_apply Q.val)

theorem unitary_minimal_iff (U : Matrix.unitaryGroup i ℂ)
    (A : StarSubalgebra ℂ (Operator i)) (P : Operator i) :
    IsMinimalCentralSectorProjection
      (transportedAlgebra (Unitary.conjStarAlgAut ℂ (Operator i) U) A)
      (adjointAction (U:Operator i) P) ↔ IsMinimalCentralSectorProjection A P :=
  minimal_iff _ _ _

theorem selected_sectors_correspond (F : EndM ≃⋆ₐ[ℂ] EndM)
    (A : StarSubalgebra ℂ EndM) (P : EndM) :
    F P∈sectors (transportedAlgebra F A) ↔ P∈sectors A := by
  rw [(sectors_spec _).1,(sectors_spec _).1]
  exact minimal_iff F A P

theorem spectralProjector_eq_cfc {A : Operator i} (hA : A.IsHermitian) (lambda : ℝ) :
    hermitianSpectralProjector hA lambda=cfc (fun r : ℝ => if r=lambda then 1 else 0) A := by
  classical
  rw [hA.cfc_eq]
  simp only [hermitianSpectralProjector,Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply,diagonalSpectralProjector,Function.comp_def]
  congr 2
  ext q r
  simp

omit [DecidableEq i] in
theorem hermitian_image (F : Operator i ≃⋆ₐ[ℂ] Operator i) {A : Operator i}
    (hA : A.IsHermitian) : (F A).IsHermitian := by
  change star (F A)=F A
  rw [← map_star]
  exact congrArg F hA.eq

theorem spectralProjector_covariant (F : Operator i ≃⋆ₐ[ℂ] Operator i)
    {A : Operator i} (hA : A.IsHermitian) (lambda : ℝ) :
    F (hermitianSpectralProjector hA lambda)=
      hermitianSpectralProjector (hermitian_image F hA) lambda := by
  rw [spectralProjector_eq_cfc,spectralProjector_eq_cfc]
  exact F.toStarAlgHom.map_cfc _ A
    (by rw [continuousOn_iff_continuous_domRestrict]; fun_prop)
    F.toAlgEquiv.toLinearMap.continuous_of_finiteDimensional hA (hermitian_image F hA)

theorem corner_intertwining (U : Matrix.unitaryGroup i ℂ) (PL PR : Operator i) :
    twoSided (adjointAction (U:Operator i) PL) (adjointAction (U:Operator i) PR)*
      barredUnitary (U:Operator i)=
        barredUnitary (U:Operator i)*twoSided PL PR := by
  have hu : (U:Operator i)ᴴ*(U:Operator i)=1 := Unitary.coe_star_mul_self U
  have hl : adjointAction (U:Operator i) PL*(U:Operator i)=(U:Operator i)*PL := by
    simp only [adjointAction,Matrix.mul_assoc,hu,Matrix.mul_one]
  have hr : (U:Operator i)ᴴ*adjointAction (U:Operator i) PR=PR*(U:Operator i)ᴴ := by
    simp only [adjointAction,← Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [barredUnitary,twoSided_mul,twoSided_mul,hl,hr]

omit [DecidableEq i] in
theorem transition_covariant (F : Operator i ≃⋆ₐ[ℂ] Operator i) (P D Q : Operator i) :
    F (P*D*Q)=F P*F D*F Q := by simp only [map_mul]

end
end PartIVCentralCovarianceCoverage
