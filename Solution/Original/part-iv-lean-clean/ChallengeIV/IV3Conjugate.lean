module
public import ChallengeIV.IV3Quadratic
@[expose] public section

namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open BoundaryV2
open scoped Matrix BigOperators ComplexOrder

def adjointSector (P : EndM) : EndM := fun i j => star (P (i.2,i.1) (j.2,j.1))

theorem adjoint_sector_apply (P : EndM) (X : M) :
    act (adjointSector P) X = (act P Xᴴ)ᴴ := by
  ext i j
  change (∑ a : Index × Index, star (P (j,i) (a.2,a.1))*X a.1 a.2) =
    star (∑ a : Index × Index, P (j,i) a * star (X a.2 a.1))
  simp only [star_sum,star_mul',star_star]
  let f (a : Index × Index) : ℂ := star (P (j,i) a)*X a.2 a.1
  have he := (Equiv.prodComm Index Index).sum_comp f
  change (∑ a, f ((Equiv.prodComm Index Index) a)) = _
  rw [he]

theorem defect_respects_adjoint (V : U4) (μ ν : Fin 4) (X : M) :
    act (defect V μ ν) Xᴴ = (act (defect V μ ν) X)ᴴ := by
  rw [defect_apply,defect_apply]
  simp only [adjointAction,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem selected_sample_conjugate (V : U4) (P : EndM) (s : SampleIndex) :
    selectedSamples V (adjointSector P) s =
      (selectedSamples V P (s.1,(s.2.2,s.2.1)))ᴴ := by
  rw [selectedSamples,adjoint_sector_apply]
  rw [← defect_respects_adjoint]
  have he : (E s.2.1 s.2.2 : M)ᴴ = E s.2.2 s.2.1 := by simp [E]
  rw [he]
  rfl

theorem selected_quadratic_conjugate (V : U4) (P : EndM) :
    quadraticDefectMatrix (selectedSamples V (adjointSector P)) =
      quadraticDefectMatrix (selectedSamples V P) := by
  let e : SampleIndex ≃ SampleIndex := Equiv.prodCongr (Equiv.refl Face) (Equiv.prodComm Index Index)
  let f (s : SampleIndex) : M :=
    (selectedSamples V P s)ᴴ*selectedSamples V P s +
      selectedSamples V P s*(selectedSamples V P s)ᴴ
  change (∑ s, _) = ∑ s, f s
  calc
    _ = ∑ s, f (e s) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [selected_sample_conjugate,Matrix.conjTranspose_conjTranspose]
      exact add_comm _ _
    _ = _ := e.sum_comp f

theorem spatial_quadratic_conjugate (V : U4) (P : EndM) :
    spatialQuadratic V (adjointSector P) = spatialQuadratic V P := by
  rw [spatialQuadratic,spatialQuadratic,selected_quadratic_conjugate]

theorem conjugate_characteristic_roots (V : U4) (P : EndM) :
    (spatialQuadratic V (adjointSector P)).charpoly.roots =
      (spatialQuadratic V P).charpoly.roots := by rw [spatial_quadratic_conjugate]

end
end ChallengeIV
