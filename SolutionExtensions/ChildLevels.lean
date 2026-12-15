module
public import SectorQuadraticSum
public import ActiveSectorQuadraticAnalysis
public import PartV6FourChildMassResolution
@[expose] public section
namespace ChildLevels
open BoundaryV2 ChallengeIV ParentDerivedGeneral ParentDerivedActiveResolution
  PartV6FourChildMassResolution ActiveSectorQuadraticAnalysis
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

theorem active_iff_positive (V : U4) (P : EndM) (hp : P ∈ sectors V) :
    P ∈ activeSectors V ↔
    ∃ g : Fin 3, 0 < (spatialQuadratic_pos V P).isHermitian.eigenvalues g := by
  rw [mem_active]
  refine ⟨active_positive_level V P, ?_⟩
  rintro ⟨g,hg⟩
  refine ⟨(mem_sectors V P).mp hp, ?_⟩
  by_contra! hn
  have hz : spatialQuadratic V P = 0 := by
    unfold spatialQuadratic
    rw [SectorQuadraticSum.sample_formula]
    have ha (X : M) : act (0:EndM) X = 0 := by
      ext r s
      simp [act]
    simp [hn,sampleRightGram,sampleLeftGram,ha]
  rw [(spatialQuadratic_pos V P).isHermitian.eigenvalues_eq_zero_iff.mpr hz] at hg
  exact lt_irrefl (0:ℝ) hg

theorem child_completeness (V : U4) :
    (∑ P ∈ activeSectors V, ∑ a : Fin 4,
      (childSpatial V a * spatialQuadratic V P * (childSpatial V a)ᴴ).trace) =
      (spatialQuadratic V 1).trace := by
  simp_rw [child_trace_sum]
  rw [← Matrix.trace_sum, SectorQuadraticSum.total_quadratic]

theorem level_sum (V : U4) :
    (∑ P ∈ activeSectors V, ∑ i : Fin 3,
      ((spatialQuadratic_pos V P).isHermitian.eigenvalues i : ℂ)) =
    (spatialQuadratic V 1).trace := by
  have h (P : EndM) : (∑ i : Fin 3,
      ((spatialQuadratic_pos V P).isHermitian.eigenvalues i : ℂ)) =
    (spatialQuadratic V P).trace := by
    simpa using (spatialQuadratic_pos V P).isHermitian.trace_eq_sum_eigenvalues.symm
  simp_rw [h]
  rw [← Matrix.trace_sum, SectorQuadraticSum.total_quadratic]

end
end ChildLevels
