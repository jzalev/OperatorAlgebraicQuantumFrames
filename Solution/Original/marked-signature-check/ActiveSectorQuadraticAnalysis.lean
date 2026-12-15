module
public import SpatialQuadraticKernelAnalysis
public import BranchClassificationSectors
@[expose] public section

namespace ActiveSectorQuadraticAnalysis
open ChallengeIV BoundaryV2 SpatialQuadraticKernelAnalysis
open BranchClassificationSectors ParentDerivedGeneral
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

theorem matrix_unit_entry (D : EndM) (a b i j : Index) :
    act D (E a b) i j = D (i,j) (a,b) := by
  have hv : vec (E a b) = Pi.single (a,b) (1:ℂ) := by
    funext ⟨c,d⟩
    simp [vec,E,Matrix.single_apply,Pi.single_apply,Prod.mk.injEq,eq_comm]
  change (D *ᵥ vec (E a b)) (i,j) = _
  rw [hv]
  simp

theorem zero_samples (V : U4) (P : EndM)
    (h : ∀ s : SampleIndex, selectedSamples V P s=0) :
    ∀ p : Face, P * defect V p.val.1 p.val.2=0 := by
  intro p
  ext ⟨i,j⟩ ⟨a,b⟩
  have hs := h ⟨p,(a,b)⟩
  change act P (act (defect V p.val.1 p.val.2) (E a b))=0 at hs
  rw [← act_comp] at hs
  have he := congrFun (congrFun hs i) j
  simpa only [matrix_unit_entry,Matrix.zero_apply] using he

theorem active_nonzero (V : U4) (P : EndM) (h : Active V P) :
    spatialQuadratic V P ≠ 0 := by
  intro hz
  have hc : ∀ μ ν : Fin 4, Commute P (defect V μ ν) :=
    fun μ ν => h.1.1.central _ (defect_mem V μ ν)
  have hs := (actual_zero_iff V P hc).mp hz
  obtain ⟨p,hn⟩ := h.2
  exact hn (zero_samples V P hs p)

theorem active_positive_level (V : U4) (P : EndM) (h : Active V P) :
    ∃ g : Fin 3, 0 < (spatialQuadratic_pos V P).isHermitian.eigenvalues g := by
  by_contra hn
  have hz : (spatialQuadratic_pos V P).isHermitian.eigenvalues = 0 := by
    funext g
    exact le_antisymm (le_of_not_gt (fun hg => hn ⟨g,hg⟩))
      ((spatialQuadratic_pos V P).eigenvalues_nonneg g)
  exact active_nonzero V P h
    ((spatialQuadratic_pos V P).isHermitian.eigenvalues_eq_zero_iff.mp hz)




end
end ActiveSectorQuadraticAnalysis
