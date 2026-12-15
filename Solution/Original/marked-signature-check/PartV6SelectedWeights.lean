module
public import PartV6FramePairCheck
public import PartV6ExpansionCheck
@[expose] public section

/-! V.6(v) on the generated observer branch. The common weights of the
incoming and receiving configurations are calculated from the selected
joint density. The matched positions remain inputs to the spatial test. -/
namespace PartV6SelectedWeights
open BoundaryV2 ChallengeIV PartV6ExpansionCheck
open PartVRegionalResponse PartVRegionalCount PartVOccurrenceProducts
open scoped ComplexOrder Matrix BigOperators
noncomputable section
set_option autoImplicit false

local instance sourceDecidableEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m

def weight (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k) (μ : Fin 4)
    (η : Word L) : ℝ := (diagonalBlock (incomingSource W k j L m μ) η).trace.re

theorem weight_nonnegative (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (μ : Fin 4) (η : Word L) : 0 ≤ weight W k L m j μ η := by
  have h := ((incomingSource_positive W k j L m μ).submatrix
    (fun a : Copies Source m => (η,a))).trace_nonneg
  exact (Complex.nonneg_iff.mp h).1

theorem sum_weight (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (μ : Fin 4) : ∑ η, weight W k L m j μ η = (incomingSource W k j L m μ).trace.re := by
  simp only [weight, diagonalBlock, Matrix.trace, Matrix.diag, Matrix.submatrix_apply,
    Fintype.sum_prod_type, Complex.re_sum]

/-- Each of the two measured distances is formed on the same compatible
configuration. A zero residual tests every configuration of positive weight. -/
theorem selected_residual_zero_iff (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (μ : Fin 4) (a b aNext bNext : Word L → EventPoint) :
    let w := weight W k L m j μ
    let d := fun η => PartVDistanceResponse.spatialDistance (a η) (b η)
    let dNext := fun η => PartVDistanceResponse.spatialDistance (aNext η) (bNext η)
    0 < baseline w d →
      (residual w d dNext = 0 ↔ ∀ η, 0 < w η → dNext η = fit w d dNext * d η) := by
  intro w d dNext h
  exact residual_zero_iff w d dNext (weight_nonnegative W k L m j μ) h




end
end PartV6SelectedWeights
