module
public import Solution.WindowGeometry
public import PartIIIV2
@[expose] public section

/-!
# Definite one-step evaluations

A test is a real function on the four outcomes. Its diagonal matrix is the
corresponding real-valued record observable. The algebra of these tests is
defined before any positions. A definite branch acts on this algebra by
its unique unital linear functional supported on that branch.

Calibration is the extra requirement that the one-hop coordinates represent
this functional. The last equivalence shows precisely how much it fixes.
-/

namespace PalomarChallenge.Part9Draft.RecordGeometry
open Part8Draft
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Test := Fin 4 → ℝ

def evaluation (μ : Fin 4) : Test →ₗ[ℝ] ℝ where
  toFun f := f μ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def Supported (μ : Fin 4) (φ : Test →ₗ[ℝ] ℝ) : Prop :=
  φ 1 = 1 ∧ ∀ f : Test, f μ = 0 → φ f = 0

theorem supported_iff (μ : Fin 4) (φ : Test →ₗ[ℝ] ℝ) :
    Supported μ φ ↔ φ = evaluation μ := by
  constructor
  · rintro ⟨hone, hzero⟩
    apply LinearMap.ext
    intro f
    have h := hzero (f - f μ • (1 : Test)) (by simp)
    rw [map_sub, map_smul, hone, smul_eq_mul, mul_one] at h
    exact sub_eq_zero.mp h
  · rintro rfl
    exact ⟨rfl, fun _ h => h⟩

theorem unique_evaluation (μ : Fin 4) :
    ∃! φ : Test →ₗ[ℝ] ℝ, Supported μ φ :=
  ⟨evaluation μ, (supported_iff μ _).mpr rfl, fun φ h => (supported_iff μ φ).mp h⟩

/-- The actual diagonal record observable has the required selected entry. -/
theorem selected_record (μ : Fin 4) (f : Test) :
    recordObservable 1 (fun η => (f (show Unit × Fin 4 from η).2 : ℂ)) ((),μ) ((),μ) =
      (evaluation μ f : ℂ) := by
  simp only [recordObservable, Matrix.diagonal_apply_eq]; rfl

/-- The entries of this vector are obtained from the tree before coordinates. -/
def distanceIndicators (η : BoundaryV2.BranchWord) : Test :=
  fun ν => (1 - (BoundaryV2.forwardDistanceChange ν η : ℝ)) / 2

theorem distance_indicators (μ : Fin 4) (tail : BoundaryV2.BranchWord) :
    distanceIndicators (μ :: tail) = Pi.single μ 1 := by
  funext ν
  by_cases h : ν = μ
  · subst ν
    norm_num [distanceIndicators, BoundaryV2.forwardDistanceChange_eq,
      BoundaryV2.singleton_wordPrefix_cons_iff]
  · norm_num [distanceIndicators, BoundaryV2.forwardDistanceChange_eq,
      BoundaryV2.singleton_wordPrefix_cons_iff, Pi.single_apply, h, Ne.symm h]

theorem definite_indicator (n : ℕ) (μ : Fin 4) (η : Word n) :
    distanceIndicators (wordList (n+1) (firstWord n μ η)) = Pi.single μ 1 := by
  rw [wordList_firstWord, distance_indicators]

/-- Pairing with a test in the real dual of the one-step record algebra. -/
def response (x : EventPoint) : Test →ₗ[ℝ] ℝ where
  toFun f := ∑ ν, x ν * f ν
  map_add' f g := by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ν _
    ring

theorem response_indicator (x : EventPoint) (ν : Fin 4) :
    response x (Pi.single ν 1) = x ν := by
  exact dotProduct_single_one x ν

theorem response_separates {x y : EventPoint}
    (h : ∀ f : Test, response x f = response y f) : x = y := by
  funext ν
  simpa only [response_indicator] using h (Pi.single ν 1)

theorem response_unit (μ : Fin 4) (f : Test) :
    response (Pi.single μ 1) f = f μ := by
  exact single_one_dotProduct μ f

theorem supported_response (μ : Fin 4) (x : EventPoint) :
    Supported μ (response x) ↔ x = Pi.single μ 1 := by
  rw [supported_iff]
  constructor
  · intro h
    apply response_separates
    intro f
    rw [h, response_unit]; rfl
  · rintro rfl
    apply LinearMap.ext
    exact response_unit μ

/-- Explicit bridge from definite records to one-hop displacements.
The two tests say that constants are reproduced and a test vanishing at
the selected outcome contributes zero. Neither condition mentions a path sum. -/
def Calibrated (g : EventRepresentation) : Prop :=
  ∀ k j μ, (∑ ν, g.events k j 1 ((),μ) ν) = 1 ∧
    ∀ f : EventPoint, f μ = 0 → (∑ ν, g.events k j 1 ((),μ) ν * f ν) = 0

theorem calibrated_iff (g : EventRepresentation) :
    Calibrated g ↔ ∀ k j μ, g.events k j 1 ((),μ) = Pi.single μ 1 := by
  have one (x : EventPoint) : response x 1 = ∑ ν, x ν := by
    change (∑ ν, x ν * (1 : Test) ν) = _
    simp
  constructor
  · intro h k j μ
    apply (supported_response μ _).mp
    exact ⟨(one (g.events k j 1 ((),μ))).trans (h k j μ).1, (h k j μ).2⟩
  · intro h k j μ
    have hs := (supported_response μ _).mpr (h k j μ)
    exact ⟨(one (g.events k j 1 ((),μ))).symm.trans hs.1, hs.2⟩

theorem calibrated_by_tree (g : EventRepresentation) :
    Calibrated g ↔ ∀ k j μ (η : BoundaryV2.BranchWord),
      g.events k j 1 ((),μ) = distanceIndicators (μ :: η) := by
  rw [calibrated_iff]
  constructor
  · intro h k j μ η
    rw [distance_indicators, h]
  · intro h k j μ
    exact (h k j μ []).trans (distance_indicators μ [])

end
end PalomarChallenge.Part9Draft.RecordGeometry
