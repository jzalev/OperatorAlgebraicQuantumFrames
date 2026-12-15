module
public import PartIVFundamentalChargeTableV2
public import PartIVGramMarkedSectorV2
@[expose] public section

/-! The relative neutral circle selected by the Bures temporal line,
and the exact test for its survival in the stationary window data. -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

def rootedNeutralPhase (z : unitary ℂ) (a : Fin 4) : unitary ℂ :=
  if a = 0 then 1 else z

/-- Once the common phase is removed by fixing the temporal line, there is
exactly one circle unchanged by every permutation of the spatial lines. -/
theorem rootedNeutralPhase_iff (g : Fin 4 → unitary ℂ) (h0 : g 0 = 1) :
    (∀ s : Equiv.Perm (Fin 4), s 0 = 0 → ∀ a, g (s a) = g a) ↔
      ∃! z : unitary ℂ, g = rootedNeutralPhase z := by
  constructor
  · intro h
    refine ⟨g 1, ?_, ?_⟩
    · funext a
      by_cases ha : a = 0
      · simpa [ha, rootedNeutralPhase] using h0
      · have hh : Equiv.swap (1 : Fin 4) a 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne (by decide) (Ne.symm ha)
        have he := h (Equiv.swap (1 : Fin 4) a) hh 1
        simpa [rootedNeutralPhase, ha] using he
    · intro z hz
      simpa [rootedNeutralPhase] using (congrFun hz (1 : Fin 4)).symm
  · rintro ⟨z, rfl, _⟩ s hs a
    have hz : s a = 0 ↔ a = 0 := by
      exact ⟨fun h => s.injective (h.trans hs.symm), fun h => h.symm ▸ hs⟩
    simp only [rootedNeutralPhase, hz]

def rootedNeutralWindow (z : unitary ℂ) : BoundaryMatrix :=
  Matrix.diagonal fun a => (rootedNeutralPhase z a : ℂ)

theorem rootedNeutralWindow_unitary (z : unitary ℂ) :
    IsMatrixUnitary (rootedNeutralWindow z) := by
  constructor <;>
    simp only [rootedNeutralWindow, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal'] <;>
    rw [← Matrix.diagonal_one'] <;>
    apply congrArg Matrix.diagonal <;>
    funext a
  · exact Unitary.coe_star_mul_self (rootedNeutralPhase z a)
  · exact Unitary.coe_mul_star_self (rootedNeutralPhase z a)

/-- The Hermitian generator of the marked record circle on the operator
window. Its physical identification uses the represented common action. -/
def rootedRecordHypercharge : BoundaryDefect :=
  windowAdjointGenerator rootedSpatialProjector

def rootedRecordCharge (a : SwapTableCell) : ℤ :=
  (if a.1 = 0 then 0 else 1) - (if a.2 = 0 then 0 else 1)

theorem rootedRecordCharge_sum (a : SwapTableCell) :
    rootedRecordCharge a =
      (phaseFundamentalWeight a).1 + (phaseFundamentalWeight a).2.1 +
        (phaseFundamentalWeight a).2.2 := by
  have h : ∀ b : SwapTableCell, rootedRecordCharge b =
      (phaseFundamentalWeight b).1 + (phaseFundamentalWeight b).2.1 +
        (phaseFundamentalWeight b).2.2 := by decide
  exact h a

theorem rootedRecordHypercharge_diagonal :
    rootedRecordHypercharge = Matrix.diagonal (fun a : SwapTableCell =>
      (rootedRecordCharge a : ℂ)) := by
  have h : (1 : BoundaryMatrix) = Matrix.diagonal (fun _ : Fin 4 => (1 : ℂ)) :=
    Matrix.diagonal_one'.symm
  conv_lhs => rw [rootedRecordHypercharge, windowAdjointGenerator, twoSided, twoSided,
    rootedSpatialProjector, h]
  rw [Matrix.diagonal_transpose, Matrix.diagonal_transpose,
    Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext a
  rcases a with ⟨i, j⟩
  by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> norm_num [rootedRecordCharge, hi, hj]

theorem rootedRecordHypercharge_hermitian :
    rootedRecordHypercharge.IsHermitian := by
  rw [rootedRecordHypercharge_diagonal]
  change (Matrix.diagonal _)ᴴ = Matrix.diagonal _
  rw [Matrix.diagonal_conjTranspose]
  apply congrArg Matrix.diagonal
  funext a
  exact star_intCast _

theorem rootedNeutralWindow_action (z : unitary ℂ) (a : SwapTableCell) :
    adjointAction (rootedNeutralWindow z) (E a.1 a.2) =
      ((z ^ rootedRecordCharge a : unitary ℂ) : ℂ) • E a.1 a.2 := by
  exact rootedTemporalSpatialCenter_action z a.1 a.2

private theorem rootedTemporalProjector_eq : rootedTemporalProjector = E 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rootedTemporalProjector, E, Matrix.single_apply, Matrix.diagonal_apply]

/-- This candidate is neutral exactly when the actual plaquettes are
diagonal in the recentered Pauli frame. This tests the marked circle, not
the existence of some other center in a two-sided represented action. -/
theorem rootedRecordHypercharge_neutral_iff (V : BoundaryMatrix) (hV : IsMatrixUnitary V) :
    (∀ A ∈ stationaryGramSectorAlgebra V, Commute rootedRecordHypercharge A) ↔
      ∀ p, stationaryPauliParentPlaquette V p =
        Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a) := by
  rw [stationaryGram_commutes_iff V hV]
  constructor
  · intro h
    apply stationaryPauliFaces_diagonal_of_commutes V hV 0
    intro p
    let W := stationaryPauliParentPlaquette V p
    have hs : Commute rootedSpatialProjector W :=
      (windowAdjointGenerator_commutes_plaquette_iff _ _
        (stationaryPauliFace_unitary V hV p)).1 (h (.inr (.inr p)))
    have ht : rootedTemporalProjector = 1 - rootedSpatialProjector :=
      eq_sub_of_add_eq rootedTemporalProjector_add_rootedSpatialProjector
    rw [← rootedTemporalProjector_eq, ht]
    exact ((Commute.one_left W).sub_left hs).symm
  · intro hd g
    rw [rootedRecordHypercharge_diagonal, stationaryGramAction_diagonal V hV hd]
    change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
    exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

theorem diagonalAdjoint_preserves_diagonalTests
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hd : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (g : Fin 4 → unitary ℂ) :
    ∀ A ∈ stationaryGramSectorAlgebra V,
      Commute (barredUnitary (Matrix.diagonal (fun a => (g a : ℂ)))) A := by
  have hD : barredUnitary (Matrix.diagonal (fun a => (g a : ℂ))) =
      Matrix.diagonal (fun a : SwapTableCell =>
        (g a.1 : ℂ) * star (g a.2 : ℂ)) := by
    simp [barredUnitary, twoSided, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
  rw [stationaryGram_commutes_iff V hV]
  intro test
  rw [hD, stationaryGramAction_diagonal V hV hd]
  change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
  rw [Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

theorem rootedNeutralWindow_preserves_diagonalTests
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (hd : ∀ p, stationaryPauliParentPlaquette V p =
      Matrix.diagonal (fun a => stationaryPauliParentPlaquette V p a a))
    (z : unitary ℂ) :
    ∀ A ∈ stationaryGramSectorAlgebra V, Commute (barredUnitary (rootedNeutralWindow z)) A :=
  diagonalAdjoint_preserves_diagonalTests V hV hd (rootedNeutralPhase z)

/-- A concrete admissible parent for which the marked record circle's
generator fails the complete stationary window test. -/
theorem stationaryFullParent_rootedRecordHypercharge_not_neutral :
    ¬ (∀ A ∈ stationaryGramSectorAlgebra stationaryFullParent,
      Commute rootedRecordHypercharge A) := by
  intro h
  have hd := (rootedRecordHypercharge_neutral_iff stationaryFullParent
    stationaryFullParent_unitary).1 h 0
  let W := stationaryPauliParentPlaquette stationaryFullParent 0
  have he : adjointAction W (E 1 0) 1 3 = (1 / 2 : ℂ) :=
    stationaryFullPlaquette_markedLeakage
  change W = Matrix.diagonal (fun i => W i i) at hd
  rw [hd, adjointAction, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  norm_num [E, Matrix.single_apply] at he

/-- Change the temporal support and the operator by the same frame. -/
theorem windowAdjointGenerator_frameCovariance
    (F H X : BoundaryMatrix) (hF : IsMatrixUnitary F) :
    act (windowAdjointGenerator (adjointAction F H)) (adjointAction F X) =
      adjointAction F (act (windowAdjointGenerator H) X) := by
  rw [windowAdjointGenerator_apply, windowAdjointGenerator_apply,
    ← adjointAction_mul_of_unitary F H X hF, ← adjointAction_mul_of_unitary F X H hF]
  simp [adjointAction, Matrix.mul_sub, Matrix.sub_mul]

/-- The phase carried by the full rectangular action in the derived
cover of the rank-(3,2) group. Shared lift to other sectors is separate. -/
theorem rank32RelativeCircle_weight (z : unitary ℂ) (X : Matrix (Fin 3) (Fin 2) ℂ) :
    let G := rank32CoverPair ((1, 1), z)
    rectangularAction G.1 G.2 X = (z : ℂ) • X := by
  intro G
  change ((((z : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)) * 1) * X) *
    (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ = _
  simp [Matrix.smul_mul]

theorem rank32RelativeCircle_adjointWeight
    (z : unitary ℂ) (X : Matrix (Fin 3) (Fin 2) ℂ) :
    let G := rank32CoverPair ((1, 1), z)
    (rectangularAction G.1 G.2 X)ᴴ = (((z⁻¹ : unitary ℂ) : ℂ)) • Xᴴ := by
  intro G
  rw [rank32RelativeCircle_weight, Matrix.conjTranspose_smul, ← Unitary.star_eq_inv,
    Unitary.coe_star]

theorem rank32RelativeCircle_isCentral (z : unitary ℂ) (G : Rank32FaithfulGroup) :
    Commute (rank32CoverToFaithful ((1, 1), z)) G := by
  obtain ⟨g, rfl⟩ := rank32CoverToFaithful_surjective G
  have h : Commute (((1, 1), z) : Rank32CoverGroup) g := by
    change (((1, 1), z) : Rank32CoverGroup) * g = g * ((1, 1), z)
    rcases g with ⟨⟨A, B⟩, u⟩
    simp [Prod.mul_def, mul_comm z u]
  exact h.map rank32CoverToFaithful











end
end BoundaryV2
