module
public import PartIVRestMassV2
public import PartIVSignatureMultiplicityV2
@[expose] public section

/-!
# IV · Complete defect bimodule of the stationary swap examples

The comparison uses all six oriented plaquettes of each single parent.
It forms the ternary hull before selecting any rectangular corner.
-/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

/-- The uncompressed non-closure operators of the six stationary plaquettes. -/
def stationaryOrientedDefect (V : BoundaryMatrix) (p : Fin 6) : BoundaryDefect :=
  barredUnitary (stationaryPauliParentPlaquette V p) - 1

theorem stationaryOrientedDefect_eq (V : BoundaryMatrix) (p : Fin 6) :
    stationaryOrientedDefect V p = stationaryPauliDefect V (orientedPlaquetteEquiv p).1 := by
  simp only [stationaryOrientedDefect, stationaryPauliParentPlaquette, stationaryPauliDefect,
    oneWindowDefect, actionNonclosureMatrix, actionPlaquetteMatrix_eq_barred, windowPlaquette]

def receivingImaginaryPhase : unitary ℂ :=
  ⟨Complex.I, by constructor <;> simp [Complex.I_mul_I]⟩

@[simp] theorem receivingImaginaryPhase_coe : (receivingImaginaryPhase : ℂ) = Complex.I := rfl

/-- The stationary swap parent at phase (i). Each of its four windows is
derived by the stationary Pauli action on this one parent. -/
def receivingImaginarySwapParent : BoundaryMatrix := spatialSwapParent receivingImaginaryPhase

theorem receivingImaginarySwapParent_unitary : IsMatrixUnitary receivingImaginarySwapParent :=
  spatialSwapParent_unitary receivingImaginaryPhase

@[simp] theorem stationaryOrientedDefect_swap_one (p : Fin 6) :
    stationaryOrientedDefect (spatialSwapParent 1) p = 0 := by
  unfold stationaryOrientedDefect
  rw [spatialSwapParent_plaquette]
  have h : spatialSwapPlaquetteInPauli (1 : unitary ℂ) p = 1 := by
    ext a b
    fin_cases p <;> fin_cases a <;> fin_cases b <;>
      norm_num [spatialSwapPlaquetteInPauli, Matrix.diagonal_apply, Matrix.one_apply]
  rw [h, barredUnitary_one, sub_self]

theorem stationaryCompleteDefectBimodule_swap_one :
    completeDefectBimodule (stationaryOrientedDefect (spatialSwapParent 1)) = ⊥ := by
  unfold completeDefectBimodule
  rw [← ternaryHull_bot]
  congr 1
  apply le_antisymm
  · rw [defectSeed, Submodule.span_le]
    rintro Y ⟨p, X, rfl⟩
    rw [stationaryOrientedDefect_swap_one]
    change act 0 X ∈ (⊥ : Submodule ℂ BoundaryMatrix)
    rw [Submodule.mem_bot]
    ext a b
    simp [act]
  · exact bot_le

/-- For phase (i), the nonidentity plaquettes have opposite signs on the
two coordinate pairs. Their barred actions have the same signs. -/
def receivingSwapSide (a : Fin 4) : Bool := decide (a = 1 ∨ a = 2)

private def receivingSwapPlaquetteEntry (p : Fin 6) (a : Fin 4) : ℂ :=
  if p = 2 then (if receivingSwapSide a then -1 else 1)
  else if p = 3 then (if receivingSwapSide a then 1 else -1) else 1

private theorem receivingImaginarySwapPlaquette_diagonal (p : Fin 6) :
    stationaryPauliParentPlaquette receivingImaginarySwapParent p =
      Matrix.diagonal (receivingSwapPlaquetteEntry p) := by
  rw [receivingImaginarySwapParent, spatialSwapParent_plaquette]
  have h : (receivingImaginaryPhase : ℂ)^2 = -1 := Complex.I_sq
  have hs : (star (receivingImaginaryPhase : ℂ))^2 = -1 := by
    simpa only [star_pow, star_neg, star_one] using congrArg star h
  simp only [spatialSwapPlaquetteInPauli, h, hs]
  ext a b
  fin_cases p <;> fin_cases a <;> fin_cases b <;>
    norm_num [receivingSwapPlaquetteEntry, receivingSwapSide, Matrix.one_apply, Matrix.diagonal_apply]

/-- The action coordinates index the entire window. In the two nonidentity
plaquettes, every cross-pair matrix entry is multiplied by (-2). -/
theorem stationaryOrientedDefect_imaginarySwap_diagonal (p : Fin 6) :
    stationaryOrientedDefect receivingImaginarySwapParent p =
      Matrix.diagonal (fun a : Fin 4 × Fin 4 =>
        if (p = 2 ∨ p = 3) ∧ receivingSwapSide a.1 ≠ receivingSwapSide a.2
        then (-2 : ℂ) else 0) := by
  rw [stationaryOrientedDefect, receivingImaginarySwapPlaquette_diagonal]
  simp only [barredUnitary, twoSided, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
  rw [← Matrix.diagonal_one' (n := Fin 4 × Fin 4) (α := ℂ), Matrix.diagonal_sub]
  apply congrArg Matrix.diagonal
  funext a
  rcases a with ⟨a, b⟩
  by_cases h₂ : p = 2 <;> by_cases h₃ : p = 3 <;>
    cases ha : receivingSwapSide a <;> cases hb : receivingSwapSide b <;>
    norm_num [receivingSwapPlaquetteEntry, h₂, h₃, ha, hb]

theorem stationaryOrientedDefect_imaginarySwap_apply
    (p : Fin 6) (X : BoundaryMatrix) (a b : Fin 4) :
    act (stationaryOrientedDefect receivingImaginarySwapParent p) X a b =
      if (p = 2 ∨ p = 3) ∧ receivingSwapSide a ≠ receivingSwapSide b
      then (-2 : ℂ) * X a b else 0 := by
  rw [stationaryOrientedDefect_imaginarySwap_diagonal]
  simp only [act, Matrix.mulVec_diagonal, vec]
  split <;> simp_all

theorem stationaryOrientedDefect_imaginarySwap_ne_zero :
    stationaryOrientedDefect receivingImaginarySwapParent 2 ≠ 0 := by
  intro h
  have he := congrArg (fun D : BoundaryDefect => D (1, 0) (1, 0)) h
  rw [stationaryOrientedDefect_imaginarySwap_diagonal] at he
  norm_num [receivingSwapSide, Matrix.diagonal_apply] at he

/-- The direct sum of both off-diagonal rectangles for the plaquette signs. -/
def receivingSwapOffDiagonal : Submodule ℂ BoundaryMatrix where
  carrier := {X | ∀ a b, receivingSwapSide a = receivingSwapSide b → X a b = 0}
  zero_mem' := by intro a b _; rfl
  add_mem' := by
    intro X Y hX hY a b hab
    change X a b + Y a b = 0
    rw [hX a b hab, hY a b hab, add_zero]
  smul_mem' := by
    intro c X hX a b hab
    change c * X a b = 0
    rw [hX a b hab, mul_zero]

/-- Matrices supported on the two diagonal sign blocks. -/
def receivingSwapBlockDiagonal : Submodule ℂ BoundaryMatrix where
  carrier := {X | ∀ a b, receivingSwapSide a ≠ receivingSwapSide b → X a b = 0}
  zero_mem' := by intro a b _; rfl
  add_mem' := by
    intro X Y hX hY a b hab
    change X a b + Y a b = 0
    rw [hX a b hab, hY a b hab, add_zero]
  smul_mem' := by
    intro c X hX a b hab
    change c * X a b = 0
    rw [hX a b hab, mul_zero]

private theorem receivingSwap_product_mem_diagonal
    {X Y : BoundaryMatrix} (hX : X ∈ receivingSwapOffDiagonal)
    (hY : Y ∈ receivingSwapOffDiagonal) : X * Yᴴ ∈ receivingSwapBlockDiagonal := by
  intro a c hac
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro d _
  by_cases had : receivingSwapSide a = receivingSwapSide d
  · rw [hX a d had, zero_mul]
  · have hcd : receivingSwapSide c = receivingSwapSide d := by
      cases ha : receivingSwapSide a <;> cases hc : receivingSwapSide c <;>
        cases hd : receivingSwapSide d <;> simp_all
    rw [Matrix.conjTranspose_apply, hY c d hcd, star_zero, mul_zero]

private theorem receivingSwapOffDiagonal_ternary : IsTernaryClosed receivingSwapOffDiagonal := by
  intro X Y Z hX hY hZ a b hab
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro c _
  by_cases hcb : receivingSwapSide c = receivingSwapSide b
  · rw [hZ c b hcb, mul_zero]
  · have hac : receivingSwapSide a ≠ receivingSwapSide c := by
      intro h
      exact hcb (h.symm.trans hab)
    rw [receivingSwap_product_mem_diagonal hX hY a c hac, zero_mul]

/-- All six defects together produce exactly the two opposite rectangles.
The defect at index 2 alone already has that full range. -/
theorem stationaryCompleteDefectBimodule_imaginarySwap :
    completeDefectBimodule (stationaryOrientedDefect receivingImaginarySwapParent) =
      receivingSwapOffDiagonal := by
  unfold completeDefectBimodule
  apply le_antisymm
  · apply ternaryHull_minimal _ _ _ receivingSwapOffDiagonal_ternary
    rw [defectSeed, Submodule.span_le]
    rintro Y ⟨p, X, rfl⟩ a b hab
    rw [stationaryOrientedDefect_imaginarySwap_apply]
    simp [hab]
  · intro X hX
    apply le_ternaryHull
    apply Submodule.subset_span
    refine ⟨2, (-1 / 2 : ℂ) • X, ?_⟩
    ext a b
    rw [stationaryOrientedDefect_imaginarySwap_apply]
    change X a b = if (2 = (2 : Fin 6) ∨ 2 = 3) ∧
      receivingSwapSide a ≠ receivingSwapSide b then (-2 : ℂ) * ((-1 / 2 : ℂ) * X a b)
      else 0
    by_cases hab : receivingSwapSide a = receivingSwapSide b
    · simp [hab, hX a b hab]
    · simp [hab]
      ring

theorem stationaryCompleteDefectBimodule_imaginarySwap_ne_bot :
    completeDefectBimodule (stationaryOrientedDefect receivingImaginarySwapParent) ≠ ⊥ := by
  rw [stationaryCompleteDefectBimodule_imaginarySwap]
  intro h
  have hmem : boundaryMatrixUnit 1 0 ∈ receivingSwapOffDiagonal := by
    intro a b hab
    have hn : ¬ (1 = a ∧ 0 = b) := by
      rintro ⟨ha, hb⟩
      rw [← ha, ← hb] at hab
      norm_num [receivingSwapSide] at hab
    simp [boundaryMatrixUnit, hn]
  rw [h, Submodule.mem_bot] at hmem
  have he := congrArg (fun X : BoundaryMatrix => X 1 0) hmem
  norm_num [boundaryMatrixUnit] at he

private theorem receivingSwapOffDiagonal_matrixUnit {a b : Fin 4}
    (hab : receivingSwapSide a ≠ receivingSwapSide b) : E a b ∈ receivingSwapOffDiagonal := by
  intro i j hij
  have h : ¬(a = i ∧ b = j) := by
    rintro ⟨rfl, rfl⟩
    exact hab hij
  simp [E, h]

private theorem receivingSwapOffDiagonal_adjoint {X : BoundaryMatrix}
    (hX : X ∈ receivingSwapOffDiagonal) : Xᴴ ∈ receivingSwapOffDiagonal := by
  intro a b hab
  rw [Matrix.conjTranspose_apply, hX b a hab.symm, star_zero]

private theorem receivingSwap_leftAlgebra :
    leftAlgebraSpace receivingSwapOffDiagonal = receivingSwapBlockDiagonal := by
  apply le_antisymm
  · rw [leftAlgebraSpace, Submodule.span_le]
    rintro A ⟨X, hX, Y, hY, rfl⟩
    exact receivingSwap_product_mem_diagonal hX hY
  · intro A hA
    rw [Matrix.matrix_eq_sum_single A]
    apply Submodule.sum_mem
    intro a _
    apply Submodule.sum_mem
    intro b _
    by_cases hab : receivingSwapSide a = receivingSwapSide b
    · let c : Fin 4 := if receivingSwapSide a then 0 else 1
      have hac : receivingSwapSide a ≠ receivingSwapSide c := by
        dsimp only [c]
        cases receivingSwapSide a <;> decide
      have hbc : receivingSwapSide b ≠ receivingSwapSide c := by simpa only [← hab] using hac
      have hE : E a b ∈ leftAlgebraSpace receivingSwapOffDiagonal := by
        apply Submodule.subset_span
        refine ⟨E a c, receivingSwapOffDiagonal_matrixUnit hac, E b c,
          receivingSwapOffDiagonal_matrixUnit hbc, ?_⟩
        simp [E, Matrix.single_mul_single_same]
      simpa [E] using (leftAlgebraSpace receivingSwapOffDiagonal).smul_mem (A a b) hE
    · simp [hA a b hab]

private theorem receivingSwap_rightAlgebra :
    rightAlgebraSpace receivingSwapOffDiagonal = receivingSwapBlockDiagonal := by
  have hproducts : rightProducts receivingSwapOffDiagonal = leftProducts receivingSwapOffDiagonal := by
    ext A
    constructor
    · rintro ⟨X, hX, Y, hY, rfl⟩
      exact ⟨Xᴴ, receivingSwapOffDiagonal_adjoint hX,
        Yᴴ, receivingSwapOffDiagonal_adjoint hY, by rw [Matrix.conjTranspose_conjTranspose]⟩
    · rintro ⟨X, hX, Y, hY, rfl⟩
      exact ⟨Xᴴ, receivingSwapOffDiagonal_adjoint hX,
        Yᴴ, receivingSwapOffDiagonal_adjoint hY, by rw [Matrix.conjTranspose_conjTranspose]⟩
  rw [rightAlgebraSpace, hproducts, ← leftAlgebraSpace, receivingSwap_leftAlgebra]

/-- The products of the complete bimodule generate the two diagonal
carrier algebras on both sides. -/
theorem stationaryCompleteDefectBimodule_imaginarySwap_carriers :
    let E := completeDefectBimodule (stationaryOrientedDefect receivingImaginarySwapParent)
    leftAlgebraSpace E = receivingSwapBlockDiagonal ∧
      rightAlgebraSpace E = receivingSwapBlockDiagonal := by
  simp only [stationaryCompleteDefectBimodule_imaginarySwap]
  exact ⟨receivingSwap_leftAlgebra, receivingSwap_rightAlgebra⟩

/-- A left sign block links to the right block with the opposite sign. -/
def receivingSwapLinkingSide : Fin 4 ⊕ Fin 4 → Bool
  | .inl a => receivingSwapSide a
  | .inr a => !(receivingSwapSide a)

theorem receivingSwap_carrierBlock_sizes :
    Fintype.card {a : Fin 4 // receivingSwapSide a = false} = 2 ∧
      Fintype.card {a : Fin 4 // receivingSwapSide a = true} = 2 := by decide

theorem receivingSwap_linkingBlock_sizes :
    Fintype.card {a : Fin 4 ⊕ Fin 4 // receivingSwapLinkingSide a = false} = 4 ∧
      Fintype.card {a : Fin 4 ⊕ Fin 4 // receivingSwapLinkingSide a = true} = 4 := by decide

/-- With the two inherited carrier algebras and both defect rectangles,
the complete linking matrices are exactly the two full sign blocks. -/
theorem stationaryCompleteDefectBimodule_imaginarySwap_linking
    (A X Y B : BoundaryMatrix) :
    let E := completeDefectBimodule (stationaryOrientedDefect receivingImaginarySwapParent)
    (A ∈ leftAlgebraSpace E ∧ X ∈ E ∧ Y ∈ E ∧ B ∈ rightAlgebraSpace E) ↔
      ∀ u v, receivingSwapLinkingSide u ≠ receivingSwapLinkingSide v →
        Matrix.fromBlocks A X Y B u v = 0 := by
  simp only [stationaryCompleteDefectBimodule_imaginarySwap, receivingSwap_leftAlgebra,
    receivingSwap_rightAlgebra]
  have mixedLeft (x y : Bool) : (x ≠ Bool.not y) ↔ x = y := by cases x <;> cases y <;> decide
  have mixedRight (x y : Bool) : (Bool.not x ≠ y) ↔ x = y := by cases x <;> cases y <;> decide
  have rightRight (x y : Bool) : (Bool.not x ≠ Bool.not y) ↔ x ≠ y := by
    cases x <;> cases y <;> decide
  constructor
  · rintro ⟨hA, hX, hY, hB⟩ (a | a) (b | b) hab
    · exact hA a b hab
    · exact hX a b ((mixedLeft _ _).1 hab)
    · exact hY a b ((mixedRight _ _).1 hab)
    · exact hB a b ((rightRight _ _).1 hab)
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro a b hab
      exact h (.inl a) (.inl b) hab
    · intro a b hab
      exact h (.inl a) (.inr b) ((mixedLeft _ _).2 hab)
    · intro a b hab
      exact h (.inr a) (.inl b) ((mixedRight _ _).2 hab)
    · intro a b hab
      exact h (.inr a) (.inr b) ((rightRight _ _).2 hab)

/-- For any complete pair of left and right decompositions, the collection
of all corner-to-corner transitions reconstructs the represented defect. -/
theorem stationaryImaginarySwap_nonzero_transition
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (hL : PL.support = 1) (hR : PR.support = 1) :
    ∃ a b : L × R,
      signatureDefectBlock PL PR (stationaryOrientedDefect receivingImaginarySwapParent 2) a b ≠ 0 := by
  by_contra! h
  apply stationaryOrientedDefect_imaginarySwap_ne_zero
  rw [← signatureDefectBlock_sum PL PR hL hR
    (stationaryOrientedDefect receivingImaginarySwapParent 2)]
  simp [h]

theorem stationarySwap_defectFamilies_ne :
    stationaryOrientedDefect (spatialSwapParent 1) ≠
      stationaryOrientedDefect receivingImaginarySwapParent := by
  intro h
  apply stationaryOrientedDefect_imaginarySwap_ne_zero
  rw [← congrFun h 2, stationaryOrientedDefect_swap_one]

theorem stationarySwap_transitionFamilies_ne
    {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (hL : PL.support = 1) (hR : PR.support = 1) :
    ∃ a b : L × R,
      signatureDefectBlock PL PR (stationaryOrientedDefect (spatialSwapParent 1) 2) a b ≠
      signatureDefectBlock PL PR (stationaryOrientedDefect receivingImaginarySwapParent 2) a b := by
  obtain ⟨a, b, h⟩ := stationaryImaginarySwap_nonzero_transition PL PR hL hR
  refine ⟨a, b, ?_⟩
  simpa only [stationaryOrientedDefect_swap_one, signatureDefectBlock, mul_zero, zero_mul,
    ne_comm] using h














end
end BoundaryV2
