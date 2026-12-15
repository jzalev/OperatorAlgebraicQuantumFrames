module
public import PartIVStationaryLinkingV2
public import PartIVNeutralSignatureV2
@[expose] public section

/-! The two-sided neutral action as one adjoint action on the stationary
linking algebra, with the effective phase action of the half-turn parent. -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators

def defectLinkingUnitary (leftU rightU : BoundaryMatrix) : DefectLinkMatrix :=
  Matrix.fromBlocks leftU 0 0 rightU

theorem defectLinkingUnitary_isUnitary {leftU rightU : BoundaryMatrix}
    (hL : IsMatrixUnitary leftU) (hR : IsMatrixUnitary rightU) :
    IsMatrixUnitary (defectLinkingUnitary leftU rightU) := by
  constructor <;>
    simp [defectLinkingUnitary, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      hL.1, hL.2, hR.1, hR.2, Matrix.fromBlocks_one]

theorem defectLinkingUnitary_adjoint_blocks (leftU rightU A X Y B : BoundaryMatrix) :
    adjointAction (defectLinkingUnitary leftU rightU) (Matrix.fromBlocks A X Yᴴ B) =
      Matrix.fromBlocks (leftU * A * leftUᴴ) (leftU * X * rightUᴴ) (leftU * Y * rightUᴴ)ᴴ
        (rightU * B * rightUᴴ) := by
  simp [adjointAction, defectLinkingUnitary, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.conjTranspose_mul, mul_assoc]

private theorem leftLinkingUnitized_preserves
    (E : Submodule ℂ BoundaryMatrix) (hE : IsTernaryClosed E) (leftU : BoundaryMatrix)
    (h : leftU - 1 ∈ leftAlgebraSpace E) :
    (∀ A ∈ leftAlgebraSpace E, leftU * A * leftUᴴ ∈ leftAlgebraSpace E) ∧
      (∀ X ∈ E, leftU * X ∈ E) := by
  have hstar : leftUᴴ - 1 ∈ leftAlgebraSpace E := by
    simpa [Matrix.conjTranspose_sub] using leftAlgebraSpace_star_closed E h
  have hleft : leftU = 1 + (leftU - 1) := by abel
  have hright : leftUᴴ = 1 + (leftUᴴ - 1) := by abel
  constructor
  · intro A hA
    have hprod : leftU * A ∈ leftAlgebraSpace E := by
      rw [hleft, Matrix.add_mul, one_mul]
      exact add_mem hA (leftAlgebraSpace_mul_closed E hE h hA)
    rw [hright, Matrix.mul_add, mul_one]
    exact add_mem hprod (leftAlgebraSpace_mul_closed E hE hprod hstar)
  · intro X hX
    rw [hleft, Matrix.add_mul, one_mul]
    exact add_mem hX (leftAlgebraSpace_smul_defect E hE h hX)

private theorem rightLinkingUnitized_preserves
    (E : Submodule ℂ BoundaryMatrix) (hE : IsTernaryClosed E) (rightU : BoundaryMatrix)
    (h : rightU - 1 ∈ rightAlgebraSpace E) :
    (∀ B ∈ rightAlgebraSpace E, rightU * B * rightUᴴ ∈ rightAlgebraSpace E) ∧
      (∀ X ∈ E, X * rightUᴴ ∈ E) := by
  have hstar : rightUᴴ - 1 ∈ rightAlgebraSpace E := by
    simpa [Matrix.conjTranspose_sub] using rightAlgebraSpace_star_closed E h
  have hleft : rightU = 1 + (rightU - 1) := by abel
  have hright : rightUᴴ = 1 + (rightUᴴ - 1) := by abel
  constructor
  · intro B hB
    have hprod : rightU * B ∈ rightAlgebraSpace E := by
      rw [hleft, Matrix.add_mul, one_mul]
      exact add_mem hB (rightAlgebraSpace_mul_closed E hE h hB)
    rw [hright, Matrix.mul_add, mul_one]
    exact add_mem hprod (rightAlgebraSpace_mul_closed E hE hprod hstar)
  · intro X hX
    rw [hright, Matrix.mul_add, mul_one]
    exact add_mem hX (defect_smul_rightAlgebraSpace E hE hX hstar)

private theorem defectLinkingUnitized_preserves
    (E : Submodule ℂ BoundaryMatrix) (hE : IsTernaryClosed E)
    {leftU rightU : BoundaryMatrix}
    (hL : leftU - 1 ∈ leftAlgebraSpace E) (hR : rightU - 1 ∈ rightAlgebraSpace E)
    {M : DefectLinkMatrix} (hM : M ∈ defectLinkingAlgebra E hE) :
    adjointAction (defectLinkingUnitary leftU rightU) M ∈ defectLinkingAlgebra E hE := by
  obtain ⟨A, X, Y, B, hA, hX, hY, hB, rfl⟩ := hM
  obtain ⟨hAL, hXL⟩ := leftLinkingUnitized_preserves E hE leftU hL
  obtain ⟨hBR, hXR⟩ := rightLinkingUnitized_preserves E hE rightU hR
  rw [defectLinkingUnitary_adjoint_blocks]
  exact ⟨leftU * A * leftUᴴ, leftU * X * rightUᴴ, leftU * Y * rightUᴴ, rightU * B * rightUᴴ,
    hAL A hA, hXR _ (hXL X hX), hXR _ (hXL Y hY), hBR B hB, rfl⟩

/-- Pairs of carrier unitaries, extended by identity on the complements
of the carrier supports, act by a single adjunction on the actual link. -/
theorem stationaryLinkingUnitary_mem_iff
    (V leftU rightU : BoundaryMatrix) (hL : IsMatrixUnitary leftU) (hR : IsMatrixUnitary rightU)
    (hl : leftU - 1 ∈ leftAlgebraSpace (completeDefectBimodule (stationaryOrientedDefect V)))
    (hr : rightU - 1 ∈ rightAlgebraSpace (completeDefectBimodule (stationaryOrientedDefect V)))
    (M : DefectLinkMatrix) :
    adjointAction (defectLinkingUnitary leftU rightU) M ∈ stationaryLinkedDefects V ↔
      M ∈ stationaryLinkedDefects V := by
  let E := completeDefectBimodule (stationaryOrientedDefect V)
  let U := defectLinkingUnitary leftU rightU
  rw [stationaryLinkedDefects_eq_linking]
  constructor
  · intro hM
    have hLs : leftUᴴ - 1 ∈ leftAlgebraSpace E := by
      simpa [Matrix.conjTranspose_sub] using leftAlgebraSpace_star_closed E hl
    have hRs : rightUᴴ - 1 ∈ rightAlgebraSpace E := by
      simpa [Matrix.conjTranspose_sub] using rightAlgebraSpace_star_closed E hr
    have hm := defectLinkingUnitized_preserves E (completeDefectBimodule_closed _) hLs hRs hM
    have he : defectLinkingUnitary leftUᴴ rightUᴴ = Uᴴ := by
      simp [U, defectLinkingUnitary, Matrix.fromBlocks_conjTranspose]
    rw [he, ← show adjointAction U M = adjointAction (defectLinkingUnitary leftU rightU) M from rfl,
      adjointAction_comp, (defectLinkingUnitary_isUnitary hL hR).1] at hm
    simpa [adjointAction] using hm
  · intro hM
    exact defectLinkingUnitized_preserves E (completeDefectBimodule_closed _) hl hr hM

theorem defectLinkingUnitary_fixes_identity {leftU rightU : BoundaryMatrix}
    (hL : IsMatrixUnitary leftU) (hR : IsMatrixUnitary rightU) :
    adjointAction (defectLinkingUnitary leftU rightU) (1 : DefectLinkMatrix) = 1 := by
  simpa [adjointAction] using (defectLinkingUnitary_isUnitary hL hR).2

def halfTurnBlockPhase (g : Bool → unitary ℂ) : BoundaryMatrix :=
  Matrix.diagonal (fun a => (g (receivingSwapSide a) : ℂ))

theorem halfTurnBlockPhase_isUnitary (g : Bool → unitary ℂ) :
    IsMatrixUnitary (halfTurnBlockPhase g) := by
  constructor <;>
    simp only [halfTurnBlockPhase, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal']
  · rw [← Matrix.diagonal_one']
    exact congrArg Matrix.diagonal (funext fun a => Unitary.coe_star_mul_self _)
  · rw [← Matrix.diagonal_one']
    exact congrArg Matrix.diagonal (funext fun a => Unitary.coe_mul_star_self _)

theorem halfTurnCarrierCenter_iff (H : BoundaryMatrix) :
    (∀ B ∈ receivingSwapBlockDiagonal, Commute H B) ↔
      ∃! a : Bool → ℂ, H = Matrix.diagonal (fun i => a (receivingSwapSide i)) := by
  have hz : (rationalSwapPhase ^ (2 : ℕ)) ^ (2 : ℕ) ≠ 1 := by
    intro h
    exact rationalSwapPhase_generic (by rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, h, one_pow])
  rw [← swapPhaseSignatureCenter_iff rationalSwapPhase hz]
  constructor
  · intro h B hB
    exact h B ((swapPhaseSignatureCommutant_iff rationalSwapPhase hz B).mp hB)
  · intro h B hB
    exact h B ((swapPhaseSignatureCommutant_iff rationalSwapPhase hz B).mpr hB)

theorem halfTurnBlockPhase_commutes_with_signatures (u : Bool → unitary ℂ) :
    ∀ p (q : ℝ), Commute (halfTurnBlockPhase u)
      (hermitianSpectralProjector (stationaryFaceHermitian receivingImaginarySwapParent p) q) := by
  apply (stationaryFaceSignatures_commute_iff _ _).mpr
  intro p
  rw [imaginarySwap_faceGram_scalar]
  exact (Commute.one_right _).smul_right _

/-- The upper-right defect corner selected by a left carrier block and
the opposite right carrier block. -/
def halfTurnDefectCorner (s : Bool) : BoundaryDefect :=
  Matrix.diagonal (fun a =>
    if receivingSwapSide a.1 = s ∧ receivingSwapSide a.2 = !s then 1 else 0)

/-- The two carrier corners are orthogonal and resolve the one retained
sector obtained from the ordinary Gram signatures and defect operators. -/
theorem halfTurnDefectCorners_resolve_gramSector :
    halfTurnDefectCorner false * halfTurnDefectCorner true = 0 ∧
      halfTurnDefectCorner false + halfTurnDefectCorner true = imaginarySwapGramDefectSector := by
  constructor
  · rw [halfTurnDefectCorner, halfTurnDefectCorner, Matrix.diagonal_mul_diagonal]
    have hz : (fun a : Fin 4 × Fin 4 =>
        (if receivingSwapSide a.1 = false ∧ receivingSwapSide a.2 = !false then (1 : ℂ) else 0) *
          (if receivingSwapSide a.1 = true ∧ receivingSwapSide a.2 = !true then (1 : ℂ) else 0)) = 0 := by
      funext a
      cases receivingSwapSide a.1 <;> simp
    rw [hz]
    exact Matrix.diagonal_zero
  · rw [imaginarySwapGramDefectSector_eq, halfTurnDefectCorner, halfTurnDefectCorner]
    ext a b
    by_cases h : a = b
    · subst b
      simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
      change (if receivingSwapSide a.1 = false ∧ receivingSwapSide a.2 = !false then (1 : ℂ) else 0) +
          (if receivingSwapSide a.1 = true ∧ receivingSwapSide a.2 = !true then (1 : ℂ) else 0) =
        if receivingSwapSide a.1 ≠ receivingSwapSide a.2 then 1 else 0
      cases receivingSwapSide a.1 <;> cases receivingSwapSide a.2 <;> simp
    · simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ h, add_zero]

theorem halfTurnDefectCorner_rank (s : Bool) : (halfTurnDefectCorner s).rank = 4 := by
  classical
  rw [halfTurnDefectCorner, Matrix.rank_diagonal]
  have hc : Fintype.card {a : Fin 4 × Fin 4 //
      receivingSwapSide a.1 = s ∧ receivingSwapSide a.2 = !s} = 4 := by
    cases s <;> decide
  refine (Fintype.card_congr (Equiv.subtypeEquivRight ?_)).trans hc
  intro a
  by_cases h : receivingSwapSide a.1 = s ∧ receivingSwapSide a.2 = !s <;> simp [h]

/-- The coordinates of the two phases that act on the actual opposite
rectangles of the half-turn defect bimodule. -/
def halfTurnEffectivePhase (g h : Bool → unitary ℂ) (s : Bool) : unitary ℂ :=
  g s * (h (!s))⁻¹

theorem halfTurnDefectAction_phase
    (g h : Bool → unitary ℂ) (X : BoundaryMatrix)
    (hX : X ∈ completeDefectBimodule (stationaryOrientedDefect receivingImaginarySwapParent)) :
    halfTurnBlockPhase g * X * (halfTurnBlockPhase h)ᴴ =
      halfTurnBlockPhase (halfTurnEffectivePhase g h) * X := by
  rw [stationaryCompleteDefectBimodule_imaginarySwap] at hX
  ext a b
  simp only [halfTurnBlockPhase, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pi.star_apply]
  by_cases hs : receivingSwapSide a = receivingSwapSide b
  · rw [show X a b = 0 from hX a b hs, mul_zero, zero_mul, mul_zero]
  · have hnb : Bool.not (receivingSwapSide a) = receivingSwapSide b := by
      cases ha : receivingSwapSide a <;> cases hb : receivingSwapSide b <;> simp_all
    simp only [halfTurnEffectivePhase, hnb, Submonoid.coe_mul, ← Unitary.coe_star,
      Unitary.star_eq_inv]
    ring

private theorem halfTurn_crossMatrixUnit_mem (a b : Fin 4)
    (hab : receivingSwapSide a ≠ receivingSwapSide b) :
    E a b ∈ completeDefectBimodule (stationaryOrientedDefect receivingImaginarySwapParent) := by
  rw [stationaryCompleteDefectBimodule_imaginarySwap]
  intro i j hij
  by_cases hi : a = i
  · subst i
    have hj : b ≠ j := fun h => hab (h ▸ hij)
    simp [E, hj]
  · simp [E, hi]

/-- The two displayed phases are independently detected on the actual
upper-right defect space. -/
theorem halfTurnDefectAction_effectivePhases_iff
    (g h g' h' : Bool → unitary ℂ) :
    (∀ X ∈ completeDefectBimodule (stationaryOrientedDefect receivingImaginarySwapParent),
      halfTurnBlockPhase g * X * (halfTurnBlockPhase h)ᴴ =
        halfTurnBlockPhase g' * X * (halfTurnBlockPhase h')ᴴ) ↔
      halfTurnEffectivePhase g h = halfTurnEffectivePhase g' h' := by
  have h01 := halfTurn_crossMatrixUnit_mem 0 1 (by decide)
  have h10 := halfTurn_crossMatrixUnit_mem 1 0 (by decide)
  constructor
  · intro hh
    funext s
    cases s
    · have e := hh (E 0 1) h01
      rw [halfTurnDefectAction_phase g h _ h01, halfTurnDefectAction_phase g' h' _ h01] at e
      apply Subtype.ext
      simpa [halfTurnBlockPhase, Matrix.diagonal_mul, E, receivingSwapSide] using
        congrArg (fun A : BoundaryMatrix => A 0 1) e
    · have e := hh (E 1 0) h10
      rw [halfTurnDefectAction_phase g h _ h10, halfTurnDefectAction_phase g' h' _ h10] at e
      apply Subtype.ext
      simpa [halfTurnBlockPhase, Matrix.diagonal_mul, E, receivingSwapSide] using
        congrArg (fun A : BoundaryMatrix => A 1 0) e
  · intro he X hX
    rw [halfTurnDefectAction_phase g h X hX, halfTurnDefectAction_phase g' h' X hX, he]

theorem halfTurnEffectivePhase_surjective (u : Bool → unitary ℂ) :
    halfTurnEffectivePhase u (fun _ => 1) = u := by
  funext s
  simp [halfTurnEffectivePhase]

/-- If orientation reversal is compared within the same upper defect
space, the two effective phases must be complex conjugates. -/
theorem halfTurnEffectivePhase_preserves_adjoint_iff (u : Bool → unitary ℂ) :
    (∀ X ∈ completeDefectBimodule (stationaryOrientedDefect receivingImaginarySwapParent),
      halfTurnBlockPhase u * Xᴴ = (halfTurnBlockPhase u * X)ᴴ) ↔
      u true = (u false)⁻¹ := by
  constructor
  · intro h
    have he := congrArg (fun A : BoundaryMatrix => A 1 0)
      (h (E 0 1) (halfTurn_crossMatrixUnit_mem 0 1 (by decide)))
    apply Subtype.ext
    simpa [halfTurnBlockPhase, Matrix.diagonal_mul, Matrix.conjTranspose_apply, E,
      receivingSwapSide, ← Unitary.coe_star, Unitary.star_eq_inv] using he
  · intro h X hX
    rw [stationaryCompleteDefectBimodule_imaginarySwap] at hX
    ext a b
    simp only [halfTurnBlockPhase, Matrix.diagonal_mul, Matrix.conjTranspose_apply, star_mul]
    by_cases hab : receivingSwapSide a = receivingSwapSide b
    · rw [show X b a = 0 from hX b a hab.symm, star_zero, mul_zero, zero_mul]
    · cases ha : receivingSwapSide a <;> cases hb : receivingSwapSide b <;>
        simp_all [← Unitary.coe_star, Unitary.star_eq_inv, mul_comm]

/-- The adjoint-compatible phase pairs are precisely those induced by the
same carrier unitary on both sides. One can fix its temporal block to one. -/
theorem halfTurnEffectivePhase_from_sameWindow_iff (u : Bool → unitary ℂ) :
    (∃ g : Bool → unitary ℂ, g false = 1 ∧ halfTurnEffectivePhase g g = u) ↔
      u true = (u false)⁻¹ := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    simp [halfTurnEffectivePhase, hg]
  · intro hu
    refine ⟨fun s => if s then u true else 1, rfl, ?_⟩
    funext s
    cases s
    · simp [halfTurnEffectivePhase, hu]
    · simp [halfTurnEffectivePhase]

/-- The phase choices really preserve the stationary linking algebra and
the six fixed defect maps of this parent. -/
theorem halfTurnPhase_preserves_stationary_link
    (g h : Bool → unitary ℂ) (M : DefectLinkMatrix) :
    adjointAction (defectLinkingUnitary (halfTurnBlockPhase g) (halfTurnBlockPhase h)) M ∈
      stationaryLinkedDefects receivingImaginarySwapParent ↔
    M ∈ stationaryLinkedDefects receivingImaginarySwapParent := by
  have he (s : Bool → unitary ℂ) : halfTurnBlockPhase s - 1 ∈ receivingSwapBlockDiagonal := by
    intro a b hab
    have hne : a ≠ b := fun h => hab (congrArg receivingSwapSide h)
    simp [halfTurnBlockPhase, Matrix.diagonal_apply_ne _ hne, Matrix.one_apply_ne hne]
  obtain ⟨hL, hR⟩ := stationaryCompleteDefectBimodule_imaginarySwap_carriers
  exact stationaryLinkingUnitary_mem_iff receivingImaginarySwapParent _ _
    (halfTurnBlockPhase_isUnitary g) (halfTurnBlockPhase_isUnitary h)
    (hL.symm ▸ he g) (hR.symm ▸ he h) M

theorem halfTurnPhase_commutes_with_defect
    (g h : Bool → unitary ℂ) (p : Fin 6) (X : BoundaryMatrix) :
    act (stationaryOrientedDefect receivingImaginarySwapParent p)
        (halfTurnBlockPhase g * X * (halfTurnBlockPhase h)ᴴ) =
      halfTurnBlockPhase g * act (stationaryOrientedDefect receivingImaginarySwapParent p) X *
        (halfTurnBlockPhase h)ᴴ := by
  ext a b
  simp only [halfTurnBlockPhase, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
    Matrix.diagonal_mul, stationaryOrientedDefect_imaginarySwap_apply]
  split
  · simp_all
    ring
  · simp_all












end
end BoundaryV2
