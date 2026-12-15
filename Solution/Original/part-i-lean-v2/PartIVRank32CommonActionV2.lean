module
public import PartIVLinkedNeutralChargeV2
public import PartIVRectangularChargeCenterV2
public import PartIVStationaryImageV2
@[expose] public section

/-! The relative phase of a complete rectangle and the common action of
IV.4(i). The window algebra and the generated linking algebra have
different identities, which give different restrictions on the phase. -/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix ComplexOrder

section WindowTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A multiplicative action onto the same matrix algebra fixes its unit.
Surjectivity here follows from unitarity on the operator space. -/
theorem windowUnitary_fixes_identity_of_multiplicative
    (T : Superoperator ι) (hT : IsMatrixUnitary T)
    (hmul : ∀ X Y, act T (X * Y) = act T X * act T Y) :
    act T (1 : Operator ι) = 1 := by
  let X := act Tᴴ (1 : Operator ι)
  have hX : act T X = 1 := by
    ext a b
    change (T *ᵥ vec (act Tᴴ (1 : Operator ι))) (a, b) = (1 : Operator ι) a b
    rw [vec_act, Matrix.mulVec_mulVec, hT.2, Matrix.one_mulVec]
    rfl
  calc
    act T 1 = act T 1 * act T X := by rw [hX, mul_one]
    _ = act T (1 * X) := (hmul 1 X).symm
    _ = 1 := by rw [one_mul, hX]

/-- Even a unitary superoperator on the ordinary window preserves the
window trace when it fixes the window identity. -/
theorem windowUnitary_trace_of_fixes_identity
    (T : Superoperator ι) (hT : IsMatrixUnitary T)
    (hI : act T (1 : Operator ι) = 1) (X : Operator ι) :
    (act T X).trace = X.trace := by
  have trace_dot (Y : Operator ι) : star (vec (1 : Operator ι)) ⬝ᵥ vec Y = Y.trace := by
    change star (Matrix.vec ((1 : Operator ι)ᵀ)) ⬝ᵥ Matrix.vec Yᵀ = _
    rw [Matrix.star_vec_dotProduct_vec, Matrix.transpose_one, Matrix.conjTranspose_one,
      one_mul, Matrix.trace_transpose]
  calc
    (act T X).trace = star (vec (act T (1 : Operator ι))) ⬝ᵥ vec (act T X) := by
      rw [hI, trace_dot]
    _ = star (vec (1 : Operator ι)) ⬝ᵥ vec X := by
      rw [vec_act, vec_act, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, hT.1, Matrix.vecMul_one]
    _ = X.trace := trace_dot X

omit [DecidableEq ι] in
/-- The identity has a nonzero projection onto a complete rectangle
precisely when its left and right supports overlap. -/
theorem rectangle_trace_product_eq_zero_iff
    (L R : Operator ι) (hLs : Lᴴ = L) (hRs : Rᴴ = R)
    (hL : L * L = L) (hR : R * R = R) :
    (L * R).trace = 0 ↔ L * R = 0 := by
  have htrace : ((L * R)ᴴ * (L * R)).trace = (L * R).trace := by
    rw [Matrix.conjTranspose_mul, hLs, hRs, mul_assoc, ← mul_assoc L L R, hL,
      Matrix.trace_mul_comm R (L * R), mul_assoc, hR]
  rw [← htrace, Matrix.trace_conjTranspose_mul_self_eq_zero_iff]

/-- A nontrivial scalar action on the complete rectangle in the same
matrix algebra forces the carrier supports to be orthogonal. -/
theorem windowPhase_eq_one_of_rank_sum
    (L R : Operator ι) (hLs : Lᴴ = L) (hRs : Rᴴ = R)
    (hL : L * L = L) (hR : R * R = R) (hrank : Fintype.card ι < L.rank + R.rank)
    (T : Superoperator ι) (hT : IsMatrixUnitary T) (hI : act T (1 : Operator ι) = 1)
    (z : ℂ) (hphase : ∀ X, act T (L * X * R) = z • (L * X * R)) : z = 1 := by
  have hproduct : L * R ≠ 0 := by
    intro hz
    have hdim := Matrix.rank_mul_ge L R
    rw [hz, Matrix.rank_zero, zero_add] at hdim
    exact (not_le_of_gt hrank) hdim
  have htr : (L * R).trace ≠ 0 := fun hz =>
    hproduct ((rectangle_trace_product_eq_zero_iff L R hLs hRs hL hR).mp hz)
  have h := congrArg Matrix.trace (hphase (1 : Operator ι))
  rw [mul_one, windowUnitary_trace_of_fixes_identity T hT hI, Matrix.trace_smul,
    smul_eq_mul] at h
  exact mul_right_cancel₀ htr (h.symm.trans (one_mul _).symm)

end WindowTrace

/-- The relative phase of the complete rank-(3,2) rectangle extends to
a unitary fixing the identity of the same ordinary window exactly at
the identity phase. The supports may be any projectors of these ranks. -/
theorem rank32_phase_from_common_window_iff
    (L R : BoundaryMatrix) (hLs : Lᴴ = L) (hRs : Rᴴ = R)
    (hL : L * L = L) (hR : R * R = R) (h3 : L.rank = 3) (h2 : R.rank = 2)
    (u : unitary ℂ) :
    (∃ T : BoundaryDefect, IsMatrixUnitary T ∧ act T (1 : BoundaryMatrix) = 1 ∧
      ∀ X, act T (L * X * R) = (u : ℂ) • (L * X * R)) ↔ u = 1 := by
  constructor
  · rintro ⟨T, hT, hI, hphase⟩
    apply Subtype.ext
    apply windowPhase_eq_one_of_rank_sum L R hLs hRs hL hR _ T hT hI _ hphase
    rw [h3, h2, Fintype.card_fin]
    decide
  · rintro rfl
    refine ⟨barredUnitary (1 : BoundaryMatrix), barredUnitary_unitary isMatrixUnitary_one,
      ?_, ?_⟩
    · simp [barredUnitary_apply, adjointAction]
    · intro X
      simp [barredUnitary_apply, adjointAction]

/-- The algebra-preserving common action required in IV.4(i) has exactly
the trivial relative phase on a complete `(3,2)` rectangle in `M₄`. -/
theorem rank32_phase_from_multiplicative_window_iff
    (L R : BoundaryMatrix) (hLs : Lᴴ = L) (hRs : Rᴴ = R)
    (hL : L * L = L) (hR : R * R = R) (h3 : L.rank = 3) (h2 : R.rank = 2)
    (u : unitary ℂ) :
    (∃ T : BoundaryDefect, IsMatrixUnitary T ∧
      (∀ X Y, act T (X * Y) = act T X * act T Y) ∧
      ∀ X, act T (L * X * R) = (u : ℂ) • (L * X * R)) ↔ u = 1 := by
  constructor
  · rintro ⟨T, hT, hmul, hphase⟩
    exact (rank32_phase_from_common_window_iff L R hLs hRs hL hR h3 h2 u).mp
      ⟨T, hT, windowUnitary_fixes_identity_of_multiplicative T hT hmul, hphase⟩
  · rintro rfl
    refine ⟨barredUnitary (1 : BoundaryMatrix), barredUnitary_unitary isMatrixUnitary_one,
      ?_, ?_⟩
    · intro X Y
      simp [barredUnitary_apply, adjointAction]
    · intro X
      simp [barredUnitary_apply, adjointAction]

/-- The corresponding rank-(3,2) phase in the actual four-block algebra
acts on its two carrier copies rather than on the identity of `M₄`. -/
def stationaryLinkRelativePhase : unitary ℂ →* Matrix.unitaryGroup (Fin 4 ⊕ Fin 4) ℂ where
  toFun u := ⟨defectLinkingUnitary (scalarUnitaryMatrix (Fin 4) u) 1,
    defectLinkingUnitary_isUnitary (scalarUnitaryMatrix (Fin 4) u).prop isMatrixUnitary_one⟩
  map_one' := by
    apply Subtype.ext
    change defectLinkingUnitary (scalarUnitaryMatrix (Fin 4) 1) 1 = 1
    rw [map_one]
    simp [defectLinkingUnitary, Matrix.fromBlocks_one]
  map_mul' u v := by
    apply Subtype.ext
    change defectLinkingUnitary (scalarUnitaryMatrix (Fin 4) (u * v)) 1 =
      defectLinkingUnitary (scalarUnitaryMatrix (Fin 4) u) 1 *
        defectLinkingUnitary (scalarUnitaryMatrix (Fin 4) v) 1
    rw [map_mul]
    simp [defectLinkingUnitary, Matrix.fromBlocks_multiply]

theorem stationaryLinkRelativePhase_fixes_identity (u : unitary ℂ) :
    adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix) 1 = 1 := by
  simpa [adjointAction] using
    (show IsMatrixUnitary (stationaryLinkRelativePhase u : DefectLinkMatrix) from
      (stationaryLinkRelativePhase u).prop).2

theorem stationaryLinkRelativePhase_action
    (u : unitary ℂ) (A X Y B : BoundaryMatrix) :
    adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix)
      (Matrix.fromBlocks A X Yᴴ B) =
      Matrix.fromBlocks A ((u : ℂ) • X) (((u : ℂ) • Y)ᴴ) B := by
  change adjointAction (defectLinkingUnitary ((u : ℂ) • 1) 1)
      (Matrix.fromBlocks A X Yᴴ B) = _
  rw [defectLinkingUnitary_adjoint_blocks]
  simp [Matrix.conjTranspose_smul, smul_smul]
  change (star (u : ℂ) * (u : ℂ)) • A = A
  rw [Unitary.coe_star_mul_self, one_smul]

private theorem stationaryLinkRelativePhase_mem
    (V : BoundaryMatrix) (u : unitary ℂ) {M : DefectLinkMatrix}
    (hM : M ∈ stationaryLinkedDefects V) :
    adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix) M ∈ stationaryLinkedDefects V := by
  rw [stationaryLinkedDefects_eq_linking] at hM ⊢
  obtain ⟨A, X, Y, B, hA, hX, hY, hB, rfl⟩ := hM
  rw [stationaryLinkRelativePhase_action]
  exact ⟨A, (u : ℂ) • X, (u : ℂ) • Y, B, hA, Submodule.smul_mem _ _ hX,
    Submodule.smul_mem _ _ hY, hB, rfl⟩

/-- The same phase preserves the generated algebra at every stationary
parent, including when its defect space vanishes. -/
theorem stationaryLinkRelativePhase_mem_iff
    (V : BoundaryMatrix) (u : unitary ℂ) (M : DefectLinkMatrix) :
    adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix) M ∈ stationaryLinkedDefects V ↔
      M ∈ stationaryLinkedDefects V := by
  constructor
  · intro hm
    have h := stationaryLinkRelativePhase_mem V u⁻¹ hm
    rw [adjointAction_comp, ← show (stationaryLinkRelativePhase (u⁻¹ * u) : DefectLinkMatrix) =
      (stationaryLinkRelativePhase u⁻¹ : DefectLinkMatrix) *
        (stationaryLinkRelativePhase u : DefectLinkMatrix) from congrArg Subtype.val (map_mul _ _ _),
      inv_mul_cancel, map_one] at h
    simpa [adjointAction] using h
  · exact stationaryLinkRelativePhase_mem V u

/-- This phase is central among block-preserving transports. In
particular it commutes with the same stationary transport on both copies. -/
theorem stationaryLinkRelativePhase_commutes_transport
    (u : unitary ℂ) (leftU rightU : BoundaryMatrix) :
    adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix) ∘
        adjointAction (defectLinkingUnitary leftU rightU) =
      adjointAction (defectLinkingUnitary leftU rightU) ∘
        adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix) := by
  funext M
  simp only [Function.comp_apply, adjointAction_comp]
  have h : (stationaryLinkRelativePhase u : DefectLinkMatrix) * defectLinkingUnitary leftU rightU =
      defectLinkingUnitary leftU rightU * (stationaryLinkRelativePhase u : DefectLinkMatrix) := by
    change defectLinkingUnitary ((u : ℂ) • 1) 1 * defectLinkingUnitary leftU rightU =
      defectLinkingUnitary leftU rightU * defectLinkingUnitary ((u : ℂ) • 1) 1
    simp [defectLinkingUnitary, Matrix.fromBlocks_multiply]
  rw [h]

/-- The phase intertwines the two-copy transport of the same child window
recovered by the stationary recursion, for every actual branch. -/
theorem stationaryLinkRelativePhase_actual_child_transport
    (F : WindowUnitaryFamily) (k : ℕ) (j : Word k) (μ : Fin 4) (u : unitary ℂ) :
    let U := windowToBoundary (frameWindowAlignment (stationaryRefinementFrames F) (k + 1) (j, μ))
    let W := defectLinkingUnitary U U
    IsMatrixUnitary W ∧
      adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix) ∘ adjointAction W =
        adjointAction W ∘ adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix) := by
  dsimp only
  rw [stationaryRefinement_windowAlignment_succ]
  let U := windowToBoundary (derivedChildWindow F k j μ)
  have hU : IsMatrixUnitary U := by
    constructor
    · simpa [U, windowToBoundary, Matrix.conjTranspose_reindex] using
        congrArg windowToBoundary (derivedChildWindow_unitary F k j μ).1
    · simpa [U, windowToBoundary, Matrix.conjTranspose_reindex] using
        congrArg windowToBoundary (derivedChildWindow_unitary F k j μ).2
  exact ⟨defectLinkingUnitary_isUnitary hU hU, stationaryLinkRelativePhase_commutes_transport u U U⟩

theorem stationaryLinkRelativePhase_commutes_corner_maps
    (u : unitary ℂ) (D : BoundaryDefect) (X : BoundaryMatrix) :
    act D ((u : ℂ) • X) = (u : ℂ) • act D X := by
  have hv : vec ((u : ℂ) • X) = (u : ℂ) • vec X := rfl
  ext a b
  change (D *ᵥ vec ((u : ℂ) • X)) (a,b) = _
  rw [hv, Matrix.mulVec_smul]
  rfl

/-- The oriented plaquettes generate the same defect subspace as both
orders. The reverse image is a negative forward image on the argument
transported by the reverse plaquette. -/
theorem stationaryDefectSeed_oriented_eq (V : BoundaryMatrix) (hV : IsMatrixUnitary V) :
    defectSeed (stationaryOrientedDefect V) = defectSeed (stationaryPauliDefect V) := by
  have hunit (a : Fin 4) : IsMatrixUnitary (stationaryPauliFourWindow V a) := by
    simp only [stationaryPauliFourWindow, simultaneousFrameGauge, adjointAction,
      Matrix.conjTranspose_conjTranspose]
    exact isMatrixUnitary_mul
      (isMatrixUnitary_mul (isMatrixUnitary_adjoint windowPauliFrame_unitary)
        (stationaryBoundaryFourWindow_unitary V hV a)) windowPauliFrame_unitary
  have forward (a b : Fin 4) (hab : a < b) (X : BoundaryMatrix) :
      act (stationaryPauliDefect V (a, b)) X ∈ defectSeed (stationaryOrientedDefect V) := by
    let p := orientedPlaquetteEquiv.symm ⟨(a, b), hab⟩
    have hp : (orientedPlaquetteEquiv p).1 = (a, b) :=
      congrArg Subtype.val (orientedPlaquetteEquiv.apply_symm_apply ⟨(a, b), hab⟩)
    rw [← hp, ← stationaryOrientedDefect_eq]
    exact Submodule.subset_span ⟨p, X, rfl⟩
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, X, rfl⟩
    rw [stationaryOrientedDefect_eq]
    exact Submodule.subset_span ⟨(orientedPlaquetteEquiv p).1, X, rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨a, b⟩, X, rfl⟩
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact forward a b hab X
    · have hW := (hunit a).2
      rw [stationaryPauliDefect, oneWindowDefect, actionNonclosure_apply, windowNonclosure,
        windowPlaquette, matrixPlaquette]
      have hprod : stationaryPauliFourWindow V a * stationaryPauliFourWindow V a *
          (stationaryPauliFourWindow V a)ᴴ * (stationaryPauliFourWindow V a)ᴴ = 1 := by
        rw [mul_assoc _ (stationaryPauliFourWindow V a) (stationaryPauliFourWindow V a)ᴴ,
          hW, mul_one, hW]
      rw [hprod]
      simp [adjointAction]
    · let U := stationaryPauliFourWindow V b
      let W := stationaryPauliFourWindow V a
      let P := windowPlaquette U W
      have hp : IsMatrixUnitary P := windowPlaquette_unitary (hunit b) (hunit a)
      have he : windowNonclosure W U X =
          -windowNonclosure U W (adjointAction Pᴴ X) := by
        rw [windowNonclosure, windowNonclosure, ← windowPlaquette_reverse U W]
        change adjointAction Pᴴ X - X = -(adjointAction P (adjointAction Pᴴ X) - adjointAction Pᴴ X)
        rw [adjointAction_comp, hp.2]
        simp [adjointAction]
      have hm := forward b a hba (adjointAction Pᴴ X)
      rw [stationaryPauliDefect, oneWindowDefect, actionNonclosure_apply] at hm
      change windowNonclosure U W (adjointAction Pᴴ X) ∈ defectSeed (stationaryOrientedDefect V) at hm
      change act (stationaryPauliDefect V (a, b)) X ∈ defectSeed (stationaryOrientedDefect V)
      rw [stationaryPauliDefect, oneWindowDefect, actionNonclosure_apply]
      change windowNonclosure W U X ∈ defectSeed (stationaryOrientedDefect V)
      rw [he]
      exact (defectSeed (stationaryOrientedDefect V)).neg_mem hm

theorem stationaryCompleteDefect_oriented_eq (V : BoundaryMatrix) (hV : IsMatrixUnitary V) :
    completeDefectBimodule (stationaryOrientedDefect V) =
      completeDefectBimodule (stationaryPauliDefect V) :=
  congrArg ternaryHull (stationaryDefectSeed_oriented_eq V hV)

/-- The complete marked rectangle at the realized full parent occurs in
the very algebra generated by the six oriented defects. Its linked phase
acts on both orientations of that rectangle by conjugate scalars. -/
theorem stationaryFullParent_rank32LinkedPhase
    (s : Fin 4) (hs : s ≠ 0) (u : unitary ℂ) :
    projectedCompleteDefectCorner (stationaryOrientedDefect stationaryFullParent) s =
      rootedRank32Corner s ∧ Module.finrank ℂ (rootedRank32Corner s) = 6 ∧
      ∀ X ∈ rootedRank32Corner s,
        Matrix.fromBlocks 0 X 0 0 ∈ stationaryLinkedDefects stationaryFullParent ∧
        adjointAction (stationaryLinkRelativePhase u : DefectLinkMatrix)
          (Matrix.fromBlocks 0 X Xᴴ 0) =
            Matrix.fromBlocks 0 ((u : ℂ) • X) (star (u : ℂ) • Xᴴ) 0 := by
  have hE := stationaryCompleteDefect_oriented_eq stationaryFullParent stationaryFullParent_unitary
  refine ⟨?_, rootedRank32Corner_finrank s hs, ?_⟩
  · unfold projectedCompleteDefectCorner
    rw [hE]
    exact stationaryFullParent_projectedCompleteDefectCorner s
  · intro X _
    constructor
    · rw [stationaryLinkedDefects_eq_linking]
      have hx : X ∈ completeDefectBimodule (stationaryOrientedDefect stationaryFullParent) := by
        rw [hE, stationaryPauliDefect_complete_eq_top _ stationaryFullParent_completeDefectBimodule_eq_top]
        exact Submodule.mem_top
      exact ⟨0, X, 0, 0, zero_mem _, hx, zero_mem _, zero_mem _, by simp⟩
    · rw [stationaryLinkRelativePhase_action, Matrix.conjTranspose_smul]












end
end BoundaryV2
