module
public import PartIVAntiparticleBridgeV2
@[expose] public section

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
open scoped BigOperators Matrix ComplexOrder

/-!
# Part IV: the rooted rank-(3,2) bridge

The square completed defect bimodule remains adjoint-closed.  The oriented
rectangular carrier is obtained by projecting that completed bimodule between
two projectors forced by the rooted Pauli data: the three-dimensional
non-temporal projector and a two-dimensional nontrivial character projector.

The marked projectors are expressed in the Pauli frame. The example calculations
at the end concern the original one-sided family. The stationary occurrence
theorem is in PartIVStationaryImageV2.
-/

/-- The columns are the four Pauli matrices in the original matrix-unit
coordinates of the window. -/
def windowPauliColumns : BoundaryMatrix :=
  fun a μ => vec (pauli μ) (windowIndexEquiv.symm a)

theorem windowPauliColumns_eq_explicit :
    windowPauliColumns =
      !![1, 0, 0, 1;
         0, 1, -Complex.I, 0;
         0, 1, Complex.I, 0;
         1, 0, 0, -1] := by
  ext a μ
  fin_cases a <;> fin_cases μ <;>
    norm_num [windowPauliColumns, windowIndexEquiv, vec, pauli, Matrix.one_apply]

private theorem windowPauliColumns_gram :
    windowPauliColumnsᴴ * windowPauliColumns = (2 : ℂ) • (1 : BoundaryMatrix) := by
  rw [windowPauliColumns_eq_explicit]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_four, Complex.I_sq]

private theorem windowPauliColumns_gram_reverse :
    windowPauliColumns * windowPauliColumnsᴴ = (2 : ℂ) • (1 : BoundaryMatrix) := by
  rw [windowPauliColumns_eq_explicit]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.one_apply, Fin.sum_univ_four, Complex.I_sq]

def windowPauliScale : ℂ := (↑(Real.sqrt (2 : ℝ)) : ℂ)⁻¹

private theorem windowPauliScale_star_mul :
    star windowPauliScale * windowPauliScale = (2 : ℂ)⁻¹ := by
  have h : (↑(Real.sqrt (2 : ℝ)) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hstar : star (↑(Real.sqrt (2 : ℝ)) : ℂ) = ↑(Real.sqrt (2 : ℝ)) := by simp
  rw [windowPauliScale, star_inv₀, hstar, ← mul_inv_rev, ← pow_two, h]

private theorem windowPauliScale_mul_star :
    windowPauliScale * star windowPauliScale = (2 : ℂ)⁻¹ :=
  (mul_comm _ _).trans windowPauliScale_star_mul

/-- The unitary taking the ordered Pauli coordinates to the window
matrix-unit coordinates. The scale belongs to the change of basis. -/
def windowPauliFrame : BoundaryMatrix := windowPauliScale • windowPauliColumns

theorem windowPauliFrame_unitary : IsMatrixUnitary windowPauliFrame := by
  constructor
  · simp only [windowPauliFrame, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, windowPauliColumns_gram,
      ← mul_assoc, windowPauliScale_mul_star]
    norm_num
  · simp only [windowPauliFrame, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, windowPauliColumns_gram_reverse,
      ← mul_assoc, windowPauliScale_star_mul]
    norm_num

private theorem windowPauliFrame_conjugation (X : BoundaryMatrix) :
    adjointAction windowPauliFrame X =
      (2 : ℂ)⁻¹ • (windowPauliColumns * X * windowPauliColumnsᴴ) := by
  simp only [adjointAction, windowPauliFrame, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, windowPauliScale_star_mul]

/-- Express a window operator in the ordered Pauli frame. -/
def boundaryInPauliCoordinates (X : BoundaryMatrix) : BoundaryMatrix :=
  adjointAction windowPauliFrameᴴ X

theorem boundaryInPauliCoordinates_eq_half (X : BoundaryMatrix) :
    boundaryInPauliCoordinates X =
      (2 : ℂ)⁻¹ • (windowPauliColumnsᴴ * X * windowPauliColumns) := by
  simp only [boundaryInPauliCoordinates, adjointAction, Matrix.conjTranspose_conjTranspose,
    windowPauliFrame, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, star_star, windowPauliScale_mul_star]

/-- The Part I line projector in window coordinates is the conjugate of
the corresponding diagonal coordinate projector in the Pauli frame. -/
theorem windowToBoundary_pauliLine (μ : Fin 4) :
    windowToBoundary (pauliLine μ) =
      adjointAction windowPauliFrame (boundaryMatrixUnit μ μ) := by
  rw [pauliLine, map_smul, windowPauliFrame_conjugation]
  congr 1
  ext a b
  have hcol (c : Fin 4) :
      (windowPauliColumns * boundaryMatrixUnit μ μ) a c =
        if c = μ then windowPauliColumns a μ else 0 := by
    by_cases hc : c = μ
    · subst c
      simp [boundaryMatrixUnit]
    · rw [ite_eq_right hc, boundaryMatrixUnit, Matrix.mul_single_apply_of_ne _ _ _ _ _ hc]
  change
    rawOuter (pauli μ) (pauli μ) (windowIndexEquiv.symm a) (windowIndexEquiv.symm b) =
      (windowPauliColumns * boundaryMatrixUnit μ μ * windowPauliColumnsᴴ) a b
  simp [Matrix.mul_apply, hcol, rawOuter, Matrix.vecMulVec_apply, windowPauliColumns,
    Matrix.conjTranspose_apply]

theorem boundaryInPauliCoordinates_pauliLine (μ : Fin 4) :
    boundaryInPauliCoordinates (windowToBoundary (pauliLine μ)) =
      boundaryMatrixUnit μ μ := by
  rw [windowToBoundary_pauliLine, boundaryInPauliCoordinates]
  exact congrFun (adjointAction_adjoint_inverse windowPauliFrame_unitary).1 _

/-- The coordinate projector onto the temporal Pauli label. -/
def rootedTemporalProjector : BoundaryMatrix :=
  Matrix.diagonal fun a : Fin 4 => if a = 0 then 1 else 0

/-- The coordinate projector onto the three non-temporal Pauli labels. -/
def rootedSpatialProjector : BoundaryMatrix :=
  Matrix.diagonal fun a : Fin 4 => if a = 0 then 0 else 1

/-- The `+1` eigenspace projector of a Pauli-Fourier character. -/
def pauliCharacterPlusProjector (s : Fin 4) : BoundaryMatrix :=
  Matrix.diagonal fun eta : Fin 4 =>
    if pauliFourierCharacter s eta = 1 then 1 else 0

theorem boundaryInPauliCoordinates_temporal :
    boundaryInPauliCoordinates (windowToBoundary (pauliLine 0)) =
      rootedTemporalProjector := by
  rw [boundaryInPauliCoordinates_pauliLine]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [boundaryMatrixUnit, rootedTemporalProjector, Matrix.single_apply,
      Matrix.diagonal_apply]

theorem rootedTemporalProjector_add_rootedSpatialProjector :
    rootedTemporalProjector + rootedSpatialProjector = 1 := by
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases ha : a = 0 <;> simp [rootedTemporalProjector, rootedSpatialProjector, ha]
  · simp [rootedTemporalProjector, rootedSpatialProjector, hab]

theorem boundaryInPauliCoordinates_spatial :
    boundaryInPauliCoordinates (1 - windowToBoundary (pauliLine 0)) =
      rootedSpatialProjector := by
  have h_one : boundaryInPauliCoordinates 1 = 1 := by
    simp [boundaryInPauliCoordinates, adjointAction, windowPauliFrame_unitary.1]
  have h_sub (X Y : BoundaryMatrix) :
      boundaryInPauliCoordinates (X - Y) =
        boundaryInPauliCoordinates X - boundaryInPauliCoordinates Y := by
    simp only [boundaryInPauliCoordinates, adjointAction, Matrix.mul_sub, Matrix.sub_mul]
  rw [h_sub, h_one, boundaryInPauliCoordinates_temporal,
    ← rootedTemporalProjector_add_rootedSpatialProjector, add_sub_cancel_left]

theorem boundaryInPauliCoordinates_characterPlus (s : Fin 4) (hs : s ≠ 0) :
    boundaryInPauliCoordinates
      (windowToBoundary (pauliLine 0) + windowToBoundary (pauliLine s)) =
      pauliCharacterPlusProjector s := by
  have h_add (X Y : BoundaryMatrix) :
      boundaryInPauliCoordinates (X + Y) =
        boundaryInPauliCoordinates X + boundaryInPauliCoordinates Y := by
    simp only [boundaryInPauliCoordinates, adjointAction, Matrix.mul_add, Matrix.add_mul]
  rw [h_add, boundaryInPauliCoordinates_pauliLine, boundaryInPauliCoordinates_pauliLine]
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [boundaryMatrixUnit, pauliCharacterPlusProjector, pauliFourierCharacter,
        Matrix.single_apply, Matrix.diagonal_apply]

/-- Indices of the oriented rank-(3,2) matrix-unit corner. -/
abbrev RootedRank32Index (s : Fin 4) :=
  {p : Fin 4 × Fin 4 //
    p.1 ≠ 0 ∧ pauliFourierCharacter s p.2 = 1}

def rootedRank32MatrixUnit (s : Fin 4) (p : RootedRank32Index s) :
    BoundaryMatrix :=
  boundaryMatrixUnit p.val.1 p.val.2

/-- The span of the `3 * 2` matrix units selected by the rooted projectors. -/
def rootedRank32Corner (s : Fin 4) : Submodule ℂ BoundaryMatrix :=
  Submodule.span ℂ (Set.range (rootedRank32MatrixUnit s))

/-- The oriented corner map `X ↦ P_sp X P_s⁺`. -/
def rootedRank32CornerMap (s : Fin 4) :
    BoundaryMatrix →ₗ[ℂ] BoundaryMatrix where
  toFun X := rootedSpatialProjector * X * pauliCharacterPlusProjector s
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    rfl

/-- The diagonal compression in Pauli coordinates is exactly the window
compression by the physical Pauli line projectors. -/
theorem rootedRank32CornerMap_windowCompression
    (s : Fin 4) (hs : s ≠ 0) (X : BoundaryMatrix) :
    rootedRank32CornerMap s (boundaryInPauliCoordinates X) =
      boundaryInPauliCoordinates
        ((1 - windowToBoundary (pauliLine 0)) * X *
          (windowToBoundary (pauliLine 0) + windowToBoundary (pauliLine s))) := by
  have h_mul (A B : BoundaryMatrix) :
      boundaryInPauliCoordinates (A * B) =
        boundaryInPauliCoordinates A * boundaryInPauliCoordinates B :=
    adjointAction_mul_of_unitary _ A B (isMatrixUnitary_adjoint windowPauliFrame_unitary)
  rw [h_mul, h_mul, boundaryInPauliCoordinates_spatial,
    boundaryInPauliCoordinates_characterPlus s hs]
  rfl

/-- The oriented projection of the algebraically completed defect bimodule. -/
def projectedCompleteDefectCorner {κ : Type*}
    (D : κ → BoundaryDefect) (s : Fin 4) : Submodule ℂ BoundaryMatrix :=
  (completeDefectBimodule D).map (rootedRank32CornerMap s)

theorem leftAlgebraSpace_top_boundary :
    leftAlgebraSpace (⊤ : Submodule ℂ BoundaryMatrix) = ⊤ := by
  apply top_unique
  intro A _
  rw [leftAlgebraSpace]
  apply Submodule.subset_span
  exact ⟨A, Submodule.mem_top, 1, Submodule.mem_top, by simp⟩

theorem rightAlgebraSpace_top_boundary :
    rightAlgebraSpace (⊤ : Submodule ℂ BoundaryMatrix) = ⊤ := by
  apply top_unique
  intro A _
  rw [rightAlgebraSpace]
  apply Submodule.subset_span
  exact ⟨1, Submodule.mem_top, A, Submodule.mem_top, by simp⟩

theorem rootedSpatialProjector_selfadjoint :
    rootedSpatialProjectorᴴ = rootedSpatialProjector := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [rootedSpatialProjector, Matrix.conjTranspose_apply]
  · simp [rootedSpatialProjector, Matrix.conjTranspose_apply, hij, Ne.symm hij]

theorem rootedSpatialProjector_idempotent :
    rootedSpatialProjector * rootedSpatialProjector = rootedSpatialProjector := by
  rw [rootedSpatialProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  by_cases hi : i = 0 <;> simp [hi]

theorem rootedSpatialProjector_rank :
    rootedSpatialProjector.rank = 3 := by
  rw [rootedSpatialProjector, Matrix.rank_diagonal]
  simp [Fintype.card_subtype_compl]

theorem pauliCharacterPlusProjector_selfadjoint (s : Fin 4) :
    (pauliCharacterPlusProjector s)ᴴ = pauliCharacterPlusProjector s := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [pauliCharacterPlusProjector, Matrix.conjTranspose_apply]
  · simp [pauliCharacterPlusProjector, Matrix.conjTranspose_apply,
      hij, Ne.symm hij]

theorem pauliCharacterPlusProjector_idempotent (s : Fin 4) :
    pauliCharacterPlusProjector s * pauliCharacterPlusProjector s =
      pauliCharacterPlusProjector s := by
  rw [pauliCharacterPlusProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext eta
  by_cases h : pauliFourierCharacter s eta = 1 <;> simp [h]

theorem pauliCharacterPlusProjector_rank
    (s : Fin 4) (hs : s ≠ 0) :
    (pauliCharacterPlusProjector s).rank = 2 := by
  fin_cases s
  · exact (hs rfl).elim
  · rw [pauliCharacterPlusProjector, Matrix.rank_diagonal]
    norm_num [pauliFourierCharacter]
    decide
  · rw [pauliCharacterPlusProjector, Matrix.rank_diagonal]
    norm_num [pauliFourierCharacter]
    decide
  · rw [pauliCharacterPlusProjector, Matrix.rank_diagonal]
    norm_num [pauliFourierCharacter]
    decide

theorem rootedSpatial_characterPlus_joint_rank
    (s : Fin 4) (hs : s ≠ 0) :
    (rootedSpatialProjector * pauliCharacterPlusProjector s).rank = 1 := by
  fin_cases s
  · exact (hs rfl).elim
  · rw [rootedSpatialProjector, pauliCharacterPlusProjector,
      Matrix.diagonal_mul_diagonal, Matrix.rank_diagonal]
    norm_num [pauliFourierCharacter]
    decide
  · rw [rootedSpatialProjector, pauliCharacterPlusProjector,
      Matrix.diagonal_mul_diagonal, Matrix.rank_diagonal]
    norm_num [pauliFourierCharacter]
    decide
  · rw [rootedSpatialProjector, pauliCharacterPlusProjector,
      Matrix.diagonal_mul_diagonal, Matrix.rank_diagonal]
    norm_num [pauliFourierCharacter]
    decide

theorem nontrivialPauliCharacter_count :
    Fintype.card {s : Fin 4 // s ≠ 0} = 3 := by
  simp [Fintype.card_subtype_compl]

theorem pauliCharacterPlusSupport_card
    (s : Fin 4) (hs : s ≠ 0) :
    Fintype.card {eta : Fin 4 // pauliFourierCharacter s eta = 1} = 2 := by
  have hrank := pauliCharacterPlusProjector_rank s hs
  rw [pauliCharacterPlusProjector, Matrix.rank_diagonal] at hrank
  simpa using hrank

theorem rootedRank32Index_card (s : Fin 4) (hs : s ≠ 0) :
    Fintype.card (RootedRank32Index s) = 6 := by
  let e : RootedRank32Index s ≃
      {i : Fin 4 // i ≠ 0} ×
        {j : Fin 4 // pauliFourierCharacter s j = 1} :=
    Equiv.subtypeProdEquivProd
      (p := fun i : Fin 4 => i ≠ 0)
      (q := fun j : Fin 4 => pauliFourierCharacter s j = 1)
  rw [Fintype.card_congr e, Fintype.card_prod,
    pauliCharacterPlusSupport_card s hs]
  norm_num [Fintype.card_subtype_compl]

theorem rootedRank32MatrixUnit_linearIndependent (s : Fin 4) :
    LinearIndependent ℂ (rootedRank32MatrixUnit s) := by
  have heq : rootedRank32MatrixUnit s =
      fun p : RootedRank32Index s =>
        (Matrix.stdBasis ℂ (Fin 4) (Fin 4)) p.val := by
    funext p
    rw [Matrix.stdBasis_eq_single]
    rfl
  rw [heq]
  exact (Matrix.stdBasis ℂ (Fin 4) (Fin 4)).linearIndependent.comp
    (fun p : RootedRank32Index s => p.val) Subtype.val_injective

theorem rootedRank32Corner_finrank (s : Fin 4) (hs : s ≠ 0) :
    Module.finrank ℂ (rootedRank32Corner s) = 6 := by
  rw [rootedRank32Corner]
  rw [finrank_span_eq_card (rootedRank32MatrixUnit_linearIndependent s)]
  exact rootedRank32Index_card s hs

theorem rootedRank32CornerMap_matrixUnit
    (s i j : Fin 4) :
    rootedRank32CornerMap s (boundaryMatrixUnit i j) =
      if i ≠ 0 ∧ pauliFourierCharacter s j = 1
      then boundaryMatrixUnit i j else 0 := by
  ext a b
  simp only [rootedRank32CornerMap, LinearMap.coe_mk, AddHom.coe_mk,
    rootedSpatialProjector, pauliCharacterPlusProjector,
    Matrix.diagonal_mul, Matrix.mul_diagonal, boundaryMatrixUnit,
    Matrix.single_apply]
  by_cases hai : a = i
  · subst a
    by_cases hbj : b = j
    · subst b
      by_cases hi : i = 0 <;>
        by_cases hj : pauliFourierCharacter s j = 1 <;>
          simp [hi, hj]
    · split_ifs <;> aesop
  · split_ifs <;> aesop

theorem rootedRank32CornerMap_range (s : Fin 4) :
    LinearMap.range (rootedRank32CornerMap s) = rootedRank32Corner s := by
  apply le_antisymm
  · rintro Y ⟨X, rfl⟩
    rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro j _
    rw [show Matrix.single i j (X i j) =
        (X i j) • boundaryMatrixUnit i j by
          ext a b
          simp [boundaryMatrixUnit, Matrix.single_apply]]
    rw [map_smul, rootedRank32CornerMap_matrixUnit]
    by_cases h : i ≠ 0 ∧ pauliFourierCharacter s j = 1
    · have heq :
          (if i ≠ 0 ∧ pauliFourierCharacter s j = 1
            then boundaryMatrixUnit i j else 0) =
          boundaryMatrixUnit i j := by simp [h]
      rw [heq]
      apply (rootedRank32Corner s).smul_mem
      apply Submodule.subset_span
      exact ⟨⟨(i, j), h⟩, rfl⟩
    · have heq :
          (if i ≠ 0 ∧ pauliFourierCharacter s j = 1
            then boundaryMatrixUnit i j else 0) = 0 := by simp [h]
      rw [heq, smul_zero]
      exact (rootedRank32Corner s).zero_mem
  · rw [rootedRank32Corner, Submodule.span_le]
    rintro Y ⟨p, rfl⟩
    refine ⟨boundaryMatrixUnit p.val.1 p.val.2, ?_⟩
    simp [rootedRank32CornerMap_matrixUnit, p.property,
      rootedRank32MatrixUnit]

theorem phaseParentI_projectedCompleteDefectCorner
    (s : Fin 4) :
    projectedCompleteDefectCorner (parentBoundaryDefect phaseParentI) s =
      rootedRank32Corner s := by
  rw [projectedCompleteDefectCorner,
    phaseParentI_completeDefectBimodule_eq_top,
    Submodule.map_top,
    rootedRank32CornerMap_range]

theorem phaseParentI_rootedProjectors_mem_defectAlgebras
    (s : Fin 4) :
    rootedSpatialProjector ∈
        leftAlgebraSpace
          (completeDefectBimodule (parentBoundaryDefect phaseParentI)) ∧
    pauliCharacterPlusProjector s ∈
        rightAlgebraSpace
          (completeDefectBimodule (parentBoundaryDefect phaseParentI)) := by
  rw [phaseParentI_completeDefectBimodule_eq_top,
    leftAlgebraSpace_top_boundary, rightAlgebraSpace_top_boundary]
  exact ⟨Submodule.mem_top, Submodule.mem_top⟩

theorem identityParent_projectedCompleteDefectCorner
    (s : Fin 4) :
    projectedCompleteDefectCorner
        (parentBoundaryDefect (unitPhaseParent 1)) s = ⊥ := by
  rw [projectedCompleteDefectCorner,
    identityParent_completeDefectBimodule_eq_bot,
    Submodule.map_bot]

/-- At every grade the all-identity Pauli word is a leaf, every transition in
the identity parent family is the identity parent, and its projected completed
defect corner is zero. -/
theorem identity_leaf_persists_with_zero_corner
    (k : ℕ) (s : Fin 4) :
    Q k (identityWord k) = 1 ∧
      (∀ (ell : ℕ) (w : Word ell),
        identityWindowUnitaryFamily.value ell w = (1 : WindowOperator)) ∧
      unitPhaseParent 1 = (1 : BoundaryMatrix) ∧
      projectedCompleteDefectCorner
        (parentBoundaryDefect (unitPhaseParent 1)) s = ⊥ := by
  refine ⟨Q_identityWord k, ?_, unitPhaseParent_one_eq_one,
    identityParent_projectedCompleteDefectCorner s⟩
  intro ell w
  exact identityWindowUnitaryFamily_value ell w

/-- A unitary parent in the full `U(4)` ensemble realizes the rank-(3,2)
oriented corner for every nontrivial Pauli character. -/
theorem rank32_corner_occurs_in_parent_ensemble
    (s : Fin 4) (hs : s ≠ 0) :
    ∃ U : BoundaryMatrix,
      IsMatrixUnitary U ∧
      projectedCompleteDefectCorner (parentBoundaryDefect U) s =
        rootedRank32Corner s ∧
      Module.finrank ℂ (rootedRank32Corner s) = 6 := by
  exact ⟨phaseParentI, phaseParentI_unitary,
    phaseParentI_projectedCompleteDefectCorner s,
    rootedRank32Corner_finrank s hs⟩

/-- The rank-(3,2) corner is an ensemble-image occurrence theorem, not a
universal statement about every unitary parent. -/
theorem rank32_corner_not_universal
    (s : Fin 4) :
    ∃ U : BoundaryMatrix,
      IsMatrixUnitary U ∧
      projectedCompleteDefectCorner (parentBoundaryDefect U) s = ⊥ := by
  refine ⟨unitPhaseParent 1, unitPhaseParent_unitary 1 (by norm_num), ?_⟩
  exact identityParent_projectedCompleteDefectCorner s











end
end BoundaryV2
