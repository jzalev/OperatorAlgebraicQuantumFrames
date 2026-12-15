module
public import PartIVOrderedComparisonV2
public import PartIVRank32Z6V2
@[expose] public section

/-! The neutral record algebra at the branch reached by the Bures hop. -/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix

theorem pauliBures_finalPauliLine (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0) :
    pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ = pauliLine μ := by
  rw [pauliBuresPolar_finalSupport W μ hW hμ, operatorLineSupport,
    stationaryPauliComponent_self_pairing, stationaryPauliComponent_eq, pauliLine]
  let c := stationaryPauliCoefficient W μ
  have hc : c ≠ 0 := stationaryPauliCoefficient_ne_zero_of_component_ne_zero W μ hμ
  have hc' : star c ≠ 0 := star_ne_zero.mpr hc
  have hfactor : ((2 : ℂ) * (star c * c))⁻¹ * (star c * c) = 2⁻¹ := by
    field_simp
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, rawOuter, Matrix.vecMulVec_apply,
    vec, Pi.star_apply, star_mul']
  rw [← hfactor]
  ring

theorem pauliBures_finalBoundaryProjector (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0) :
    boundaryInPauliCoordinates
      (windowToBoundary (pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ)) = E μ μ := by
  rw [pauliBures_finalPauliLine W μ hW hμ, boundaryInPauliCoordinates_pauliLine]
  rfl

theorem pauliBures_remainingLines (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0) :
    (∑ ν ∈ Finset.univ.erase μ, pauliLine ν) =
      1 - pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ := by
  rw [pauliBures_finalPauliLine W μ hW hμ, eq_sub_iff_add_eq]
  rw [Finset.sum_erase_add _ _ (Finset.mem_univ μ), pauliLine_sum]

theorem pauliCoordinates_action (W X : BoundaryMatrix) :
    boundaryInPauliCoordinates (adjointAction W X) =
      adjointAction (boundaryInPauliCoordinates W) (boundaryInPauliCoordinates X) := by
  unfold boundaryInPauliCoordinates
  rw [adjointAction_comp, adjointAction_comp]
  have h : adjointAction windowPauliFrameᴴ W * windowPauliFrameᴴ =
      windowPauliFrameᴴ * W := by
    unfold adjointAction
    rw [Matrix.conjTranspose_conjTranspose, mul_assoc (windowPauliFrameᴴ * W),
      windowPauliFrame_unitary.2, mul_one]
  rw [h]

theorem pauliCoordinates_adjoint (W : BoundaryMatrix) :
    boundaryInPauliCoordinates Wᴴ = (boundaryInPauliCoordinates W)ᴴ := by
  simp only [boundaryInPauliCoordinates, adjointAction, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_assoc]

theorem pauliCoordinateBranch_unitary (μ : Fin 4) :
    IsMatrixUnitary (boundaryInPauliCoordinates (boundaryWindowBranch μ)) := by
  dsimp only [boundaryInPauliCoordinates, adjointAction]
  rw [Matrix.conjTranspose_conjTranspose]
  exact isMatrixUnitary_mul (isMatrixUnitary_mul
    (isMatrixUnitary_adjoint windowPauliFrame_unitary) (boundaryWindowBranch_unitary μ))
    windowPauliFrame_unitary

private theorem action_branchProjector_entry (W : BoundaryMatrix) (s i j : Fin 4) :
    adjointAction W (E s s) i j = W i s * star (W j s) := by
  rw [adjointAction, E, Matrix.mul_apply, Finset.sum_eq_single s]
  · simp
  · intro a _ h
    rw [Matrix.mul_single_apply_of_ne 1 s s i a h W, zero_mul]
  · simp

set_option maxHeartbeats 3400000 in
theorem pauliBranch_moves_matrixUnit (b s : Fin 4) :
    adjointAction (boundaryInPauliCoordinates (boundaryWindowBranch b)) (E s s) =
      E (pauliProductLabel b s) (pauliProductLabel b s) := by
  rw [boundaryWindowBranch_inPauliBasis]
  ext i j
  rw [action_branchProjector_entry]
  fin_cases b <;> fin_cases s <;> fin_cases i <;> fin_cases j <;>
    norm_num [leftPauliInPauliBasis, pauliProductLabel, E, Matrix.single_apply,
      Matrix.one_apply, Complex.I_mul_I]

theorem pauliBures_recenteredTemporalProjector (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0) :
    adjointAction (boundaryInPauliCoordinates (boundaryWindowBranch μ))
      (boundaryInPauliCoordinates
        (windowToBoundary (pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ))) =
          rootedTemporalProjector := by
  have hroot : ∀ b : Fin 4, pauliProductLabel b b = 0 := by decide
  have htemporal : E (0 : Fin 4) 0 = rootedTemporalProjector :=
    (boundaryInPauliCoordinates_pauliLine 0).symm.trans boundaryInPauliCoordinates_temporal
  rw [pauliBures_finalBoundaryProjector W μ hW hμ, pauliBranch_moves_matrixUnit,
    hroot, htemporal]

theorem stationaryPauliChild_recenter (V : BoundaryMatrix) (μ ν : Fin 4) :
    adjointAction (boundaryInPauliCoordinates (boundaryWindowBranch μ))
      (stationaryPauliFourWindow V ν) = stationaryPauliFourWindow V (pauliProductLabel μ ν) := by
  change adjointAction (boundaryInPauliCoordinates (boundaryWindowBranch μ))
      (boundaryInPauliCoordinates (stationaryBoundaryFourWindow V ν)) =
    boundaryInPauliCoordinates (stationaryBoundaryFourWindow V (pauliProductLabel μ ν))
  rw [← pauliCoordinates_action, stationaryBoundaryFourWindow_pauliConjugation]

/-- Recenter the action of each actual ordered plaquette in the same
coordinates as the selected outcome. -/
theorem stationaryPauliPlaquette_recenter (V : BoundaryMatrix) (μ ν ξ : Fin 4) :
    let K := boundaryInPauliCoordinates (boundaryWindowBranch μ)
    let W := boundaryInPauliCoordinates (stationaryPlaquetteMatrix V (ν, ξ))
    let W' := boundaryInPauliCoordinates
      (stationaryPlaquetteMatrix V (pauliProductLabel μ ν, pauliProductLabel μ ξ))
    adjointAction K ∘ adjointAction W = adjointAction W' ∘ adjointAction K := by
  intro K W W'
  have hK : IsMatrixUnitary K := pauliCoordinateBranch_unitary μ
  have h := congrArg boundaryInPauliCoordinates (stationaryPlaquetteMatrix_pauliConjugation V μ ν ξ)
  rw [pauliCoordinates_action] at h
  change adjointAction K W = W' at h
  have hmul : adjointAction K W * K = K * W := by
    rw [adjointAction, mul_assoc (K * W) Kᴴ K, hK.1, mul_one]
  rw [adjointAction_comp_function, adjointAction_comp_function, ← h, hmul]

/-- The Pauli record product in coordinates whose identity label is the
branch reached by the Bures hop. -/
def branchPauliProduct (μ a b : Fin 4) : Fin 4 :=
  pauliProductLabel μ (pauliProductLabel a b)

private theorem branchPauliProduct_cases :
    (∀ μ a, branchPauliProduct μ μ a = a ∧ branchPauliProduct μ a μ = a ∧
      branchPauliProduct μ a a = μ) ∧
    (∀ μ a b, a ≠ μ → b ≠ μ → a ≠ b →
      branchPauliProduct μ a b ≠ μ ∧ branchPauliProduct μ a b ≠ a ∧
        branchPauliProduct μ a b ≠ b) := by decide

private theorem eq_of_remaining_branch :
    ∀ μ a b c d : Fin 4, a ≠ μ → b ≠ μ → a ≠ b →
      c ≠ μ → c ≠ a → c ≠ b → d ≠ μ → d ≠ a → d ≠ b → c = d := by decide

/-- The permutations fixing the Bures-selected label are exactly the
automorphisms of the relative Pauli record product. -/
theorem branchPauliProduct_automorphism_iff (μ : Fin 4) (π : Equiv.Perm (Fin 4)) :
    (∀ a b, π (branchPauliProduct μ a b) = branchPauliProduct μ (π a) (π b)) ↔ π μ = μ := by
  obtain ⟨hc, hr⟩ := branchPauliProduct_cases
  constructor
  · intro h
    simpa only [(hc μ μ).2.2, (hc μ (π μ)).2.2] using h μ μ
  · intro h a b
    by_cases ha : a = μ
    · subst a
      rw [h, (hc μ b).1, (hc μ (π b)).1]
    by_cases hb : b = μ
    · subst b
      rw [h, (hc μ a).2.1, (hc μ (π a)).2.1]
    by_cases hab : a = b
    · subst b
      rw [(hc μ a).2.2, (hc μ (π a)).2.2, h]
    have hm {u : Fin 4} (hu : u ≠ μ) : π u ≠ μ :=
      fun e => hu (π.injective (e.trans h.symm))
    have hn {u v : Fin 4} (huv : u ≠ v) : π u ≠ π v :=
      fun e => huv (π.injective e)
    obtain ⟨h₁, h₂, h₃⟩ := hr μ a b ha hb hab
    obtain ⟨h₄, h₅, h₆⟩ := hr μ (π a) (π b) (hm ha) (hm hb) (hn hab)
    exact eq_of_remaining_branch μ (π a) (π b) _ _
      (hm ha) (hm hb) (hn hab) (hm h₁) (hn h₂) (hn h₃) h₄ h₅ h₆

/-- A diagonal record observable invariant under relabeling the siblings
while keeping the realized branch fixed. -/
def BranchNeutralRecord (μ : Fin 4) (A : BoundaryMatrix) : Prop :=
  ∃ f : Fin 4 → ℂ, A = Matrix.diagonal f ∧
    ∀ π : Equiv.Perm (Fin 4), π μ = μ → ∀ a, f (π a) = f a

private theorem branchDiagonal_eq (μ : Fin 4) (z w : ℂ) :
    Matrix.diagonal (fun a : Fin 4 => if a = μ then z else w) =
      z • E μ μ + w • ((1 : BoundaryMatrix) - E μ μ) := by
  ext i j
  by_cases hij : i = j
  · subst j
    by_cases hi : i = μ
    · subst i
      simp [E]
    · simp [E, hi, Ne.symm hi]
  · have hmarked : ¬(μ = i ∧ μ = j) := fun h => hij (h.1.symm.trans h.2)
    simp [E, hij, hmarked]

/-- The realized branch is one orbit. The other three form one orbit
under the relabelings fixing it. -/
theorem branchNeutralRecord_iff (μ : Fin 4) (A : BoundaryMatrix) :
    BranchNeutralRecord μ A ↔
      ∃ z w : ℂ, A = z • E μ μ + w • ((1 : BoundaryMatrix) - E μ μ) := by
  constructor
  · rintro ⟨f, rfl, hf⟩
    obtain ⟨b, hb⟩ := exists_ne μ
    refine ⟨f μ, f b, ?_⟩
    rw [← branchDiagonal_eq]
    congr 1
    funext a
    by_cases ha : a = μ
    · simp [ha]
    · rw [ite_eq_right ha]
      have hh := hf (Equiv.swap b a) (Equiv.swap_apply_of_ne_of_ne (Ne.symm hb) (Ne.symm ha)) b
      rwa [Equiv.swap_apply_left] at hh
  · rintro ⟨z, w, rfl⟩
    refine ⟨fun a => if a = μ then z else w, (branchDiagonal_eq μ z w).symm, ?_⟩
    intro π hπ a
    have hmark : π a = μ ↔ a = μ :=
      ⟨fun h => π.injective (h.trans hπ.symm), fun h => h ▸ hπ⟩
    simp only [hmark]

/-- The commutant of the neutral record is exactly the algebra preserving
the line selected by the realized branch and its orthogonal complement. -/
theorem branchNeutralCommutant_iff (μ : Fin 4) (G : BoundaryMatrix) :
    (∀ A, BranchNeutralRecord μ A → Commute G A) ↔
      (∀ i, i ≠ μ → G i μ = 0) ∧ (∀ i, i ≠ μ → G μ i = 0) := by
  have hline : (∀ A, BranchNeutralRecord μ A → Commute G A) ↔ Commute G (E μ μ) := by
    constructor
    · intro h
      exact h _ ((branchNeutralRecord_iff μ _).2 ⟨1, 0, by simp⟩)
    · intro h A hA
      obtain ⟨z, w, rfl⟩ := (branchNeutralRecord_iff μ A).1 hA
      exact (h.smul_right z).add_right (((Commute.one_right G).sub_right h).smul_right w)
  rw [hline, commute_branchMatrixUnit_iff]
  simp

theorem spatialSibling_card (μ : Fin 4) : Fintype.card {ν : Fin 4 // ν ≠ μ} = 3 := by
  rw [Fintype.card_subtype_compl (fun ν : Fin 4 => ν = μ), Fintype.card_subtype_eq,
    Fintype.card_fin]

theorem pauliBures_branchNeutralCommutant (W : Operator (Fin 2)) (μ : Fin 4)
    (hW : Wᴴ * W = 1) (hμ : stationaryPauliComponent W μ ≠ 0) (G : BoundaryMatrix) :
    (∀ A, BranchNeutralRecord μ A → Commute G A) ↔
      Commute G (boundaryInPauliCoordinates
        (windowToBoundary (pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ))) := by
  rw [pauliBures_finalBoundaryProjector W μ hW hμ, branchNeutralCommutant_iff,
    commute_branchMatrixUnit_iff]
  simp

/-- The two summands are indexed by the branch reached by the polar and
its three orthogonal siblings. -/
def branchBlockIndices (μ : Fin 4) :
    ({ν : Fin 4 // ν = μ} ⊕ {ν : Fin 4 // ν ≠ μ}) ≃ Fin 4 :=
  Equiv.sumCompl (fun ν => ν = μ)

private theorem fromDiagonalBlocks_unitary {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (A : Operator ι) (B : Operator κ) :
    IsMatrixUnitary (Matrix.fromBlocks A 0 0 B) ↔ IsMatrixUnitary A ∧ IsMatrixUnitary B := by
  simp only [IsMatrixUnitary, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj, true_and]
  tauto

private theorem branchReindex_unitary {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (A : Operator ι) :
    IsMatrixUnitary (Matrix.reindex e e A) ↔ IsMatrixUnitary A := by
  let F := Matrix.reindexStarAlgEquiv ℂ ℂ e
  have hstar : (F A)ᴴ = F Aᴴ := (map_star F A).symm
  change ( (F A)ᴴ * F A = 1 ∧ F A * (F A)ᴴ = 1) ↔ _
  rw [hstar, ← map_mul F, ← map_mul F, ← map_one F]
  exact and_congr (F.injective.eq_iff) (F.injective.eq_iff)

/-- A neutral unitary splits into independently arbitrary unitary blocks
of sizes one and three in the coordinates of its own realized branch. -/
theorem branchNeutralUnitary_blocks (μ : Fin 4) (G : BoundaryMatrix) :
    (IsMatrixUnitary G ∧ ∀ A, BranchNeutralRecord μ A → Commute G A) ↔
    ∃ (A : Operator {ν : Fin 4 // ν = μ}) (B : Operator {ν : Fin 4 // ν ≠ μ}),
      IsMatrixUnitary A ∧ IsMatrixUnitary B ∧
        Matrix.reindex (branchBlockIndices μ) (branchBlockIndices μ)
          (Matrix.fromBlocks A 0 0 B) = G := by
  let e := branchBlockIndices μ
  constructor
  · rintro ⟨hG, hcomm⟩
    obtain ⟨hcol, hrow⟩ := (branchNeutralCommutant_iff μ G).1 hcomm
    let M := Matrix.reindex e.symm e.symm G
    have hM₁₂ : M.toBlocks₁₂ = 0 := by
      ext a b
      change G a.1 b.1 = 0
      rw [a.property]
      exact hrow b.1 b.property
    have hM₂₁ : M.toBlocks₂₁ = 0 := by
      ext a b
      change G a.1 b.1 = 0
      rw [b.property]
      exact hcol a.1 a.property
    have hM : Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ = M := by
      rw [← hM₁₂, ← hM₂₁, Matrix.fromBlocks_toBlocks]
    have hblocks := (fromDiagonalBlocks_unitary _ _).1
      (hM ▸ (show IsMatrixUnitary M from (branchReindex_unitary e.symm G).2 hG))
    refine ⟨M.toBlocks₁₁, M.toBlocks₂₂, hblocks.1, hblocks.2, ?_⟩
    change Matrix.reindex e e (Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂) = G
    rw [hM]
    exact (Matrix.reindex e e).apply_symm_apply G
  · rintro ⟨A, B, hA, hB, rfl⟩
    refine ⟨(branchReindex_unitary e _).2 ((fromDiagonalBlocks_unitary A B).2 ⟨hA, hB⟩),
      (branchNeutralCommutant_iff μ _).2 ⟨?_, ?_⟩⟩
    · intro i hi
      change Matrix.fromBlocks A 0 0 B (e.symm i) (e.symm μ) = 0
      dsimp only [e, branchBlockIndices]
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun a : Fin 4 => a = μ) hi,
        Equiv.sumCompl_symm_apply_of_pos (p := fun a : Fin 4 => a = μ) (a := μ) rfl]
      rfl
    · intro i hi
      change Matrix.fromBlocks A 0 0 B (e.symm μ) (e.symm i) = 0
      dsimp only [e, branchBlockIndices]
      rw [Equiv.sumCompl_symm_apply_of_neg (p := fun a : Fin 4 => a = μ) hi,
        Equiv.sumCompl_symm_apply_of_pos (p := fun a : Fin 4 => a = μ) (a := μ) rfl]
      rfl

def spatialBranchEquivFin3 (μ : Fin 4) : {ν : Fin 4 // ν ≠ μ} ≃ Fin 3 :=
  Fintype.equivFinOfCardEq (spatialSibling_card μ)

def branchColorMatrix (μ : Fin 4) (B : Operator (Fin 3)) : BoundaryMatrix :=
  Matrix.reindex (branchBlockIndices μ) (branchBlockIndices μ)
    (Matrix.fromBlocks 1 0 0
      (Matrix.reindex (spatialBranchEquivFin3 μ).symm (spatialBranchEquivFin3 μ).symm B))

/-- Determinant-one changes of basis on the three siblings act on the
whole boundary window with the Bures-selected line fixed pointwise. -/
def branchColorAction (μ : Fin 4) :
    Matrix.specialUnitaryGroup (Fin 3) ℂ →* Matrix.unitaryGroup (Fin 4) ℂ where
  toFun B := ⟨branchColorMatrix μ B.1, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change branchColorMatrix μ B.1 * (branchColorMatrix μ B.1)ᴴ = 1
    have hB : B.1 * B.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp B.property.1
    have hB' : B.1ᴴ * B.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp B.property.1
    exact ((branchReindex_unitary (branchBlockIndices μ) _).2
      ((fromDiagonalBlocks_unitary _ _).2 ⟨isMatrixUnitary_one,
        (branchReindex_unitary (spatialBranchEquivFin3 μ).symm _).2 ⟨hB', hB⟩⟩)).2⟩
  map_one' := by
    apply Subtype.ext
    change branchColorMatrix μ 1 = 1
    let F := Matrix.reindexStarAlgEquiv ℂ ℂ (branchBlockIndices μ)
    let S := Matrix.reindexStarAlgEquiv ℂ ℂ (spatialBranchEquivFin3 μ).symm
    change F (Matrix.fromBlocks 1 0 0 (S 1)) = 1
    rw [map_one S, Matrix.fromBlocks_one, map_one F]
  map_mul' B D := by
    apply Subtype.ext
    change branchColorMatrix μ (B.1 * D.1) =
      branchColorMatrix μ B.1 * branchColorMatrix μ D.1
    let F := Matrix.reindexStarAlgEquiv ℂ ℂ (branchBlockIndices μ)
    let S := Matrix.reindexStarAlgEquiv ℂ ℂ (spatialBranchEquivFin3 μ).symm
    change F (Matrix.fromBlocks 1 0 0 (S (B.1 * D.1))) =
      F (Matrix.fromBlocks 1 0 0 (S B.1)) * F (Matrix.fromBlocks 1 0 0 (S D.1))
    rw [← map_mul F, map_mul S]
    simp [Matrix.fromBlocks_multiply]

theorem branchColorAction_injective (μ : Fin 4) : Function.Injective (branchColorAction μ) := by
  intro B D h
  apply Subtype.ext
  have he : branchColorMatrix μ B.1 = branchColorMatrix μ D.1 := congrArg Subtype.val h
  have hblocks := (Matrix.reindex (branchBlockIndices μ) (branchBlockIndices μ)).injective he
  have hsp := congrArg Matrix.toBlocks₂₂ hblocks
  exact (Matrix.reindex (spatialBranchEquivFin3 μ).symm
    (spatialBranchEquivFin3 μ).symm).injective (by simpa only [Matrix.toBlocks_fromBlocks₂₂] using hsp)

theorem branchColorAction_neutral (μ : Fin 4) (B : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (A : BoundaryMatrix) (hA : BranchNeutralRecord μ A) :
    Commute (branchColorAction μ B).1 A := by
  have hB : B.1 * B.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp B.property.1
  have hB' : B.1ᴴ * B.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp B.property.1
  have hG := (branchNeutralUnitary_blocks μ (branchColorAction μ B).1).mpr
    ⟨1, _, isMatrixUnitary_one,
      (branchReindex_unitary (spatialBranchEquivFin3 μ).symm _).2 ⟨hB', hB⟩, rfl⟩
  exact hG.2 A hA

private theorem branchColorAction_markedColumn (μ : Fin 4)
    (B : Matrix.specialUnitaryGroup (Fin 3) ℂ) (i : Fin 4) :
    (branchColorAction μ B).1 i μ = if i = μ then 1 else 0 := by
  by_cases hi : i = μ
  · subst i
    rw [ite_eq_left rfl]
    let e := branchBlockIndices μ
    change Matrix.fromBlocks 1 0 0
      (Matrix.reindex (spatialBranchEquivFin3 μ).symm (spatialBranchEquivFin3 μ).symm B.1)
      (e.symm μ) (e.symm μ) = 1
    dsimp only [e, branchBlockIndices]
    rw [Equiv.sumCompl_symm_apply_of_pos (p := fun a : Fin 4 => a = μ) (a := μ) rfl]
    simp
  · rw [ite_eq_right hi]
    exact ((branchNeutralCommutant_iff μ _).mp (branchColorAction_neutral μ B)).1 i hi

/-- The color adjoint on a matrix unit from the marked line has the
defining action on its spatial column. -/
theorem branchColorAction_on_markedColumn (μ : Fin 4)
    (B : Matrix.specialUnitaryGroup (Fin 3) ℂ) (a i j : Fin 4) :
    adjointAction (branchColorAction μ B).1 (E a μ) i j =
      if j = μ then (branchColorAction μ B).1 i a else 0 := by
  let G := (branchColorAction μ B).1
  have ht : adjointAction G (E a μ) i j = G i a * star (G j μ) := by
    rw [adjointAction, E, Matrix.mul_apply, Finset.sum_eq_single μ]
    · simp
    · intro b _ hb
      rw [Matrix.mul_single_apply_of_ne 1 a μ i b hb G, zero_mul]
    · simp
  have hcol : G j μ = if j = μ then 1 else 0 := branchColorAction_markedColumn μ B j
  rw [ht, hcol]
  by_cases hj : j = μ
  · simp [hj, G]
  · simp [hj]

theorem branchColorAdjoint_injective (μ : Fin 4) :
    Function.Injective (fun B : Matrix.specialUnitaryGroup (Fin 3) ℂ =>
      barredUnitary (branchColorAction μ B).1) := by
  intro B D h
  apply branchColorAction_injective μ
  apply Subtype.ext
  ext i a
  have he := congrArg (fun U : BoundaryDefect => act U (E a μ) i μ) h
  simp only [barredUnitary_apply, branchColorAction_on_markedColumn, ite_true] at he
  exact he

private def allPauliOutcomesUnitary : Operator (Fin 2) :=
  !![(1 + Complex.I) / 2, (1 + Complex.I) / 2;
     (-1 + Complex.I) / 2, (1 - Complex.I) / 2]

private theorem allPauliOutcomesUnitary_unitary :
    allPauliOutcomesUnitaryᴴ * allPauliOutcomesUnitary = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [allPauliOutcomesUnitary, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.one_apply] <;>
    ring_nf <;> norm_num [Complex.I_sq, starRingEnd_apply]

private theorem allPauliOutcomesUnitary_coefficient (μ : Fin 4) :
    stationaryPauliCoefficient allPauliOutcomesUnitary μ =
      ![(1 : ℂ) / 2, Complex.I / 2, Complex.I / 2, Complex.I / 2] μ := by
  fin_cases μ <;>
    norm_num [stationaryPauliCoefficient, allPauliOutcomesUnitary, pauli, Matrix.trace,
      Matrix.diag_apply, Matrix.conjTranspose_apply, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf

theorem exists_unitary_allPauliBuresOutcomes :
    ∃ W : Operator (Fin 2), Wᴴ * W = 1 ∧
      ∀ μ, stationaryPauliComponent W μ ≠ 0 ∧
        boundaryInPauliCoordinates
          (windowToBoundary (pauliBuresPolar W μ * (pauliBuresPolar W μ)ᴴ)) = E μ μ := by
  refine ⟨allPauliOutcomesUnitary, allPauliOutcomesUnitary_unitary, fun μ => ?_⟩
  have hpauli : pauli μ ≠ 0 := by
    intro h
    have ht := pauli_trace_inner μ μ
    simp [h] at ht
  have hcoeff : stationaryPauliCoefficient allPauliOutcomesUnitary μ ≠ 0 := by
    rw [allPauliOutcomesUnitary_coefficient]
    fin_cases μ <;> norm_num [Complex.I_ne_zero]
  have hμ : stationaryPauliComponent allPauliOutcomesUnitary μ ≠ 0 := by
    rw [stationaryPauliComponent_eq]
    exact smul_ne_zero hcoeff hpauli
  exact ⟨hμ, pauliBures_finalBoundaryProjector _ μ allPauliOutcomesUnitary_unitary hμ⟩

end
end BoundaryV2












