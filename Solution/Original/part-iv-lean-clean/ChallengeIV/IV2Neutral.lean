module
public import ChallengeIV.Coordinate4
public import ChallengeIV.PauliLabels
public import ChallengeIV.IV2Z6
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
theorem commute_branchMatrixUnit_iff (W : M4) (a b : Fin 4) :
    Commute W (E a b) ↔ W a a = W b b ∧
      (∀ i, i ≠ a → W i a = 0) ∧ (∀ j, j ≠ b → W b j = 0) := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_, fun j hj => ?_⟩
    · simpa [E] using congrArg (fun M : M4 => M a b) h.eq
    · simpa [E, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi] using
        congrArg (fun M : M4 => M i b) h.eq
    · simpa [E, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj] using
        (congrArg (fun M : M4 => M a j) h.eq).symm
  · rintro ⟨hentry, hcol, hrow⟩
    change W * E a b = E a b * W
    ext i j
    by_cases hi : i = a <;> by_cases hj : j = b
    · subst i j
      simpa [E] using hentry
    · subst i
      simp [E, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, hrow j hj]
    · subst j
      simp [E, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi, hcol i hi]
    · rw [E, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj,
        Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]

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
def BranchNeutralRecord (μ : Fin 4) (A : M4) : Prop :=
  ∃ f : Fin 4 → ℂ, A = Matrix.diagonal f ∧
    ∀ π : Equiv.Perm (Fin 4), π μ = μ → ∀ a, f (π a) = f a

private theorem branchDiagonal_eq (μ : Fin 4) (z w : ℂ) :
    Matrix.diagonal (fun a : Fin 4 => if a = μ then z else w) =
      z • E μ μ + w • ((1 : M4) - E μ μ) := by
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
theorem branchNeutralRecord_iff (μ : Fin 4) (A : M4) :
    BranchNeutralRecord μ A ↔
      ∃ z w : ℂ, A = z • E μ μ + w • ((1 : M4) - E μ μ) := by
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

theorem branchNeutralCommutant_iff (μ : Fin 4) (G : M4) :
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
theorem branchNeutralUnitary_blocks (μ : Fin 4) (G : M4) :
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

def branchColorMatrix (μ : Fin 4) (B : Operator (Fin 3)) : M4 :=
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
    (A : M4) (hA : BranchNeutralRecord μ A) :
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
  have he := congrArg (fun U : End4 => act U (E a μ) i μ) h
  simp only [barredUnitary_apply, branchColorAction_on_markedColumn, ite_true] at he
  exact he


end
end ChallengeIV
