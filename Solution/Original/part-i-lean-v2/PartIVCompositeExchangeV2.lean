module
public import PartIVBosonicEnumerationV2
public import PartIVEnumerationV2
public import PartIVReceivingBimoduleV2
@[expose] public section

/-!
# Exchange for the paired action of one stationary window

The two copies use the same stationary transition. The dimensions below
count the two exchange subspaces of the represented product. Identifying
the occupied composite space also requires the product comparison of IV.4(i).
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

section ExchangeSubspaces

variable {ι : Type*}

/-- The coefficients of the two-factor tensor on which exchange is minus
the identity. -/
def alternatingPairSpace (ι : Type*) : Submodule ℂ (ι × ι → ℂ) where
  carrier := {X | ∀ i j, X (i, j) = -X (j, i)}
  zero_mem' := by simp
  add_mem' := by
    intro X Y hX hY i j
    change X (i, j) + Y (i, j) = -(X (j, i) + Y (j, i))
    rw [hX i j, hY i j, neg_add]
  smul_mem' := by
    intro a X hX i j
    change a * X (i, j) = -(a * X (j, i))
    rw [hX i j, mul_neg]

/-- The projectors `(I + exchange) / 2` and `(I - exchange) / 2`
decompose every ordered pair, with inverse given by addition. -/
def pairExchangeDecomposition :
    (ι × ι → ℂ) ≃ₗ[ℂ] (symmetricPairSpace ι × alternatingPairSpace ι) where
  toFun X :=
    (⟨fun p => (X p + exchangePair X p) / 2, by
      intro i j
      change (X (i, j) + X (j, i)) / 2 = (X (j, i) + X (i, j)) / 2
      rw [add_comm (X (i, j))]⟩,
     ⟨fun p => (X p - exchangePair X p) / 2, by
      intro i j
      change (X (i, j) - X (j, i)) / 2 = -((X (j, i) - X (i, j)) / 2)
      ring⟩)
  invFun X p := X.1.val p + X.2.val p
  left_inv X := by
    funext p
    change (X p + exchangePair X p) / 2 + (X p - exchangePair X p) / 2 = X p
    ring
  right_inv X := by
    rcases X with ⟨⟨S, hS⟩, ⟨A, hA⟩⟩
    apply Prod.ext <;> apply Subtype.ext <;> funext p <;> rcases p with ⟨i, j⟩
    · change ((S (i, j) + A (i, j)) + (S (j, i) + A (j, i))) / 2 = S (i, j)
      rw [← hS i j, hA j i]
      ring
    · change ((S (i, j) + A (i, j)) - (S (j, i) + A (j, i))) / 2 = A (i, j)
      rw [← hS i j, hA j i]
      ring
  map_add' X Y := by
    apply Prod.ext <;> apply Subtype.ext <;> funext p <;> rcases p with ⟨i, j⟩
    · change ((X (i,j) + Y (i,j)) + (X (j,i) + Y (j,i))) / 2 =
        (X (i,j) + X (j,i)) / 2 + (Y (i,j) + Y (j,i)) / 2
      ring
    · change ((X (i,j) + Y (i,j)) - (X (j,i) + Y (j,i))) / 2 =
        (X (i,j) - X (j,i)) / 2 + (Y (i,j) - Y (j,i)) / 2
      ring
  map_smul' a X := by
    apply Prod.ext <;> apply Subtype.ext <;> funext p <;> rcases p with ⟨i, j⟩
    · change (a * X (i,j) + a * X (j,i)) / 2 = a * ((X (i,j) + X (j,i)) / 2)
      ring
    · change (a * X (i,j) - a * X (j,i)) / 2 = a * ((X (i,j) - X (j,i)) / 2)
      ring

theorem alternatingPair_mem_iff {X : ι × ι → ℂ} :
    X ∈ alternatingPairSpace ι ↔ exchangePair X = -X := by
  constructor
  · intro h
    funext p
    exact h p.2 p.1
  · intro h i j
    exact congrFun h (j, i)

theorem symmetricPair_mem_iff {X : ι × ι → ℂ} :
    X ∈ symmetricPairSpace ι ↔ exchangePair X = X := by
  constructor
  · intro h
    funext p
    exact h p.2 p.1
  · intro h i j
    exact congrFun h (j, i)

theorem pairExchange_finrank_add [Fintype ι] :
    Module.finrank ℂ (symmetricPairSpace ι) + Module.finrank ℂ (alternatingPairSpace ι) =
      Fintype.card ι * Fintype.card ι := by
  have h := LinearEquiv.finrank_eq (pairExchangeDecomposition (ι := ι))
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Module.finrank_prod] at h
  exact h.symm

theorem pairExchange_finrank_alternating [Fintype ι] :
    Module.finrank ℂ (alternatingPairSpace ι) =
      Fintype.card ι * Fintype.card ι - (Fintype.card ι + 1).choose 2 := by
  have h := pairExchange_finrank_add (ι := ι)
  rw [finrank_symmetricPairSpace] at h
  omega

theorem rank32_pairExchangeCounts :
    Module.finrank ℂ (symmetricPairSpace (Fin 3 × Fin 2)) = 21 ∧
      Module.finrank ℂ (alternatingPairSpace (Fin 3 × Fin 2)) = 15 := by
  rw [finrank_symmetricPairSpace, pairExchange_finrank_alternating,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  decide

end ExchangeSubspaces

section PairedAction

variable {ι : Type*} [Fintype ι]

/-- Exchanging the copies commutes with applying the same represented action
to each factor. The proof applies to any matrix on the common factor. -/
theorem exchangePair_commutes_pairedAction (G : Matrix ι ι ℂ) (X : ι × ι → ℂ) :
    exchangePair ((G ⊗ₖ G) *ᵥ X) = (G ⊗ₖ G) *ᵥ exchangePair X := by
  funext p
  rcases p with ⟨i, j⟩
  simp only [exchangePair, Matrix.mulVec, dotProduct, Prod.swap_prod_mk,
    Matrix.kronecker_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => by rw [mul_comm (G j b) (G i a)]

theorem pairedAction_preserves_exchange (G : Matrix ι ι ℂ) (X : ι × ι → ℂ) :
    (X ∈ symmetricPairSpace ι → (G ⊗ₖ G) *ᵥ X ∈ symmetricPairSpace ι) ∧
      (X ∈ alternatingPairSpace ι → (G ⊗ₖ G) *ᵥ X ∈ alternatingPairSpace ι) := by
  constructor
  · rw [symmetricPair_mem_iff, symmetricPair_mem_iff, exchangePair_commutes_pairedAction]
    intro h
    rw [h]
  · rw [alternatingPair_mem_iff, alternatingPair_mem_iff, exchangePair_commutes_pairedAction]
    intro h
    rw [h, Matrix.mulVec_neg]

omit [Fintype ι] in
/-- The eigenvalue of the paired defect at `(a,b)` is the product of the
two action eigenvalues, minus the identity contribution. -/
theorem pairedDiagonal_defect [DecidableEq ι] (d : ι → ℂ) :
    (Matrix.diagonal d ⊗ₖ Matrix.diagonal d) - (1 : Operator (ι × ι)) =
      Matrix.diagonal (fun a : ι × ι => d a.1 * d a.2 - 1) := by
  rw [Matrix.diagonal_kronecker_diagonal, ← Matrix.diagonal_one', Matrix.diagonal_sub]
  rfl

end PairedAction

section StationaryPairedAction

/-- Both exchange subspaces are preserved by each of the six plaquettes of
the same parent acting on two ordered copies. -/
theorem stationaryPauliPlaquette_preserves_exchange
    (V : BoundaryMatrix) (p : Fin 6) (X : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) → ℂ) :
    let W := barredUnitary (stationaryPauliParentPlaquette V p)
    (X ∈ symmetricPairSpace (Fin 4 × Fin 4) →
      (W ⊗ₖ W) *ᵥ X ∈ symmetricPairSpace (Fin 4 × Fin 4)) ∧
    (X ∈ alternatingPairSpace (Fin 4 × Fin 4) →
      (W ⊗ₖ W) *ᵥ X ∈ alternatingPairSpace (Fin 4 × Fin 4)) :=
  pairedAction_preserves_exchange _ X

/-- The action of the same child on both ordinary tensor slots is the
adjoint action of its product unitary. -/
theorem stationaryPauliChild_pairedAdjoint
    (V : BoundaryMatrix) (μ : Fin 4) (X Y : BoundaryMatrix) :
    let U := stationaryPauliFourWindow V μ
    adjointAction (U ⊗ₖ U) (X ⊗ₖ Y) = adjointAction U X ⊗ₖ adjointAction U Y :=
  fusionTensor_adjointAction _ X _ Y

/-- For the phase `(i)` swap parent, the two factors each have the same
plaquette sign on their nonzero defect support. The product sign is one
on every paired coefficient of that support. -/
theorem imaginarySwap_pairedPlaquette_on_defectSupport (p : Fin 6)
    (X : (Fin 4 × Fin 4) × (Fin 4 × Fin 4) → ℂ)
    (hX : ∀ a b : Fin 4 × Fin 4,
      ¬(receivingSwapSide a.1 ≠ receivingSwapSide a.2 ∧
        receivingSwapSide b.1 ≠ receivingSwapSide b.2) → X (a,b) = 0) :
    let W := barredUnitary (stationaryPauliParentPlaquette receivingImaginarySwapParent p)
    (W ⊗ₖ W) *ᵥ X = X := by
  intro W
  let d (a : Fin 4 × Fin 4) : ℂ :=
    if (p = 2 ∨ p = 3) ∧ receivingSwapSide a.1 ≠ receivingSwapSide a.2 then -2 else 0
  have hW := stationaryOrientedDefect_imaginarySwap_diagonal p
  change W - 1 = Matrix.diagonal d at hW
  have hdiag : W = Matrix.diagonal (fun a => d a + 1) := by
    rw [sub_eq_iff_eq_add] at hW
    rw [hW, ← Matrix.diagonal_one', Matrix.diagonal_add]
    rfl
  rw [hdiag, Matrix.diagonal_kronecker_diagonal]
  funext x
  rcases x with ⟨a,b⟩
  rw [Matrix.mulVec_diagonal]
  change (d a + 1) * (d b + 1) * X (a,b) = X (a,b)
  by_cases hs : receivingSwapSide a.1 ≠ receivingSwapSide a.2 ∧
      receivingSwapSide b.1 ≠ receivingSwapSide b.2
  · by_cases hp : p = 2 ∨ p = 3 <;> norm_num [d, hp, hs.1, hs.2]
  · rw [hX a b hs, mul_zero]

/-- In the diagonal product of any number of copies at the same parent,
coefficients built from its one-copy defect support have plaquette sign
determined by the parity of the number of factors. -/
theorem imaginarySwap_productPlaquette_on_defectSupport
    (n : ℕ) (p : Fin 6) (X : (Fin n → Fin 4 × Fin 4) → ℂ)
    (hX : ∀ w : Fin n → Fin 4 × Fin 4,
      ¬(∀ r, receivingSwapSide (w r).1 ≠ receivingSwapSide (w r).2) → X w = 0) :
    (Matrix.diagonal (fun w : Fin n → Fin 4 × Fin 4 => ∏ r,
      barredUnitary (stationaryPauliParentPlaquette receivingImaginarySwapParent p) (w r) (w r))) *ᵥ X =
      (if p = 2 ∨ p = 3 then (-1 : ℂ)^n else 1) • X := by
  have hentry (a : Fin 4 × Fin 4) (ha : receivingSwapSide a.1 ≠ receivingSwapSide a.2) :
      barredUnitary (stationaryPauliParentPlaquette receivingImaginarySwapParent p) a a =
        if p = 2 ∨ p = 3 then -1 else 1 := by
    have he := congrArg (fun M : BoundaryDefect => M a a)
      (stationaryOrientedDefect_imaginarySwap_diagonal p)
    simp only [stationaryOrientedDefect, Matrix.sub_apply, Matrix.one_apply_eq,
      Matrix.diagonal_apply_eq] at he
    have ht := (sub_eq_iff_eq_add.mp he)
    by_cases hp : p = 2 ∨ p = 3
    · simpa [hp, ha, show (-2 : ℂ) + 1 = -1 by norm_num] using ht
    · simpa [hp] using ht
  funext w
  rw [Matrix.mulVec_diagonal]
  change (∏ r : Fin n,
      barredUnitary (stationaryPauliParentPlaquette receivingImaginarySwapParent p) (w r) (w r)) *
      X w = (if p = 2 ∨ p = 3 then (-1 : ℂ)^n else 1) * X w
  by_cases hs : ∀ r, receivingSwapSide (w r).1 ≠ receivingSwapSide (w r).2
  · simp_rw [fun r => hentry (w r) (hs r)]
    by_cases hp : p = 2 ∨ p = 3 <;> simp [hp, Finset.prod_const]
  · rw [hX w hs, mul_zero, mul_zero]

end StationaryPairedAction








end
end BoundaryV2
