module
public import PartIVPhaseTableV2
public import PartIVCompositeExchangeV2
@[expose] public section

/-! Two copies of the actual phase-family carrier, with the common
diagonal adjoint action. The multiplicities count ordered tensor pairs. -/

namespace BoundaryV2

set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

abbrev PhasePairIndex := SwapTableCell × SwapTableCell

def phaseCellCharge (a : SwapTableCell) (i : Fin 4) : ℤ :=
  (if a.1 = i then 1 else 0) - (if a.2 = i then 1 else 0)

def phasePairCharge (a : PhasePairIndex) (i : Fin 4) : ℤ :=
  phaseCellCharge a.1 i + phaseCellCharge a.2 i

def phasePairCharacter (g : Fin 4 → unitary ℂ) (a : PhasePairIndex) : unitary ℂ :=
  ∏ i, g i ^ phasePairCharge a i

private theorem phaseCellCharacter_product (g : Fin 4 → unitary ℂ) (a : SwapTableCell) :
    (∏ i, g i ^ phaseCellCharge a i) = g a.1 * (g a.2)⁻¹ := by
  have hpoint (i j : Fin 4) : g i ^ (if j = i then (1 : ℤ) else 0) =
      if j = i then g i else 1 := by
    by_cases h : j = i <;> simp [h]
  simp only [phaseCellCharge, zpow_sub, ← div_eq_mul_inv]
  rw [Finset.prod_div_distrib]
  simp only [hpoint, Finset.prod_ite_eq, Finset.mem_univ, ite_true]

theorem phasePairCharacter_product (g : Fin 4 → unitary ℂ) (a : PhasePairIndex) :
    phasePairCharacter g a =
      (g a.1.1 * (g a.1.2)⁻¹) * (g a.2.1 * (g a.2.2)⁻¹) := by
  simp only [phasePairCharacter, phasePairCharge, zpow_add]
  rw [Finset.prod_mul_distrib, phaseCellCharacter_product, phaseCellCharacter_product]

/-- The computed charge is the actual character of the tensor action. -/
theorem phasePairedWindowCharacter (g : Fin 4 → unitary ℂ) (a : PhasePairIndex) :
    let D := Matrix.diagonal (fun i => (g i : ℂ))
    adjointAction (D ⊗ₖ D) (E a.1.1 a.1.2 ⊗ₖ E a.2.1 a.2.2) =
      (phasePairCharacter g a : ℂ) • (E a.1.1 a.1.2 ⊗ₖ E a.2.1 a.2.2) := by
  intro D
  rw [fusionTensor_adjointAction, swapPhaseDiagonalCharacter, swapPhaseDiagonalCharacter,
    phasePairCharacter_product]
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul,
    Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
  ring

abbrev PhasePairChargeKey := ℤ × ℤ × ℤ × ℤ

def phasePairKey (a : PhasePairIndex) : PhasePairChargeKey :=
  (phasePairCharge a 0, phasePairCharge a 1, phasePairCharge a 2, phasePairCharge a 3)

theorem phasePairKey_eq_iff (a b : PhasePairIndex) :
    phasePairKey a = phasePairKey b ↔ ∀ i, phasePairCharge a i = phasePairCharge b i := by
  simp only [phasePairKey, Prod.mk.injEq, Fin.forall_fin_succ, Fin.forall_fin_zero, and_true]
  rfl

private noncomputable def phaseWeightProbe : unitary ℂ :=
  ⟨Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5), by
    rw [Unitary.mem_iff_star_mul_self]
    have hnorm : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5)‖ = 1 := by
      have hx : 2 * (Real.pi : ℂ) * Complex.I / 5 =
          (((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
        push_cast
        ring
      rw [hx, Complex.norm_exp_ofReal_mul_I]
    simpa [hnorm] using Complex.conj_mul' (Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 5))⟩

private theorem phaseWeightProbe_primitive : IsPrimitiveRoot (phaseWeightProbe : ℂ) 5 :=
  Complex.isPrimitiveRoot_exp 5 (by decide)

private theorem phasePairCharge_bounds (a : PhasePairIndex) (i : Fin 4) :
    -2 ≤ phasePairCharge a i ∧ phasePairCharge a i ≤ 2 := by
  unfold phasePairCharge phaseCellCharge
  split_ifs <;> omega

private theorem phasePairCharacter_single (i : Fin 4) (a : PhasePairIndex) :
    phasePairCharacter (fun j => if j = i then phaseWeightProbe else 1) a =
      phaseWeightProbe ^ phasePairCharge a i := by
  classical
  unfold phasePairCharacter
  rw [Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- The integer-weight key distinguishes the characters of the simultaneous
diagonal action. Testing one component with a primitive fifth root
distinguishes all exponents from minus two through two. -/
theorem phasePairKey_eq_iff_characters (a b : PhasePairIndex) :
    phasePairKey a = phasePairKey b ↔ ∀ g, phasePairCharacter g a = phasePairCharacter g b := by
  rw [phasePairKey_eq_iff]
  constructor
  · intro h g
    unfold phasePairCharacter
    exact Finset.prod_congr rfl fun i _ => congrArg (fun n : ℤ => g i ^ n) (h i)
  · intro h i
    have he := h (fun j => if j = i then phaseWeightProbe else 1)
    rw [phasePairCharacter_single, phasePairCharacter_single] at he
    have hz : phaseWeightProbe ^ (phasePairCharge a i - phasePairCharge b i) = 1 := by
      rw [zpow_sub, he, mul_inv_cancel]
    have hcomplex : (phaseWeightProbe : ℂ) ^
        (phasePairCharge a i - phasePairCharge b i) = 1 := by
      simpa only [Unitary.coe_zpow, Submonoid.coe_one] using
        congrArg (fun z : unitary ℂ => (z : ℂ)) hz
    obtain ⟨q, hq⟩ := (phaseWeightProbe_primitive.zpow_eq_one_iff_dvd _).mp hcomplex
    have ha := phasePairCharge_bounds a i
    have hb := phasePairCharge_bounds b i
    omega

def phaseRetainedCells : Finset SwapTableCell :=
  Finset.univ.filter fun a => a.1 ≠ a.2

def phasePairCells : Finset PhasePairIndex :=
  phaseRetainedCells ×ˢ phaseRetainedCells

def phasePairKeys : Finset PhasePairChargeKey :=
  phasePairCells.image phasePairKey

def phasePairMultiplicity (q : PhasePairChargeKey) : ℕ :=
  (phasePairCells.filter fun a => phasePairKey a = q).card

def phasePairWeightPattern (q : PhasePairChargeKey) : ℕ × ℕ :=
  let w := [q.1.natAbs, q.2.1.natAbs, q.2.2.1.natAbs, q.2.2.2.natAbs]
  (w.sum, (w.filter fun n => n = 2).length)

/-- Each row records the number of distinct weights of that pattern and
the fiber multiplicity of each. -/
def phasePairChargeTable : List (ℕ × Finset ℕ) :=
  [(0, 0), (2, 0), (4, 2), (4, 1), (4, 0)].map fun pattern =>
    let charges := phasePairKeys.filter fun q => phasePairWeightPattern q = pattern
    (charges.card, charges.image phasePairMultiplicity)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem phasePairChargeTable_exact :
    phasePairCells.card = 144 ∧ phasePairKeys.card = 55 ∧
    phasePairChargeTable = [(1, {12}), (12, {4}), (12, {1}), (24, {2}), (6, {4})] := by
  decide

/-- The phase of one Pauli coordinate is a diagonal entry of the actual
plaquette, whose stationarity supplies its unit modulus. -/
noncomputable def swapPhasePlaquettePhase (z : unitary ℂ) (p : Fin 6) (i : Fin 4) : unitary ℂ := by
  let W := stationaryPauliParentPlaquette (spatialSwapParent z) p
  refine ⟨W i i, Unitary.mem_iff_star_mul_self.mpr ?_⟩
  have hW : W = Matrix.diagonal (fun a => W a a) := spatialSwapPlaquette_isDiagonal z p
  have h := congrArg (fun (A : BoundaryMatrix) => A i i)
    (stationaryPauliFace_unitary _ (spatialSwapParent_unitary z) p).1
  change (Wᴴ * W) i i = (1 : BoundaryMatrix) i i at h
  rw [hW, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal'] at h
  simpa only [Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.star_apply, Matrix.one_apply_eq] using h

set_option maxHeartbeats 900000 in
theorem swapPhasePairedFace_diagonal (z : unitary ℂ) (p : Fin 6) :
    let W := barredUnitary (stationaryPauliParentPlaquette (spatialSwapParent z) p)
    (W ⊗ₖ W) - (1 : Operator PhasePairIndex) = Matrix.diagonal (fun a : PhasePairIndex =>
      (phasePairCharacter (swapPhasePlaquettePhase z p) a : ℂ) - 1) := by
  intro W
  let d : SwapTableCell → ℂ := stationaryGramDiagonalTest (spatialSwapParent z) (.inr (.inr p))
  have h : W = Matrix.diagonal d :=
    stationaryGramAction_diagonal _ (spatialSwapParent_unitary z)
      (spatialSwapPlaquette_isDiagonal z) (.inr (.inr p))
  have hchar (a : PhasePairIndex) :
      d a.1 * d a.2 = (phasePairCharacter (swapPhasePlaquettePhase z p) a : ℂ) := by
    rw [phasePairCharacter_product]
    simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
    rfl
  calc
    _ = (Matrix.diagonal d ⊗ₖ Matrix.diagonal d) - 1 :=
      congrArg (fun A : BoundaryDefect => (A ⊗ₖ A) - (1 : Operator PhasePairIndex)) h
    _ = Matrix.diagonal (fun a : PhasePairIndex => d a.1 * d a.2 - 1) :=
      pairedDiagonal_defect d
    _ = _ := congrArg Matrix.diagonal (funext fun a => congrArg (· - (1 : ℂ)) (hchar a))

/-- The quadratic of the actual paired defect faces before taking the
composite neutral compression of IV.4(iii). -/
noncomputable def swapPhasePairedDefectQuadratic (z : unitary ℂ) : Operator PhasePairIndex :=
  quadraticDefectMatrix fun p : Fin 6 =>
    let W := barredUnitary (stationaryPauliParentPlaquette (spatialSwapParent z) p)
    (W ⊗ₖ W) - 1

theorem swapPhasePairedDefectQuadratic_diagonal (z : unitary ℂ) :
    swapPhasePairedDefectQuadratic z = Matrix.diagonal (fun a : PhasePairIndex =>
      ∑ p : Fin 6, 2 * (Complex.normSq
        ((phasePairCharacter (swapPhasePlaquettePhase z p) a : ℂ) - 1) : ℂ)) := by
  unfold swapPhasePairedDefectQuadratic quadraticDefectMatrix
  simp_rw [swapPhasePairedFace_diagonal, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal']
  ext a b
  by_cases h : a = b
  · subst b
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.diagonal_apply_eq, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro p _
    rw [Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
    ring
  · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ h]

/-- The paired quadratic is scalar on each of the enumerated charge
subspaces. The identification uses equality of represented characters. -/
theorem swapPhasePairedDefectQuadratic_sameCharge (z : unitary ℂ)
    (a b : PhasePairIndex) (h : phasePairKey a = phasePairKey b) :
    swapPhasePairedDefectQuadratic z a a = swapPhasePairedDefectQuadratic z b b := by
  simp only [swapPhasePairedDefectQuadratic_diagonal, Matrix.diagonal_apply_eq]
  apply Finset.sum_congr rfl
  intro p _
  rw [(phasePairKey_eq_iff_characters a b).mp h (swapPhasePlaquettePhase z p)]







end BoundaryV2
