module
public import PartIVBimoduleV2
@[expose] public section

/-!
# Part IV.2(iii) · Orientation, distance sign, and event localization

The ordered branch transposition `(μ,ν) ↔ (ν,μ)` has two separately derived
consequences.  Part II sends the plaquette and its non-closure defect to their
adjoints.  Part III exchanges the two distance signs precisely on the two
selected branch axes.  This file proves both consequences from the existing
constructions, builds the corresponding orthogonal cylinder projectors and
event-localized weights, and proves the induced involutive class pairing.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2000
set_option linter.unusedSimpArgs false
open scoped BigOperators Matrix ComplexOrder

/-! ## The ordered two-step future labels -/

/-- Convert the fixed-grade word carrier to the variable-grade list carrier
used by the exact Part III tree distance. -/
def wordToBranchWord : (depth : ℕ) → Word depth → BranchWord
  | 0, _ => []
  | depth + 1, (eta, mu) => wordToBranchWord depth eta ++ [mu]

/-- A future word whose first two symbols have the specified orientation. -/
def orderedFutureWord (tailDepth : ℕ) (mu nu : Fin 4)
    (zeta : Word tailDepth) : BranchWord :=
  mu :: nu :: wordToBranchWord tailDepth zeta

theorem orderedFutureDistanceChange
    (tailDepth : ℕ) (alpha mu nu : Fin 4) (zeta : Word tailDepth) :
    forwardDistanceChange alpha (orderedFutureWord tailDepth mu nu zeta) =
      if alpha = mu then -1 else 1 := by
  rw [forwardDistanceChange_eq]
  simp [orderedFutureWord, singleton_wordPrefix_cons_iff]

/-- Reversing the first two distinct symbols reverses the Part III distance
sign exactly on the two axes named by those symbols. -/
theorem orderedFutureDistanceChange_reversed_iff
    (tailDepth : ℕ) (alpha mu nu : Fin 4) (zeta : Word tailDepth)
    (hmunu : mu ≠ nu) :
    forwardDistanceChange alpha (orderedFutureWord tailDepth nu mu zeta) =
        -forwardDistanceChange alpha (orderedFutureWord tailDepth mu nu zeta) ↔
      alpha = mu ∨ alpha = nu := by
  rw [orderedFutureDistanceChange, orderedFutureDistanceChange]
  by_cases hamu : alpha = mu
  · simp [hamu, hmunu]
  · by_cases hanu : alpha = nu
    · subst alpha
      simp [Ne.symm hmunu]
    · simp [hamu, hanu]

/-- The complete finite future-label carrier `Λ² × Λ^tailDepth`. -/
abbrev TwoStepFuture (tailDepth : ℕ) :=
  Fin 4 × (Fin 4 × Word tailDepth)

/-- Read a label in `Λ² × Λ^tailDepth` as a branch word. -/
def twoStepFutureWord (tailDepth : ℕ) (eta : TwoStepFuture tailDepth) : BranchWord :=
  orderedFutureWord tailDepth eta.1 eta.2.1 eta.2.2

theorem twoStepFutureDistanceChange
    (tailDepth : ℕ) (alpha : Fin 4) (eta : TwoStepFuture tailDepth) :
    forwardDistanceChange alpha (twoStepFutureWord tailDepth eta) =
      if alpha = eta.1 then -1 else 1 := by
  exact orderedFutureDistanceChange tailDepth alpha eta.1 eta.2.1 eta.2.2

/-! ## Ordered cylinder projectors and the sign observable -/

/-- The projector onto all future labels beginning with the ordered pair
`(mu,nu)`. -/
def orientationCylinderProjector (tailDepth : ℕ) (mu nu : Fin 4) :
    Operator (TwoStepFuture tailDepth) :=
  Matrix.diagonal fun eta =>
    if eta.1 = mu ∧ eta.2.1 = nu then (1 : ℂ) else 0

/-- The diagonal definition is exactly the cylinder sum written in the
challenge: one matrix unit for every unresolved tail. -/
theorem orientationCylinderProjector_eq_sum
    (tailDepth : ℕ) (mu nu : Fin 4) :
    orientationCylinderProjector tailDepth mu nu =
      ∑ zeta : Word tailDepth,
        E (mu, (nu, zeta)) (mu, (nu, zeta)) := by
  rw [orientationCylinderProjector, ← Matrix.sum_single_eq_diagonal]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single mu]
  · rw [Finset.sum_eq_single nu]
    · simp [E]
    · intro other _ hother
      simp [hother]
    · simp
  · intro other _ hother
    simp [hother]
  · simp

theorem orientationCylinderProjector_apply
    (tailDepth : ℕ) (mu nu : Fin 4)
    (eta xi : TwoStepFuture tailDepth) :
    orientationCylinderProjector tailDepth mu nu eta xi =
      if eta = xi then
        (if eta.1 = mu ∧ eta.2.1 = nu then (1 : ℂ) else 0)
      else 0 := by
  by_cases h : eta = xi
  · subst xi
    simp [orientationCylinderProjector]
  · simp [orientationCylinderProjector, h]

theorem orientationCylinderProjector_selfadjoint
    (tailDepth : ℕ) (mu nu : Fin 4) :
    (orientationCylinderProjector tailDepth mu nu)ᴴ =
      orientationCylinderProjector tailDepth mu nu := by
  ext eta xi
  by_cases h : eta = xi
  · subst xi
    simp [orientationCylinderProjector, Matrix.conjTranspose_apply]
  · simp [orientationCylinderProjector, Matrix.conjTranspose_apply, h, Ne.symm h]

theorem orientationCylinderProjector_idempotent
    (tailDepth : ℕ) (mu nu : Fin 4) :
    orientationCylinderProjector tailDepth mu nu *
        orientationCylinderProjector tailDepth mu nu =
      orientationCylinderProjector tailDepth mu nu := by
  rw [orientationCylinderProjector, Matrix.diagonal_mul_diagonal]
  congr 1
  funext eta
  by_cases h : eta.1 = mu ∧ eta.2.1 = nu <;> simp [h]

theorem orientationCylinderProjector_orthogonal
    (tailDepth : ℕ) (mu nu : Fin 4) (hmunu : mu ≠ nu) :
    orientationCylinderProjector tailDepth mu nu *
        orientationCylinderProjector tailDepth nu mu = 0 := by
  rw [orientationCylinderProjector, orientationCylinderProjector,
    Matrix.diagonal_mul_diagonal]
  ext eta xi
  by_cases hdiag : eta = xi
  · subst xi
    rw [Matrix.diagonal_apply_eq, Matrix.zero_apply]
    by_cases hleft : eta.1 = mu ∧ eta.2.1 = nu
    · by_cases hright : eta.1 = nu ∧ eta.2.1 = mu
      · exact (hmunu (hleft.1.symm.trans hright.1)).elim
      · simp [hleft, hright, hmunu, Ne.symm hmunu]
    · simp [hleft]
  · simp [Matrix.diagonal_apply_ne _ hdiag]

theorem orientationCylinderProjector_orthogonal_reverse
    (tailDepth : ℕ) (mu nu : Fin 4) (hmunu : mu ≠ nu) :
    orientationCylinderProjector tailDepth nu mu *
        orientationCylinderProjector tailDepth mu nu = 0 := by
  exact orientationCylinderProjector_orthogonal tailDepth nu mu (Ne.symm hmunu)

/-- The unordered sum of the two ordered orientations. -/
def unorderedOrientationProjector (tailDepth : ℕ) (mu nu : Fin 4) :
    Operator (TwoStepFuture tailDepth) :=
  orientationCylinderProjector tailDepth mu nu +
    orientationCylinderProjector tailDepth nu mu

/-- The integer Part III distance change, represented diagonally on the
complete future-label space. -/
def branchDistanceSign (tailDepth : ℕ) (alpha : Fin 4) :
    Operator (TwoStepFuture tailDepth) :=
  Matrix.diagonal fun eta =>
    (forwardDistanceChange alpha (twoStepFutureWord tailDepth eta) : ℂ)

/-- The diagonal definition is exactly the matrix-unit sum of all integer
distance changes on the complete future-label space. -/
theorem branchDistanceSign_eq_sum
    (tailDepth : ℕ) (alpha : Fin 4) :
    branchDistanceSign tailDepth alpha =
      ∑ eta : TwoStepFuture tailDepth,
        (forwardDistanceChange alpha (twoStepFutureWord tailDepth eta) : ℂ) •
          E eta eta := by
  rw [branchDistanceSign, ← Matrix.sum_single_eq_diagonal]
  apply Finset.sum_congr rfl
  intro eta _
  simp [E]

theorem branchDistanceSign_apply
    (tailDepth : ℕ) (alpha : Fin 4) (eta xi : TwoStepFuture tailDepth) :
    branchDistanceSign tailDepth alpha eta xi =
      if eta = xi then
        (if alpha = eta.1 then (-1 : ℂ) else 1)
      else 0 := by
  rw [branchDistanceSign, Matrix.diagonal_apply]
  rw [twoStepFutureDistanceChange]
  split <;> simp_all

theorem branchDistanceSign_selfadjoint
    (tailDepth : ℕ) (alpha : Fin 4) :
    (branchDistanceSign tailDepth alpha)ᴴ =
      branchDistanceSign tailDepth alpha := by
  ext eta xi
  by_cases h : eta = xi
  · subst xi
    by_cases halpha : alpha = eta.1 <;>
      simp [branchDistanceSign_apply, halpha]
  · simp [branchDistanceSign_apply, h, Ne.symm h]

theorem branchDistanceSign_square
    (tailDepth : ℕ) (alpha : Fin 4) :
    branchDistanceSign tailDepth alpha *
        branchDistanceSign tailDepth alpha = 1 := by
  rw [branchDistanceSign, Matrix.diagonal_mul_diagonal]
  ext eta xi
  by_cases hdiag : eta = xi
  · subst xi
    rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    rw [twoStepFutureDistanceChange]
    by_cases halpha : alpha = eta.1 <;> simp [halpha]
  · rw [Matrix.diagonal_apply_ne _ hdiag, Matrix.one_apply_ne hdiag]

theorem branchDistanceSign_mul_orientationCylinder
    (tailDepth : ℕ) (alpha mu nu : Fin 4) :
    branchDistanceSign tailDepth alpha *
        orientationCylinderProjector tailDepth mu nu =
      if alpha = mu then
        -orientationCylinderProjector tailDepth mu nu
      else orientationCylinderProjector tailDepth mu nu := by
  rw [branchDistanceSign, orientationCylinderProjector,
    Matrix.diagonal_mul_diagonal]
  split
  next halpha =>
    ext eta xi
    by_cases hdiag : eta = xi
    · subst xi
      rw [Matrix.diagonal_apply_eq]
      by_cases hcyl : eta.1 = mu ∧ eta.2.1 = nu
      · have haeta : alpha = eta.1 := halpha.trans hcyl.1.symm
        simp [orientationCylinderProjector, twoStepFutureDistanceChange, hcyl, haeta]
      · simp [orientationCylinderProjector, hcyl]
    · rw [Matrix.diagonal_apply_ne _ hdiag]
      simp [orientationCylinderProjector, hdiag]
  next halpha =>
    ext eta xi
    by_cases hdiag : eta = xi
    · subst xi
      rw [Matrix.diagonal_apply_eq]
      by_cases hcyl : eta.1 = mu ∧ eta.2.1 = nu
      · have haeta : alpha ≠ eta.1 := by
          intro h
          exact halpha (h.trans hcyl.1)
        simp [orientationCylinderProjector, twoStepFutureDistanceChange,
          hcyl, haeta, halpha]
      · simp [orientationCylinderProjector, hcyl, halpha]
    · rw [Matrix.diagonal_apply_ne _ hdiag]
      simp [orientationCylinderProjector, hdiag, halpha]

theorem branchDistanceSign_commutes_orientationCylinder
    (tailDepth : ℕ) (alpha mu nu : Fin 4) :
    branchDistanceSign tailDepth alpha *
        orientationCylinderProjector tailDepth mu nu =
      orientationCylinderProjector tailDepth mu nu *
        branchDistanceSign tailDepth alpha := by
  simp [branchDistanceSign, orientationCylinderProjector,
    Matrix.diagonal_mul_diagonal, mul_comm]

/-- On the unordered two-orientation sector, the propagation-axis sign is
`-1` on `(mu,nu)` and `+1` on `(nu,mu)`. -/
theorem unorderedOrientation_sign_sandwich
    (tailDepth : ℕ) (mu nu : Fin 4) (hmunu : mu ≠ nu) :
    unorderedOrientationProjector tailDepth mu nu *
        branchDistanceSign tailDepth mu *
        unorderedOrientationProjector tailDepth mu nu =
      -orientationCylinderProjector tailDepth mu nu +
        orientationCylinderProjector tailDepth nu mu := by
  simp only [unorderedOrientationProjector, add_mul, Matrix.mul_add, mul_assoc]
  rw [branchDistanceSign_mul_orientationCylinder tailDepth mu mu nu,
    branchDistanceSign_mul_orientationCylinder tailDepth mu nu mu]
  simp [hmunu, orientationCylinderProjector_idempotent,
    orientationCylinderProjector_orthogonal,
    orientationCylinderProjector_orthogonal_reverse]

/-! ## The common ordered transposition -/

/-- The same ordered transposition produces the Part II adjoints and the
Part III sign reversal.  Neither consequence is assumed from the other. -/
theorem plaquetteDefectAndDistance_reversal
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    (U V : Matrix iota iota ℂ)
    (tailDepth : ℕ) (alpha mu nu : Fin 4) (zeta : Word tailDepth)
    (hmunu : mu ≠ nu) :
    (windowPlaquette U V)ᴴ = windowPlaquette V U ∧
      (actionNonclosureMatrix U V)ᴴ = actionNonclosureMatrix V U ∧
      (forwardDistanceChange alpha (orderedFutureWord tailDepth nu mu zeta) =
          -forwardDistanceChange alpha (orderedFutureWord tailDepth mu nu zeta) ↔
        alpha = mu ∨ alpha = nu) := by
  exact ⟨windowPlaquette_reverse U V,
    (actionNonclosure_reverse U V).symm,
    orderedFutureDistanceChange_reversed_iff tailDepth alpha mu nu zeta hmunu⟩

/-! ## Event localization -/

theorem eventProjector_commutes_orientationCylinder
    (tailDepth : ℕ) (x : TwoStepFuture tailDepth → EventPoint)
    (M : Set EventPoint) (mu nu : Fin 4) :
    eventProjector x M * orientationCylinderProjector tailDepth mu nu =
      orientationCylinderProjector tailDepth mu nu * eventProjector x M := by
  exact eventProjector_commutes_diagonal x M _

theorem eventProjector_commutes_branchDistanceSign
    (tailDepth : ℕ) (x : TwoStepFuture tailDepth → EventPoint)
    (M : Set EventPoint) (alpha : Fin 4) :
    eventProjector x M * branchDistanceSign tailDepth alpha =
      branchDistanceSign tailDepth alpha * eventProjector x M := by
  exact eventProjector_commutes_diagonal x M _

/-- Event localization of one ordered orientation. -/
def localizedOrientationProjector
    (tailDepth : ℕ) (x : TwoStepFuture tailDepth → EventPoint)
    (M : Set EventPoint) (mu nu : Fin 4) :
    Operator (TwoStepFuture tailDepth) :=
  eventProjector x M * orientationCylinderProjector tailDepth mu nu

theorem localizedOrientationProjector_selfadjoint
    (tailDepth : ℕ) (x : TwoStepFuture tailDepth → EventPoint)
    (M : Set EventPoint) (mu nu : Fin 4) :
    (localizedOrientationProjector tailDepth x M mu nu)ᴴ =
      localizedOrientationProjector tailDepth x M mu nu := by
  rw [localizedOrientationProjector, Matrix.conjTranspose_mul,
    eventProjector_selfadjoint, orientationCylinderProjector_selfadjoint]
  exact eventProjector_commutes_orientationCylinder tailDepth x M mu nu |>.symm

theorem localizedOrientationProjector_idempotent
    (tailDepth : ℕ) (x : TwoStepFuture tailDepth → EventPoint)
    (M : Set EventPoint) (mu nu : Fin 4) :
    localizedOrientationProjector tailDepth x M mu nu *
        localizedOrientationProjector tailDepth x M mu nu =
      localizedOrientationProjector tailDepth x M mu nu := by
  unfold localizedOrientationProjector
  let E0 := eventProjector x M
  let P0 := orientationCylinderProjector tailDepth mu nu
  change (E0 * P0) * (E0 * P0) = E0 * P0
  calc
    (E0 * P0) * (E0 * P0) = E0 * (P0 * E0) * P0 := by
      simp [mul_assoc]
    _ = E0 * (E0 * P0) * P0 := by
      rw [show P0 * E0 = E0 * P0 by
        exact (eventProjector_commutes_orientationCylinder
          tailDepth x M mu nu).symm]
    _ = (E0 * E0) * (P0 * P0) := by
      simp [mul_assoc]
    _ = E0 * P0 := by
      rw [eventProjector_idempotent,
        orientationCylinderProjector_idempotent]

theorem localizedOrientationProjector_orthogonal
    (tailDepth : ℕ) (x : TwoStepFuture tailDepth → EventPoint)
    (M : Set EventPoint) (mu nu : Fin 4) (hmunu : mu ≠ nu) :
    localizedOrientationProjector tailDepth x M mu nu *
        localizedOrientationProjector tailDepth x M nu mu = 0 := by
  unfold localizedOrientationProjector
  let E0 := eventProjector x M
  let P0 := orientationCylinderProjector tailDepth mu nu
  let Q0 := orientationCylinderProjector tailDepth nu mu
  change (E0 * P0) * (E0 * Q0) = 0
  calc
    (E0 * P0) * (E0 * Q0) = E0 * (P0 * E0) * Q0 := by
      simp [mul_assoc]
    _ = E0 * (E0 * P0) * Q0 := by
      rw [show P0 * E0 = E0 * P0 by
        exact (eventProjector_commutes_orientationCylinder
          tailDepth x M mu nu).symm]
    _ = (E0 * E0) * (P0 * Q0) := by
      simp [mul_assoc]
    _ = E0 * 0 := by
      rw [eventProjector_idempotent,
        orientationCylinderProjector_orthogonal tailDepth mu nu hmunu]
    _ = 0 := mul_zero E0

theorem branchDistanceSign_localized_first
    (tailDepth : ℕ) (x : TwoStepFuture tailDepth → EventPoint)
    (M : Set EventPoint) (mu nu : Fin 4) :
    branchDistanceSign tailDepth mu *
        localizedOrientationProjector tailDepth x M mu nu =
      -localizedOrientationProjector tailDepth x M mu nu := by
  unfold localizedOrientationProjector
  let E0 := eventProjector x M
  let S0 := branchDistanceSign tailDepth mu
  let P0 := orientationCylinderProjector tailDepth mu nu
  change S0 * (E0 * P0) = -(E0 * P0)
  calc
    S0 * (E0 * P0) = (S0 * E0) * P0 := by simp [mul_assoc]
    _ = (E0 * S0) * P0 := by
      rw [show S0 * E0 = E0 * S0 by
        exact (eventProjector_commutes_branchDistanceSign
          tailDepth x M mu).symm]
    _ = E0 * (S0 * P0) := by simp [mul_assoc]
    _ = E0 * (-P0) := by
      dsimp [S0, P0]
      rw [branchDistanceSign_mul_orientationCylinder]
      simp
    _ = -(E0 * P0) := by simp

theorem branchDistanceSign_localized_reversed
    (tailDepth : ℕ) (x : TwoStepFuture tailDepth → EventPoint)
    (M : Set EventPoint) (mu nu : Fin 4) (hmunu : mu ≠ nu) :
    branchDistanceSign tailDepth mu *
        localizedOrientationProjector tailDepth x M nu mu =
      localizedOrientationProjector tailDepth x M nu mu := by
  unfold localizedOrientationProjector
  let E0 := eventProjector x M
  let S0 := branchDistanceSign tailDepth mu
  let Q0 := orientationCylinderProjector tailDepth nu mu
  change S0 * (E0 * Q0) = E0 * Q0
  calc
    S0 * (E0 * Q0) = (S0 * E0) * Q0 := by simp [mul_assoc]
    _ = (E0 * S0) * Q0 := by
      rw [show S0 * E0 = E0 * S0 by
        exact (eventProjector_commutes_branchDistanceSign
          tailDepth x M mu).symm]
    _ = E0 * (S0 * Q0) := by simp [mul_assoc]
    _ = E0 * Q0 := by
      dsimp [S0, Q0]
      rw [branchDistanceSign_mul_orientationCylinder]
      simp [hmunu]

/-- The event-localized weight of one ordered orientation. -/
def localizedOrientationWeight
    (tailDepth : ℕ) (s : FiniteFutureState (TwoStepFuture tailDepth))
    (x : TwoStepFuture tailDepth → EventPoint) (M : Set EventPoint)
    (mu nu : Fin 4) : ℂ :=
  Matrix.trace
    (s.densityMatrix * localizedOrientationProjector tailDepth x M mu nu)

/-- The event-localized weight of the unordered two-orientation sector. -/
def localizedUnorderedOrientationWeight
    (tailDepth : ℕ) (s : FiniteFutureState (TwoStepFuture tailDepth))
    (x : TwoStepFuture tailDepth → EventPoint) (M : Set EventPoint)
    (mu nu : Fin 4) : ℂ :=
  Matrix.trace
    (s.densityMatrix *
      (localizedOrientationProjector tailDepth x M mu nu +
        localizedOrientationProjector tailDepth x M nu mu))

theorem localizedUnorderedOrientationWeight_add
    (tailDepth : ℕ) (s : FiniteFutureState (TwoStepFuture tailDepth))
    (x : TwoStepFuture tailDepth → EventPoint) (M : Set EventPoint)
    (mu nu : Fin 4) :
    localizedUnorderedOrientationWeight tailDepth s x M mu nu =
      localizedOrientationWeight tailDepth s x M mu nu +
        localizedOrientationWeight tailDepth s x M nu mu := by
  simp [localizedUnorderedOrientationWeight, localizedOrientationWeight,
    Matrix.mul_add, Matrix.trace_add]

/-! ## Class-subscribed orientation pairing -/

/-- Taking the adjoint after the `(i,n)` corner projection is the same as
taking the adjoint first and then applying the reversed `(n,i)` corner
projection.  This is the precise `J ∘ P_(c_mu_nu) = P_(c_nu_mu) ∘ J`
intertwining identity. -/
theorem cornerProjection_orientation_intertwining
    {L R iota : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype iota] [DecidableEq iota]
    (PL : ProjectionResolution L iota) (PR : ProjectionResolution R iota)
    (i : L) (n : R) (X : Operator iota) :
    (act (cornerProjection PL PR i n) X)ᴴ =
      act (cornerProjection PR PL n i) Xᴴ := by
  rw [cornerProjection_apply, cornerProjection_apply]
  exact corner_adjoint_of_projectors
    (PL.proj i) (PR.proj n) X (PL.selfadjoint i) (PR.selfadjoint n)

theorem cornerProjection_orientation_intertwining_reverse
    {L R iota : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype iota] [DecidableEq iota]
    (PL : ProjectionResolution L iota) (PR : ProjectionResolution R iota)
    (i : L) (n : R) (X : Operator iota) :
    (act (cornerProjection PR PL n i) X)ᴴ =
      act (cornerProjection PL PR i n) Xᴴ := by
  exact cornerProjection_orientation_intertwining PR PL n i X

/-- Distinct class-subscribed sector projectors are orthogonal whenever their
derived corner-index sets are disjoint. -/
theorem distinctOrientationClassProjectors_orthogonal
    {L R iota : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype iota] [DecidableEq iota]
    (PL : ProjectionResolution L iota) (PR : ProjectionResolution R iota)
    {Cmunu Cnumu : Finset (L × R)} (h : Disjoint Cmunu Cnumu) :
    sectorProjection PL PR Cmunu * sectorProjection PL PR Cnumu = 0 :=
  sectorProjection_mul_eq_zero_of_disjoint PL PR h

/-- Orientation transposition is an involutive bijection on the complete
structural class signature. -/
theorem TROSignature.transpose_bijective :
    Function.Bijective TROSignature.transpose := by
  constructor
  · intro a b hab
    calc
      a = TROSignature.transpose (TROSignature.transpose a) :=
        (TROSignature.transpose_transpose a).symm
      _ = TROSignature.transpose (TROSignature.transpose b) :=
        congrArg TROSignature.transpose hab
      _ = b := TROSignature.transpose_transpose b
  · intro s
    exact ⟨TROSignature.transpose s, TROSignature.transpose_transpose s⟩

theorem transposeSignatureFinset_card (classes : Finset (List TROBlock)) :
    (classes.image TROSignature.transpose).card = classes.card := by
  rw [Finset.card_image_iff.mpr]
  intro a _ b _ hab
  exact TROSignature.transpose_bijective.1 hab

theorem transposeSignatureFinset_card_twentyFour
    (classes : Finset (List TROBlock)) (hclasses : classes.card = 24) :
    (classes.image TROSignature.transpose).card = 24 := by
  rw [transposeSignatureFinset_card, hclasses]

/-- Any involutive reversal on an arbitrary class-label type is bijective. -/
theorem involutiveOrientationClass_bijective
    {ClassLabel : Type*} (reverse : ClassLabel → ClassLabel)
    (hreverse : ∀ classLabel, reverse (reverse classLabel) = classLabel) :
    Function.Bijective reverse := by
  constructor
  · intro first second h
    calc
      first = reverse (reverse first) := (hreverse first).symm
      _ = reverse (reverse second) := congrArg reverse h
      _ = second := hreverse second
  · intro classLabel
    exact ⟨reverse classLabel, hreverse classLabel⟩

/-- Consequently, reversing every realized class subscript preserves the
number of realized classes; in particular a family of cardinality 24 has a
reversed family of cardinality 24. -/
theorem involutiveOrientationClass_image_card
    {ClassLabel : Type*} [DecidableEq ClassLabel]
    (reverse : ClassLabel → ClassLabel)
    (hreverse : ∀ classLabel, reverse (reverse classLabel) = classLabel)
    (classes : Finset ClassLabel) :
    (classes.image reverse).card = classes.card := by
  rw [Finset.card_image_iff.mpr]
  intro first _ second _ h
  exact (involutiveOrientationClass_bijective reverse hreverse).1 h

theorem involutiveOrientationClass_image_card_twentyFour
    {ClassLabel : Type*} [DecidableEq ClassLabel]
    (reverse : ClassLabel → ClassLabel)
    (hreverse : ∀ classLabel, reverse (reverse classLabel) = classLabel)
    (classes : Finset ClassLabel) (hclasses : classes.card = 24) :
    (classes.image reverse).card = 24 := by
  rw [involutiveOrientationClass_image_card reverse hreverse classes, hclasses]











end
end BoundaryV2
