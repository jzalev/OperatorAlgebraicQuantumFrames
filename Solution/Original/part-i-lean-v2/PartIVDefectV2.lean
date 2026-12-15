module
public import PartIIIV2
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.Noetherian.Basic
@[expose] public section

/-!
# Part IV · The defect bimodule and its orthogonal sectors

This file separates two logically different kinds of statement in Part IV.

* The ternary hull, its left/right multiplication spaces, corner calculus,
  orientation reversal, the three-dimensional Pauli complement, and invariance
  of the Hilbert--Schmidt pairing are derived here.
* The identity-window case is retained as the vacuum.  On the derived
  three-dimensional carrier, the characteristic equation is cubic and has
  exactly three complex roots counted with algebraic multiplicity.  Repeated
  roots, including three zero roots, are not excluded.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix

abbrev BoundaryMatrix := Operator (Fin 4)
abbrev BoundaryDefect := Superoperator (Fin 4)

/-! ## IV.1(i) · The smallest ternary-closed defect space -/

/-- The images of all supplied plaquette defects. -/
def defectImages {κ : Type*} (D : κ → BoundaryDefect) : Set BoundaryMatrix :=
  {Y | ∃ a X, Y = act (D a) X}

/-- The complex span of all plaquette-defect images. -/
def defectSeed {κ : Type*} (D : κ → BoundaryDefect) : Submodule ℂ BoundaryMatrix :=
  Submodule.span ℂ (defectImages D)

/-- Closure under the ternary product `X Yᴴ Z`. -/
def IsTernaryClosed (E : Submodule ℂ BoundaryMatrix) : Prop :=
  ∀ ⦃X Y Z : BoundaryMatrix⦄, X ∈ E → Y ∈ E → Z ∈ E → X * Yᴴ * Z ∈ E

/-- All ternary-closed subspaces containing `S`. -/
def ternaryCandidates (S : Submodule ℂ BoundaryMatrix) :
    Set (Submodule ℂ BoundaryMatrix) :=
  {E | S ≤ E ∧ IsTernaryClosed E}

/-- The intersection definition of the complete defect bimodule.  In finite
dimension it agrees with the stabilized iteration in the challenge, but this
definition supplies the required least object directly. -/
def ternaryHull (S : Submodule ℂ BoundaryMatrix) : Submodule ℂ BoundaryMatrix :=
  sInf (ternaryCandidates S)

theorem le_ternaryHull (S : Submodule ℂ BoundaryMatrix) : S ≤ ternaryHull S := by
  apply le_sInf
  intro E hE
  exact hE.1

theorem ternaryHull_closed (S : Submodule ℂ BoundaryMatrix) :
    IsTernaryClosed (ternaryHull S) := by
  intro X Y Z hX hY hZ
  rw [ternaryHull, Submodule.mem_sInf] at hX hY hZ ⊢
  intro E hE
  exact hE.2 (hX E hE) (hY E hE) (hZ E hE)

theorem ternaryHull_minimal (S E : Submodule ℂ BoundaryMatrix)
    (hSE : S ≤ E) (hE : IsTernaryClosed E) : ternaryHull S ≤ E := by
  exact sInf_le ⟨hSE, hE⟩

theorem ternaryHull_eq_self {E : Submodule ℂ BoundaryMatrix}
    (hE : IsTernaryClosed E) : ternaryHull E = E := by
  apply le_antisymm
  · exact ternaryHull_minimal E E le_rfl hE
  · exact le_ternaryHull E

theorem boundaryMatrix_finrank : Module.finrank ℂ BoundaryMatrix = 16 := by
  simp [BoundaryMatrix, Operator, Module.finrank_matrix]

/-- The new ternary products formed at one closure step. -/
def ternaryProducts (E : Submodule ℂ BoundaryMatrix) : Set BoundaryMatrix :=
  {W | ∃ X ∈ E, ∃ Y ∈ E, ∃ Z ∈ E, W = X * Yᴴ * Z}

/-- One step of the iterative construction written in Part IV.1(i). -/
def ternaryStep (E : Submodule ℂ BoundaryMatrix) : Submodule ℂ BoundaryMatrix :=
  E ⊔ Submodule.span ℂ (ternaryProducts E)

def ternaryIterate (S : Submodule ℂ BoundaryMatrix) (r : ℕ) :
    Submodule ℂ BoundaryMatrix :=
  (ternaryStep^[r]) S

theorem le_ternaryStep (E : Submodule ℂ BoundaryMatrix) : E ≤ ternaryStep E := by
  exact le_sup_left

theorem ternaryIterate_succ (S : Submodule ℂ BoundaryMatrix) (r : ℕ) :
    ternaryIterate S (r + 1) = ternaryStep (ternaryIterate S r) := by
  simp [ternaryIterate, Function.iterate_succ_apply']

theorem ternaryIterate_monotone (S : Submodule ℂ BoundaryMatrix) :
    Monotone (ternaryIterate S) := by
  apply monotone_nat_of_le_succ
  intro r
  rw [ternaryIterate_succ]
  exact le_ternaryStep _

def ternaryChain (S : Submodule ℂ BoundaryMatrix) :
    ℕ →o Submodule ℂ BoundaryMatrix where
  toFun := ternaryIterate S
  monotone' := ternaryIterate_monotone S

/-- The displayed increasing sequence stabilizes because the boundary matrix
space is finite-dimensional. -/
theorem ternaryIterate_stabilizes (S : Submodule ℂ BoundaryMatrix) :
    ∃ r, ∀ m, r ≤ m → ternaryIterate S r = ternaryIterate S m := by
  exact (monotone_stabilizes_iff_noetherian.mpr inferInstance) (ternaryChain S)

theorem ternaryClosed_of_step_eq (E : Submodule ℂ BoundaryMatrix)
    (hstep : ternaryStep E = E) : IsTernaryClosed E := by
  intro X Y Z hX hY hZ
  have hgen : X * Yᴴ * Z ∈ Submodule.span ℂ (ternaryProducts E) := by
    apply Submodule.subset_span
    exact ⟨X, hX, Y, hY, Z, hZ, rfl⟩
  have hmem : X * Yᴴ * Z ∈ ternaryStep E :=
    (show Submodule.span ℂ (ternaryProducts E) ≤ ternaryStep E from le_sup_right) hgen
  rwa [hstep] at hmem

theorem ternaryStep_le_of_closed {A E : Submodule ℂ BoundaryMatrix}
    (hAE : A ≤ E) (hclosed : IsTernaryClosed E) : ternaryStep A ≤ E := by
  rw [ternaryStep, sup_le_iff]
  constructor
  · exact hAE
  · rw [Submodule.span_le]
    rintro W ⟨X, hX, Y, hY, Z, hZ, rfl⟩
    exact hclosed (hAE hX) (hAE hY) (hAE hZ)

theorem ternaryIterate_le_of_closed (S E : Submodule ℂ BoundaryMatrix)
    (hSE : S ≤ E) (hclosed : IsTernaryClosed E) (r : ℕ) :
    ternaryIterate S r ≤ E := by
  induction r with
  | zero => simpa [ternaryIterate] using hSE
  | succ r ih =>
      rw [ternaryIterate_succ]
      exact ternaryStep_le_of_closed ih hclosed

/-- At every stabilization index, the iterative definition equals the
intersection definition of the smallest ternary-closed defect space. -/
theorem ternaryIterate_eq_hull_of_stable (S : Submodule ℂ BoundaryMatrix) (r : ℕ)
    (hstable : ternaryIterate S (r + 1) = ternaryIterate S r) :
    ternaryIterate S r = ternaryHull S := by
  have hstep : ternaryStep (ternaryIterate S r) = ternaryIterate S r := by
    rw [← ternaryIterate_succ]
    exact hstable
  have hclosed : IsTernaryClosed (ternaryIterate S r) :=
    ternaryClosed_of_step_eq _ hstep
  apply le_antisymm
  · exact ternaryIterate_le_of_closed S (ternaryHull S) (le_ternaryHull S)
      (ternaryHull_closed S) r
  · apply ternaryHull_minimal
    · exact (ternaryIterate_monotone S) (Nat.zero_le r)
    · exact hclosed

/-! ## IV.1(ii) · Left and right multiplication spaces -/

def leftProducts (E : Submodule ℂ BoundaryMatrix) : Set BoundaryMatrix :=
  {A | ∃ X ∈ E, ∃ Y ∈ E, A = X * Yᴴ}

def rightProducts (E : Submodule ℂ BoundaryMatrix) : Set BoundaryMatrix :=
  {A | ∃ X ∈ E, ∃ Y ∈ E, A = Xᴴ * Y}

def leftAlgebraSpace (E : Submodule ℂ BoundaryMatrix) : Submodule ℂ BoundaryMatrix :=
  Submodule.span ℂ (leftProducts E)

def rightAlgebraSpace (E : Submodule ℂ BoundaryMatrix) : Submodule ℂ BoundaryMatrix :=
  Submodule.span ℂ (rightProducts E)

theorem leftAlgebraSpace_star_closed (E : Submodule ℂ BoundaryMatrix)
    {A : BoundaryMatrix} (hA : A ∈ leftAlgebraSpace E) : Aᴴ ∈ leftAlgebraSpace E := by
  refine Submodule.span_induction (p := fun A _ => Aᴴ ∈ leftAlgebraSpace E) ?_ ?_ ?_ ?_ hA
  · intro A hgen
    rcases hgen with ⟨X, hX, Y, hY, rfl⟩
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact Submodule.subset_span ⟨Y, hY, X, hX, rfl⟩
  · simp
  · intro A B _ _ hA' hB'
    rw [Matrix.conjTranspose_add]
    exact (leftAlgebraSpace E).add_mem hA' hB'
  · intro a A _ hA'
    rw [Matrix.conjTranspose_smul]
    exact (leftAlgebraSpace E).smul_mem (star a) hA'

private theorem left_generator_mul_mem (E : Submodule ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed E) {X Y : BoundaryMatrix} (hX : X ∈ E) (hY : Y ∈ E)
    {B : BoundaryMatrix} (hB : B ∈ leftAlgebraSpace E) :
    (X * Yᴴ) * B ∈ leftAlgebraSpace E := by
  refine Submodule.span_induction (p := fun B _ => (X * Yᴴ) * B ∈ leftAlgebraSpace E)
    ?_ ?_ ?_ ?_ hB
  · intro B hgen
    rcases hgen with ⟨Z, hZ, W, hW, rfl⟩
    have hXYZ : X * Yᴴ * Z ∈ E := hclosed hX hY hZ
    rw [leftAlgebraSpace]
    apply Submodule.subset_span
    exact ⟨X * Yᴴ * Z, hXYZ, W, hW, by simp only [mul_assoc]⟩
  · simp
  · intro A B _ _ hA hB
    rw [Matrix.mul_add]
    exact (leftAlgebraSpace E).add_mem hA hB
  · intro a A _ hA
    rw [Matrix.mul_smul]
    exact (leftAlgebraSpace E).smul_mem a hA

theorem leftAlgebraSpace_mul_closed (E : Submodule ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed E) {A B : BoundaryMatrix}
    (hA : A ∈ leftAlgebraSpace E) (hB : B ∈ leftAlgebraSpace E) :
    A * B ∈ leftAlgebraSpace E := by
  refine Submodule.span_induction (p := fun A _ => A * B ∈ leftAlgebraSpace E)
    ?_ ?_ ?_ ?_ hA
  · intro A hgen
    rcases hgen with ⟨X, hX, Y, hY, rfl⟩
    exact left_generator_mul_mem E hclosed hX hY hB
  · simp
  · intro A C _ _ hA' hC'
    rw [Matrix.add_mul]
    exact (leftAlgebraSpace E).add_mem hA' hC'
  · intro a A _ hA'
    rw [Matrix.smul_mul]
    exact (leftAlgebraSpace E).smul_mem a hA'

theorem leftAlgebraSpace_smul_defect (E : Submodule ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed E) {A X : BoundaryMatrix}
    (hA : A ∈ leftAlgebraSpace E) (hX : X ∈ E) : A * X ∈ E := by
  refine Submodule.span_induction (p := fun A _ => A * X ∈ E) ?_ ?_ ?_ ?_ hA
  · intro A hgen
    rcases hgen with ⟨Y, hY, Z, hZ, rfl⟩
    exact hclosed hY hZ hX
  · simp
  · intro A B _ _ hA' hB'
    rw [Matrix.add_mul]
    exact E.add_mem hA' hB'
  · intro a A _ hA'
    rw [Matrix.smul_mul]
    exact E.smul_mem a hA'

theorem rightAlgebraSpace_star_closed (E : Submodule ℂ BoundaryMatrix)
    {A : BoundaryMatrix} (hA : A ∈ rightAlgebraSpace E) : Aᴴ ∈ rightAlgebraSpace E := by
  refine Submodule.span_induction (p := fun A _ => Aᴴ ∈ rightAlgebraSpace E) ?_ ?_ ?_ ?_ hA
  · intro A hgen
    rcases hgen with ⟨X, hX, Y, hY, rfl⟩
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    exact Submodule.subset_span ⟨Y, hY, X, hX, rfl⟩
  · simp
  · intro A B _ _ hA' hB'
    rw [Matrix.conjTranspose_add]
    exact (rightAlgebraSpace E).add_mem hA' hB'
  · intro a A _ hA'
    rw [Matrix.conjTranspose_smul]
    exact (rightAlgebraSpace E).smul_mem (star a) hA'

private theorem right_generator_mul_mem (E : Submodule ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed E) {X Y : BoundaryMatrix} (hX : X ∈ E) (hY : Y ∈ E)
    {B : BoundaryMatrix} (hB : B ∈ rightAlgebraSpace E) :
    (Xᴴ * Y) * B ∈ rightAlgebraSpace E := by
  refine Submodule.span_induction (p := fun B _ => (Xᴴ * Y) * B ∈ rightAlgebraSpace E)
    ?_ ?_ ?_ ?_ hB
  · intro B hgen
    rcases hgen with ⟨Z, hZ, W, hW, rfl⟩
    have hYZW : Y * Zᴴ * W ∈ E := hclosed hY hZ hW
    rw [rightAlgebraSpace]
    apply Submodule.subset_span
    exact ⟨X, hX, Y * Zᴴ * W, hYZW, by simp only [mul_assoc]⟩
  · simp
  · intro A B _ _ hA hB
    rw [Matrix.mul_add]
    exact (rightAlgebraSpace E).add_mem hA hB
  · intro a A _ hA
    rw [Matrix.mul_smul]
    exact (rightAlgebraSpace E).smul_mem a hA

theorem rightAlgebraSpace_mul_closed (E : Submodule ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed E) {A B : BoundaryMatrix}
    (hA : A ∈ rightAlgebraSpace E) (hB : B ∈ rightAlgebraSpace E) :
    A * B ∈ rightAlgebraSpace E := by
  refine Submodule.span_induction (p := fun A _ => A * B ∈ rightAlgebraSpace E)
    ?_ ?_ ?_ ?_ hA
  · intro A hgen
    rcases hgen with ⟨X, hX, Y, hY, rfl⟩
    exact right_generator_mul_mem E hclosed hX hY hB
  · simp
  · intro A C _ _ hA' hC'
    rw [Matrix.add_mul]
    exact (rightAlgebraSpace E).add_mem hA' hC'
  · intro a A _ hA'
    rw [Matrix.smul_mul]
    exact (rightAlgebraSpace E).smul_mem a hA'

theorem defect_smul_rightAlgebraSpace (E : Submodule ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed E) {X B : BoundaryMatrix}
    (hX : X ∈ E) (hB : B ∈ rightAlgebraSpace E) : X * B ∈ E := by
  refine Submodule.span_induction (p := fun B _ => X * B ∈ E) ?_ ?_ ?_ ?_ hB
  · intro B hgen
    rcases hgen with ⟨Y, hY, Z, hZ, rfl⟩
    simpa only [mul_assoc] using hclosed hX hY hZ
  · simp
  · intro A B _ _ hA' hB'
    rw [Matrix.mul_add]
    exact E.add_mem hA' hB'
  · intro a A _ hA'
    rw [Matrix.mul_smul]
    exact E.smul_mem a hA'

theorem derived_bimodule_relation (E : Submodule ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed E) {A X B : BoundaryMatrix}
    (hA : A ∈ leftAlgebraSpace E) (hX : X ∈ E)
    (hB : B ∈ rightAlgebraSpace E) : A * X * B ∈ E := by
  exact defect_smul_rightAlgebraSpace E hclosed (leftAlgebraSpace_smul_defect E hclosed hA hX) hB

/-- The Part-IV defect bimodule constructed from the supplied plaquette
defects, rather than postulated as extra data. -/
def completeDefectBimodule {κ : Type*} (D : κ → BoundaryDefect) :
    Submodule ℂ BoundaryMatrix :=
  ternaryHull (defectSeed D)

theorem defectSeed_le_completeDefectBimodule {κ : Type*} (D : κ → BoundaryDefect) :
    defectSeed D ≤ completeDefectBimodule D :=
  le_ternaryHull _

theorem completeDefectBimodule_closed {κ : Type*} (D : κ → BoundaryDefect) :
    IsTernaryClosed (completeDefectBimodule D) :=
  ternaryHull_closed _

theorem completeDefect_left_mul_closed {κ : Type*} (D : κ → BoundaryDefect)
    {A B : BoundaryMatrix}
    (hA : A ∈ leftAlgebraSpace (completeDefectBimodule D))
    (hB : B ∈ leftAlgebraSpace (completeDefectBimodule D)) :
    A * B ∈ leftAlgebraSpace (completeDefectBimodule D) :=
  leftAlgebraSpace_mul_closed _ (completeDefectBimodule_closed D) hA hB

theorem completeDefect_right_mul_closed {κ : Type*} (D : κ → BoundaryDefect)
    {A B : BoundaryMatrix}
    (hA : A ∈ rightAlgebraSpace (completeDefectBimodule D))
    (hB : B ∈ rightAlgebraSpace (completeDefectBimodule D)) :
    A * B ∈ rightAlgebraSpace (completeDefectBimodule D) :=
  rightAlgebraSpace_mul_closed _ (completeDefectBimodule_closed D) hA hB

theorem completeDefect_bimodule_relation {κ : Type*} (D : κ → BoundaryDefect)
    {A X B : BoundaryMatrix}
    (hA : A ∈ leftAlgebraSpace (completeDefectBimodule D))
    (hX : X ∈ completeDefectBimodule D)
    (hB : B ∈ rightAlgebraSpace (completeDefectBimodule D)) :
    A * X * B ∈ completeDefectBimodule D :=
  derived_bimodule_relation _ (completeDefectBimodule_closed D) hA hX hB

/-! ## IV.1(iii) · Orthogonal corner calculus -/

/-- Algebraic data supplied by a finite orthogonal projector resolution.  The
challenge obtains these projectors as the minimal central projectors of a
finite-dimensional C-star algebra; all subsequent corner identities use only
the four displayed properties recorded here. -/
structure ProjectionResolution (κ ι : Type*) [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] where
  proj : κ → Operator ι
  support : Operator ι
  selfadjoint : ∀ a, (proj a)ᴴ = proj a
  orthogonal : ∀ a b, proj a * proj b = if a = b then proj a else 0
  sum_eq : ∑ a, proj a = support

def cornerProjection {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (i : L) (n : R) : Superoperator ι :=
  twoSided (PL.proj i) (PR.proj n)

theorem cornerProjection_apply {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (i : L) (n : R) (X : Operator ι) :
    act (cornerProjection PL PR i n) X = PL.proj i * X * PR.proj n := by
  exact act_twoSided _ _ _

theorem cornerProjection_selfadjoint {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (i : L) (n : R) :
    (cornerProjection PL PR i n)ᴴ = cornerProjection PL PR i n := by
  simp only [cornerProjection, twoSided_adjoint, PL.selfadjoint, PR.selfadjoint]

theorem cornerProjection_product {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (i i' : L) (n n' : R) :
    cornerProjection PL PR i n * cornerProjection PL PR i' n' =
      if i = i' ∧ n = n' then cornerProjection PL PR i n else 0 := by
  simp only [cornerProjection, twoSided_mul, PL.orthogonal, PR.orthogonal]
  by_cases hi : i = i'
  · subst i'
    by_cases hn : n = n'
    · subst n'
      simp
    · have hrev : n' ≠ n := Ne.symm hn
      simp [hn, hrev, twoSided]
  · simp [hi, twoSided]

theorem cornerProjection_product_pair {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (p q : L × R) :
    cornerProjection PL PR p.1 p.2 * cornerProjection PL PR q.1 q.2 =
      if p = q then cornerProjection PL PR p.1 p.2 else 0 := by
  rcases p with ⟨i, n⟩
  rcases q with ⟨i', n'⟩
  simpa [Prod.ext_iff] using cornerProjection_product PL PR i i' n n'

theorem cornerProjection_sum {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι) :
    (∑ i, ∑ n, cornerProjection PL PR i n) =
      twoSided PL.support PR.support := by
  rw [← PL.sum_eq, ← PR.sum_eq]
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [cornerProjection, twoSided, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
    Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem cornerProjection_resolution {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (X : Operator ι) (hL : PL.support * X = X) (hR : X * PR.support = X) :
    act (∑ i, ∑ n, cornerProjection PL PR i n) X = X := by
  rw [cornerProjection_sum, act_twoSided, hL, hR]

theorem corner_decomposition {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (X : Operator ι) (hL : PL.support * X = X) (hR : X * PR.support = X) :
    X = ∑ i, ∑ n, PL.proj i * X * PR.proj n := by
  calc
    X = PL.support * X * PR.support := by rw [hL, hR]
    _ = (∑ i, PL.proj i) * X * (∑ n, PR.proj n) := by rw [PL.sum_eq, PR.sum_eq]
    _ = ∑ i, ∑ n, PL.proj i * X * PR.proj n := by
      simp only [Matrix.sum_mul, Matrix.mul_sum, mul_assoc]
      rw [Finset.sum_comm]

/-- The sum of the elementary corner projectors indexed by one proposed
sector.  Connected components in IV.2(i) supply particular finite sets `C`. -/
def sectorProjection {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (C : Finset (L × R)) : Superoperator ι :=
  ∑ p ∈ C, cornerProjection PL PR p.1 p.2

theorem sectorProjection_selfadjoint {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (C : Finset (L × R)) :
    (sectorProjection PL PR C)ᴴ = sectorProjection PL PR C := by
  unfold sectorProjection
  rw [Matrix.conjTranspose_sum]
  apply Finset.sum_congr rfl
  intro p hp
  exact cornerProjection_selfadjoint PL PR p.1 p.2

theorem sectorProjection_idempotent {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    (C : Finset (L × R)) :
    sectorProjection PL PR C * sectorProjection PL PR C =
      sectorProjection PL PR C := by
  simp only [sectorProjection, Finset.sum_mul, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_eq_single p]
  · simp [cornerProjection_product_pair]
  · intro q hq hqp
    rw [cornerProjection_product_pair]
    simp [Ne.symm hqp]
  · exact fun hpnot => (hpnot hp).elim

theorem sectorProjection_mul_eq_zero_of_disjoint
    {L R ι : Type*} [Fintype L] [DecidableEq L]
    [Fintype R] [DecidableEq R] [Fintype ι] [DecidableEq ι]
    (PL : ProjectionResolution L ι) (PR : ProjectionResolution R ι)
    {C D : Finset (L × R)} (hCD : Disjoint C D) :
    sectorProjection PL PR C * sectorProjection PL PR D = 0 := by
  simp only [sectorProjection, Finset.sum_mul, Matrix.mul_sum]
  apply Finset.sum_eq_zero
  intro p hp
  apply Finset.sum_eq_zero
  intro q hq
  rw [cornerProjection_product_pair]
  split_ifs with hpq
  · subst q
    exact (Finset.disjoint_left.mp hCD hp hq).elim
  · rfl

/-! ## IV.2(ii) · Orientation reversal -/

theorem corner_adjoint {ι : Type*} [Fintype ι]
    (PL PR X : Operator ι) :
    (PL * X * PR)ᴴ = PRᴴ * Xᴴ * PLᴴ := by
  simp only [Matrix.conjTranspose_mul, mul_assoc]

theorem corner_adjoint_of_projectors {ι : Type*} [Fintype ι]
    (PL PR X : Operator ι) (hL : PLᴴ = PL) (hR : PRᴴ = PR) :
    (PL * X * PR)ᴴ = PR * Xᴴ * PL := by
  simp only [corner_adjoint, hL, hR]

theorem adjoint_involution {ι : Type*} (X : Operator ι) : Xᴴᴴ = X := by
  exact Matrix.conjTranspose_conjTranspose X

theorem hilbertSchmidtPair_adjoint {ι : Type*} [Fintype ι]
    (X Y : Operator ι) :
    Matrix.trace ((Xᴴ)ᴴ * Yᴴ) = Matrix.trace (Yᴴ * X) := by
  rw [Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm]

/-! ## IV.2(iv) · The three-dimensional Pauli carrier -/

/-- `σₓ, σᵧ, σ_z`, indexed without introducing a generation unitary. -/
def spatialPauli (g : Fin 3) : Operator (Fin 2) := pauli g.succ

theorem spatialPauli_linearIndependent : LinearIndependent ℂ spatialPauli := by
  exact pauli_linearIndependent.comp Fin.succ (Fin.succ_injective 3)

def spatialPauliSpace : Submodule ℂ (Operator (Fin 2)) :=
  Submodule.span ℂ (Set.range spatialPauli)

theorem spatialPauliSpace_finrank : Module.finrank ℂ spatialPauliSpace = 3 := by
  change Module.finrank ℂ (Submodule.span ℂ (Set.range spatialPauli)) = 3
  exact finrank_span_eq_card spatialPauli_linearIndependent

theorem temporal_spatial_pauli_orthogonal (g : Fin 3) :
    Matrix.trace ((pauli 0)ᴴ * spatialPauli g) = 0 := by
  rw [spatialPauli, pauli_trace_inner]
  have h : (0 : Fin 4) ≠ g.succ := Ne.symm (Fin.succ_ne_zero g)
  simp [h]

/-- Hilbert--Schmidt pairing with the already-derived temporal line. -/
def temporalPauliFunctional : Operator (Fin 2) →ₗ[ℂ] ℂ where
  toFun X := Matrix.trace ((pauli 0)ᴴ * X)
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add]
  map_smul' a X := by
    rw [Matrix.mul_smul, Matrix.trace_smul]
    rfl

def temporalPauliOrthogonal : Submodule ℂ (Operator (Fin 2)) :=
  LinearMap.ker temporalPauliFunctional

theorem temporalPauliFunctional_surjective : Function.Surjective temporalPauliFunctional := by
  intro z
  refine ⟨(z / 2) • pauli 0, ?_⟩
  simp only [temporalPauliFunctional, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.mul_smul, Matrix.trace_smul, pauli_trace_inner, ↓reduceIte, smul_eq_mul]
  ring

theorem spatialPauliSpace_le_temporalOrthogonal :
    spatialPauliSpace ≤ temporalPauliOrthogonal := by
  rw [spatialPauliSpace, Submodule.span_le]
  rintro X ⟨g, rfl⟩
  change temporalPauliFunctional (spatialPauli g) = 0
  exact temporal_spatial_pauli_orthogonal g

theorem temporalPauliOrthogonal_finrank :
    Module.finrank ℂ temporalPauliOrthogonal = 3 := by
  have hrange : LinearMap.range temporalPauliFunctional = ⊤ :=
    LinearMap.range_eq_top.mpr temporalPauliFunctional_surjective
  have hdim := LinearMap.finrank_range_add_finrank_ker temporalPauliFunctional
  rw [hrange] at hdim
  change Module.finrank ℂ temporalPauliFunctional.ker = 3
  simp [Operator, Module.finrank_matrix] at hdim
  have hdim' : 1 + Module.finrank ℂ temporalPauliFunctional.ker = 1 + 3 := by
    simpa using hdim
  exact Nat.add_left_cancel hdim'

/-- The spatial Pauli span is exactly the Hilbert--Schmidt orthogonal complement
of the rooted temporal Pauli line. -/
theorem spatialPauliSpace_eq_temporalOrthogonal :
    spatialPauliSpace = temporalPauliOrthogonal := by
  apply Submodule.eq_of_le_of_finrank_eq spatialPauliSpace_le_temporalOrthogonal
  rw [spatialPauliSpace_finrank, temporalPauliOrthogonal_finrank]

/-! ## IV.2(v) · Two-sided unitary symmetry -/

def hilbertSchmidtPair {ι : Type*} [Fintype ι]
    (X Y : Operator ι) : ℂ := Matrix.trace (Xᴴ * Y)

def twoSidedUnitaryAction {ι : Type*} [Fintype ι]
    (Gleft Gright X : Operator ι) : Operator ι := Gleft * X * Grightᴴ

theorem hilbertSchmidtPair_twoSided_unitary {ι : Type*} [Fintype ι]
    [DecidableEq ι] (Gleft Gright X Y : Operator ι)
    (hGleft : Gleftᴴ * Gleft = 1) (hGright : Grightᴴ * Gright = 1) :
    hilbertSchmidtPair (twoSidedUnitaryAction Gleft Gright X)
      (twoSidedUnitaryAction Gleft Gright Y) = hilbertSchmidtPair X Y := by
  have hinside :
      (Gleft * X * Grightᴴ)ᴴ * (Gleft * Y * Grightᴴ) =
        Gright * Xᴴ * Y * Grightᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
    calc
      Gright * (Xᴴ * Gleftᴴ) * (Gleft * Y * Grightᴴ) =
          Gright * Xᴴ * (Gleftᴴ * Gleft) * Y * Grightᴴ := by noncomm_ring
      _ = Gright * Xᴴ * Y * Grightᴴ := by rw [hGleft]; noncomm_ring
  rw [hilbertSchmidtPair, hilbertSchmidtPair, twoSidedUnitaryAction,
    twoSidedUnitaryAction, hinside]
  calc
    Matrix.trace (Gright * Xᴴ * Y * Grightᴴ) =
        Matrix.trace (Grightᴴ * (Gright * Xᴴ * Y)) := by
      rw [Matrix.trace_mul_comm]
    _ = Matrix.trace (Xᴴ * Y) := by
      congr 1
      calc
        Grightᴴ * (Gright * Xᴴ * Y) = (Grightᴴ * Gright) * Xᴴ * Y := by
          noncomm_ring
        _ = Xᴴ * Y := by rw [hGright, one_mul]

theorem common_phase_action_is_trivial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ℂ) (hz : star z * z = 1) (X : Operator ι) :
    (z • (1 : Operator ι)) * X * (z • (1 : Operator ι))ᴴ = X := by
  ext a b
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, mul_one, Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, hz, one_mul]

/-! ## Vacuum and root-multiplicity audit -/

def zeroDefect (_ : Fin 1) : BoundaryDefect := 0

/-- The zero family is not merely an abstract choice: it is realized by the
identity windows already admitted by the stationary Part-II construction. -/
def identityWindowDefect (_ : Fin 1) : BoundaryDefect :=
  actionNonclosureMatrix (1 : BoundaryMatrix) 1

theorem identity_window_nonclosure_zero :
    actionNonclosureMatrix (1 : BoundaryMatrix) 1 = 0 := by
  simp [actionNonclosureMatrix, actionPlaquetteMatrix, matrixPlaquette,
    barredUnitary, twoSided]

theorem identityWindowDefect_eq_zeroDefect : identityWindowDefect = zeroDefect := by
  funext a
  exact identity_window_nonclosure_zero

theorem zeroDefectSeed_eq_bot : defectSeed zeroDefect = ⊥ := by
  apply le_antisymm
  · rw [defectSeed, Submodule.span_le]
    intro X hX
    rcases hX with ⟨a, Y, rfl⟩
    apply Matrix.ext
    intro i j
    simp [zeroDefect, act]
  · exact bot_le

theorem ternaryHull_bot : ternaryHull (⊥ : Submodule ℂ BoundaryMatrix) = ⊥ := by
  apply le_antisymm
  · apply ternaryHull_minimal
    · exact le_rfl
    · intro X Y Z hX hY hZ
      simp only [Submodule.mem_bot] at hX hY hZ ⊢
      subst X
      subst Y
      subst Z
      simp
  · exact bot_le

theorem zeroDefectHull_eq_bot : ternaryHull (defectSeed zeroDefect) = ⊥ := by
  rw [zeroDefectSeed_eq_bot, ternaryHull_bot]

theorem identityWindowDefectHull_eq_bot :
    ternaryHull (defectSeed identityWindowDefect) = ⊥ := by
  rw [identityWindowDefect_eq_zeroDefect, zeroDefectHull_eq_bot]

/-- A vacuum defect family is one whose complete ternary defect bimodule is
zero. -/
def IsVacuumDefect {κ : Type*} (D : κ → BoundaryDefect) : Prop :=
  completeDefectBimodule D = ⊥

theorem identityWindowDefect_is_vacuum : IsVacuumDefect identityWindowDefect := by
  exact identityWindowDefectHull_eq_bot

/-- Every linear spectral problem on the derived carrier has a cubic
characteristic equation. -/
theorem three_dimensional_characteristic_degree (A : Operator (Fin 3)) :
    A.charpoly.natDegree = 3 := by
  simp

/-- Over the complex numbers, the cubic characteristic equation has exactly
three roots counted with algebraic multiplicity.  No distinctness premise is
used. -/
theorem three_dimensional_characteristic_root_count (A : Operator (Fin 3)) :
    A.charpoly.roots.card = 3 := by
  rw [IsAlgClosed.card_roots_eq_natDegree]
  exact three_dimensional_characteristic_degree A

/-- The cubic characteristic polynomial is the product of its three linear
root factors, with repeated factors retained by the root multiset. -/
theorem three_dimensional_characteristic_factorization (A : Operator (Fin 3)) :
    (A.charpoly.roots.map fun z => Polynomial.X - Polynomial.C z).prod =
      A.charpoly := by
  apply Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq A.charpoly_monic
  rw [three_dimensional_characteristic_root_count,
    three_dimensional_characteristic_degree]

/-- The completely degenerate zero spectral problem has three zero roots.
This is the formal pattern needed for a three-generation massless sector. -/
theorem zero_three_dimensional_characteristic_roots :
    (Matrix.charpoly (0 : Operator (Fin 3))).roots =
      3 • ({0} : Multiset ℂ) := by
  rw [Matrix.charpoly_zero]
  exact Polynomial.roots_X_pow 3

end
end BoundaryV2
