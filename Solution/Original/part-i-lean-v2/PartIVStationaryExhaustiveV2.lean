module
public import PartIVExhaustiveV2
public import Mathlib.LinearAlgebra.SesquilinearForm.Orthogonal
public import Mathlib.Analysis.Normed.Operator.ContinuousAlgEquiv
public import Mathlib.RingTheory.SimpleRing.Matrix
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.Algebra.Central.Matrix
public import Mathlib.FieldTheory.IsAlgClosed.Basic
@[expose] public section

/-!
# Part IV · universal stationary defect classification

For an arbitrary unitary stationary parent, this file identifies the defect
seed with the Hilbert--Schmidt orthogonal complement of the common plaquette
commutant and proves that its ternary completion has exactly the three forms
required by IV.1(v): zero, a nontrivial two-block off-diagonal pair, or all of
`M₄(ℂ)`.  The projection in the middle case is derived from the inner
unitary grading; it is not supplied as a hypothesis.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder Pointwise
open scoped Matrix.Norms.L2Operator

def hilbertSchmidtSesq :
    BoundaryMatrix →ₛₗ[starRingEnd ℂ] BoundaryMatrix →ₗ[ℂ] ℂ where
  toFun X :=
    { toFun := fun Y => hilbertSchmidtPair X Y
      map_add' := by
        intro Y Z
        simp [hilbertSchmidtPair, Matrix.mul_add, Matrix.trace_add]
      map_smul' := by
        intro c Y
        simp [hilbertSchmidtPair, Matrix.trace_smul] }
  map_add' := by
    intro X Y
    ext Z
    simp [hilbertSchmidtPair, Matrix.add_mul, Matrix.trace_add]
  map_smul' := by
    intro c X
    ext Y
    simp [hilbertSchmidtPair, Matrix.trace_smul]

def boundaryVecLinear :
    BoundaryMatrix →ₗ[ℂ] ((Fin 4 × Fin 4) → ℂ) where
  toFun := Matrix.vec
  map_add' := Matrix.vec_add
  map_smul' := Matrix.vec_smul

def boundaryVecLinearEquiv :
    BoundaryMatrix ≃ₗ[ℂ] ((Fin 4 × Fin 4) → ℂ) :=
  LinearEquiv.ofBijective boundaryVecLinear Matrix.vec_bijective

def boundaryHSLinearEquiv :
    BoundaryMatrix ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 4 × Fin 4) :=
  boundaryVecLinearEquiv.trans
    (WithLp.linearEquiv 2 ℂ ((Fin 4 × Fin 4) → ℂ)).symm

theorem boundaryHSLinearEquiv_apply (X : BoundaryMatrix) :
    boundaryHSLinearEquiv X = WithLp.toLp 2 (Matrix.vec X) := rfl

theorem inner_boundaryHSLinearEquiv (X Y : BoundaryMatrix) :
    inner ℂ (boundaryHSLinearEquiv X) (boundaryHSLinearEquiv Y) =
      hilbertSchmidtPair X Y := by
  change (∑ i, Matrix.vec Y i * star (Matrix.vec X i)) =
    Matrix.trace (Xᴴ * Y)
  simpa [dotProduct, mul_comm] using Matrix.star_vec_dotProduct_vec X Y

theorem hilbertSchmidtPair_conj_symm (X Y : BoundaryMatrix) :
    star (hilbertSchmidtPair X Y) = hilbertSchmidtPair Y X := by
  rw [hilbertSchmidtPair, hilbertSchmidtPair,
    ← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem hilbertSchmidtPair_eq_zero_comm (X Y : BoundaryMatrix) :
    hilbertSchmidtPair X Y = 0 ↔ hilbertSchmidtPair Y X = 0 := by
  constructor
  · intro h
    rw [← hilbertSchmidtPair_conj_symm]
    simp [h]
  · intro h
    rw [← hilbertSchmidtPair_conj_symm]
    simp [h]

def hilbertSchmidtOrthogonal (S : Submodule ℂ BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix :=
  ((S.map boundaryHSLinearEquiv.toLinearMap).orthogonal).comap
    boundaryHSLinearEquiv.toLinearMap

theorem mem_hilbertSchmidtOrthogonal_iff
    (S : Submodule ℂ BoundaryMatrix) (X : BoundaryMatrix) :
    X ∈ hilbertSchmidtOrthogonal S ↔
      ∀ Y ∈ S, hilbertSchmidtPair Y X = 0 := by
  constructor
  · intro hX Y hY
    have hinner := hX (boundaryHSLinearEquiv Y) ⟨Y, hY, rfl⟩
    simpa [inner_boundaryHSLinearEquiv] using hinner
  · intro hX Y hY
    rcases hY with ⟨Y, hY, rfl⟩
    simpa [inner_boundaryHSLinearEquiv] using hX Y hY

theorem hilbertSchmidtOrthogonal_orthogonal
    (S : Submodule ℂ BoundaryMatrix) :
    hilbertSchmidtOrthogonal (hilbertSchmidtOrthogonal S) = S := by
  ext X
  change boundaryHSLinearEquiv X ∈
      (((hilbertSchmidtOrthogonal S).map
        boundaryHSLinearEquiv.toLinearMap).orthogonal) ↔ X ∈ S
  have hmap :
      (hilbertSchmidtOrthogonal S).map boundaryHSLinearEquiv.toLinearMap =
        (S.map boundaryHSLinearEquiv.toLinearMap).orthogonal := by
    apply le_antisymm
    · rintro _ ⟨X, hX, rfl⟩
      exact hX
    · intro Y hY
      refine ⟨boundaryHSLinearEquiv.symm Y, ?_, by simp⟩
      change boundaryHSLinearEquiv (boundaryHSLinearEquiv.symm Y) ∈
        (S.map boundaryHSLinearEquiv.toLinearMap).orthogonal
      simpa using hY
  rw [hmap, Submodule.orthogonal_orthogonal]
  constructor
  · rintro ⟨Y, hY, hYX⟩
    have : Y = X := boundaryHSLinearEquiv.injective (by simpa using hYX)
    simpa [this] using hY
  · intro hX
    exact ⟨X, hX, rfl⟩

def stationaryCommonCommutant (V : BoundaryMatrix) :
    StarSubalgebra ℂ BoundaryMatrix :=
  StarSubalgebra.centralizer ℂ (Set.range (stationaryPlaquetteMatrix V))

abbrev stationaryCommonCommutantSpace (V : BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix :=
  (stationaryCommonCommutant V).toSubalgebra.toSubmodule

theorem stationaryPlaquetteMatrix_star
    (V : BoundaryMatrix) (p : Fin 4 × Fin 4) :
    star (stationaryPlaquetteMatrix V p) =
      stationaryPlaquetteMatrix V (p.2, p.1) := by
  change (stationaryPlaquetteMatrix V p)ᴴ =
    stationaryPlaquetteMatrix V (p.2, p.1)
  exact matrixPlaquette_reverse
    (stationaryBoundaryFourWindow V p.1)
    (stationaryBoundaryFourWindow V p.2)

theorem mem_stationaryCommonCommutant_iff
    (V Y : BoundaryMatrix) :
    Y ∈ stationaryCommonCommutant V ↔
      ∀ p : Fin 4 × Fin 4, Commute (stationaryPlaquetteMatrix V p) Y := by
  rw [stationaryCommonCommutant, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h p
    exact Commute.eq (h (stationaryPlaquetteMatrix V p) ⟨p, rfl⟩).1
  · intro h g hg
    rcases hg with ⟨p, rfl⟩
    constructor
    · exact (h p).eq
    · rw [stationaryPlaquetteMatrix_star]
      exact (h (p.2, p.1)).eq

theorem stationary_defectSeed_eq_commutant_orthogonal
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) :
    defectSeed (stationaryBoundaryDefect V) =
      hilbertSchmidtOrthogonal (stationaryCommonCommutantSpace V) := by
  have hannihilator :
      stationaryCommonCommutantSpace V =
        hilbertSchmidtOrthogonal
          (defectSeed (stationaryBoundaryDefect V)) := by
    ext Y
    rw [mem_hilbertSchmidtOrthogonal_iff]
    change (Y ∈ stationaryCommonCommutant V) ↔
      ∀ Z ∈ defectSeed (stationaryBoundaryDefect V),
        hilbertSchmidtPair Z Y = 0
    rw [mem_stationaryCommonCommutant_iff]
    have hbase := commonPlaquetteCommutant_iff_orthogonal_defectSeed
      (stationaryBoundaryFourWindow V)
      (stationaryBoundaryFourWindow_unitary V hV) Y
    constructor
    · intro hcomm Z hZ
      apply (hilbertSchmidtPair_eq_zero_comm Y Z).1
      exact hbase.1 (by simpa [stationaryPlaquetteMatrix] using hcomm)
        Z (by simpa [stationaryBoundaryDefect] using hZ)
    · intro horth
      have hcomm := hbase.2 (fun Z hZ =>
        (hilbertSchmidtPair_eq_zero_comm Z Y).1
          (horth Z (by simpa [stationaryBoundaryDefect] using hZ)))
      simpa [stationaryPlaquetteMatrix] using hcomm
  have horth := congrArg hilbertSchmidtOrthogonal hannihilator
  rw [hilbertSchmidtOrthogonal_orthogonal] at horth
  exact horth.symm

def IsStarClosedSubmodule (S : Submodule ℂ BoundaryMatrix) : Prop :=
  ∀ ⦃X : BoundaryMatrix⦄, X ∈ S → Xᴴ ∈ S

def IsBimoduleSubmodule
    (N S : Submodule ℂ BoundaryMatrix) : Prop :=
  ∀ ⦃A X : BoundaryMatrix⦄, A ∈ N → X ∈ S →
    A * X ∈ S ∧ X * A ∈ S

theorem hilbertSchmidtOrthogonal_star_closed
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    IsStarClosedSubmodule
      (hilbertSchmidtOrthogonal N.toSubalgebra.toSubmodule) := by
  intro X hX
  rw [mem_hilbertSchmidtOrthogonal_iff] at hX ⊢
  intro A hA
  apply (hilbertSchmidtPair_eq_zero_comm A Xᴴ).2
  rw [hilbertSchmidtPair, Matrix.conjTranspose_conjTranspose]
  rw [Matrix.trace_mul_comm]
  have h := hX Aᴴ (N.star_mem' hA)
  simpa [hilbertSchmidtPair] using h

theorem hilbertSchmidtOrthogonal_bimodule
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    IsBimoduleSubmodule N.toSubalgebra.toSubmodule
      (hilbertSchmidtOrthogonal N.toSubalgebra.toSubmodule) := by
  intro A X hA hX
  rw [mem_hilbertSchmidtOrthogonal_iff] at hX
  constructor
  · rw [mem_hilbertSchmidtOrthogonal_iff]
    intro B hB
    have hmem : Aᴴ * B ∈ N := N.mul_mem (N.star_mem' hA) hB
    have h := hX (Aᴴ * B) hmem
    change Matrix.trace (Bᴴ * (A * X)) = 0
    simpa only [hilbertSchmidtPair, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_assoc] using h
  · rw [mem_hilbertSchmidtOrthogonal_iff]
    intro B hB
    have hmem : B * Aᴴ ∈ N := N.mul_mem hB (N.star_mem' hA)
    have h := hX (B * Aᴴ) hmem
    change Matrix.trace (Bᴴ * (X * A)) = 0
    calc
      Matrix.trace (Bᴴ * (X * A)) = Matrix.trace ((Bᴴ * X) * A) := by
        simp only [mul_assoc]
      _ = Matrix.trace (A * (Bᴴ * X)) := Matrix.trace_mul_comm _ _
      _ = 0 := by
        simpa only [hilbertSchmidtPair, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, mul_assoc] using h

theorem ternaryStep_bimodule
    {N E : Submodule ℂ BoundaryMatrix}
    (hE : IsBimoduleSubmodule N E) :
    IsBimoduleSubmodule N (ternaryStep E) := by
  intro A W hA hW
  rw [ternaryStep] at hW ⊢
  rcases Submodule.mem_sup.mp hW with ⟨X, hX, Y, hY, rfl⟩
  constructor
  · rw [Matrix.mul_add]
    apply (E ⊔ Submodule.span ℂ (ternaryProducts E)).add_mem
    · exact Submodule.mem_sup_left (hE hA hX).1
    · apply Submodule.mem_sup_right
      refine Submodule.span_induction
        (p := fun Y _ => A * Y ∈ Submodule.span ℂ (ternaryProducts E))
        ?_ ?_ ?_ ?_ hY
      · intro Y hgen
        rcases hgen with ⟨Y₁, hY₁, Y₂, hY₂, Y₃, hY₃, rfl⟩
        apply Submodule.subset_span
        exact ⟨A * Y₁, (hE hA hY₁).1, Y₂, hY₂, Y₃, hY₃,
          by simp only [mul_assoc]⟩
      · simp
      · intro Y₁ Y₂ _ _ h₁ h₂
        rw [Matrix.mul_add]
        exact (Submodule.span ℂ (ternaryProducts E)).add_mem h₁ h₂
      · intro c Y _ hY'
        rw [Matrix.mul_smul]
        exact (Submodule.span ℂ (ternaryProducts E)).smul_mem c hY'
  · rw [Matrix.add_mul]
    apply (E ⊔ Submodule.span ℂ (ternaryProducts E)).add_mem
    · exact Submodule.mem_sup_left (hE hA hX).2
    · apply Submodule.mem_sup_right
      refine Submodule.span_induction
        (p := fun Y _ => Y * A ∈ Submodule.span ℂ (ternaryProducts E))
        ?_ ?_ ?_ ?_ hY
      · intro Y hgen
        rcases hgen with ⟨Y₁, hY₁, Y₂, hY₂, Y₃, hY₃, rfl⟩
        apply Submodule.subset_span
        exact ⟨Y₁, hY₁, Y₂, hY₂, Y₃ * A, (hE hA hY₃).2,
          by simp only [mul_assoc]⟩
      · simp
      · intro Y₁ Y₂ _ _ h₁ h₂
        rw [Matrix.add_mul]
        exact (Submodule.span ℂ (ternaryProducts E)).add_mem h₁ h₂
      · intro c Y _ hY'
        rw [Matrix.smul_mul]
        exact (Submodule.span ℂ (ternaryProducts E)).smul_mem c hY'

theorem ternaryStep_star_closed
    {E : Submodule ℂ BoundaryMatrix}
    (hE : IsStarClosedSubmodule E) :
    IsStarClosedSubmodule (ternaryStep E) := by
  intro W hW
  rw [ternaryStep] at hW ⊢
  rcases Submodule.mem_sup.mp hW with ⟨X, hX, Y, hY, rfl⟩
  rw [Matrix.conjTranspose_add]
  apply (E ⊔ Submodule.span ℂ (ternaryProducts E)).add_mem
  · exact Submodule.mem_sup_left (hE hX)
  · apply Submodule.mem_sup_right
    refine Submodule.span_induction
      (p := fun Y _ => Yᴴ ∈ Submodule.span ℂ (ternaryProducts E))
      ?_ ?_ ?_ ?_ hY
    · intro Y hgen
      rcases hgen with ⟨Y₁, hY₁, Y₂, hY₂, Y₃, hY₃, rfl⟩
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      apply Submodule.subset_span
      exact ⟨Y₃ᴴ, hE hY₃, Y₂ᴴ, hE hY₂, Y₁ᴴ, hE hY₁,
        by simp only [Matrix.conjTranspose_conjTranspose, mul_assoc]⟩
    · simp
    · intro Y₁ Y₂ _ _ h₁ h₂
      rw [Matrix.conjTranspose_add]
      exact (Submodule.span ℂ (ternaryProducts E)).add_mem h₁ h₂
    · intro c Y _ hY'
      rw [Matrix.conjTranspose_smul]
      exact (Submodule.span ℂ (ternaryProducts E)).smul_mem (star c) hY'

theorem ternaryIterate_bimodule
    {N S : Submodule ℂ BoundaryMatrix}
    (hS : IsBimoduleSubmodule N S) (r : ℕ) :
    IsBimoduleSubmodule N (ternaryIterate S r) := by
  induction r with
  | zero => simpa [ternaryIterate] using hS
  | succ r ih =>
      rw [show r + 1 = Nat.succ r by omega, ternaryIterate_succ]
      exact ternaryStep_bimodule ih

theorem ternaryIterate_star_closed
    {S : Submodule ℂ BoundaryMatrix}
    (hS : IsStarClosedSubmodule S) (r : ℕ) :
    IsStarClosedSubmodule (ternaryIterate S r) := by
  induction r with
  | zero => simpa [ternaryIterate] using hS
  | succ r ih =>
      rw [show r + 1 = Nat.succ r by omega, ternaryIterate_succ]
      exact ternaryStep_star_closed ih

theorem ternaryHull_bimodule
    {N S : Submodule ℂ BoundaryMatrix}
    (hS : IsBimoduleSubmodule N S) :
    IsBimoduleSubmodule N (ternaryHull S) := by
  obtain ⟨r, hr⟩ := ternaryIterate_stabilizes S
  have hstable : ternaryIterate S (r + 1) = ternaryIterate S r :=
    (hr (r + 1) (Nat.le_succ r)).symm
  rw [← ternaryIterate_eq_hull_of_stable S r hstable]
  exact ternaryIterate_bimodule hS r

theorem ternaryHull_star_closed
    {S : Submodule ℂ BoundaryMatrix}
    (hS : IsStarClosedSubmodule S) :
    IsStarClosedSubmodule (ternaryHull S) := by
  obtain ⟨r, hr⟩ := ternaryIterate_stabilizes S
  have hstable : ternaryIterate S (r + 1) = ternaryIterate S r :=
    (hr (r + 1) (Nat.le_succ r)).symm
  rw [← ternaryIterate_eq_hull_of_stable S r hstable]
  exact ternaryIterate_star_closed hS r

theorem hilbertSchmidtOrthogonal_antitone
    {S T : Submodule ℂ BoundaryMatrix} (hST : S ≤ T) :
    hilbertSchmidtOrthogonal T ≤ hilbertSchmidtOrthogonal S := by
  intro X hX
  rw [mem_hilbertSchmidtOrthogonal_iff] at hX ⊢
  exact fun Y hY => hX Y (hST hY)

theorem disjoint_hilbertSchmidtOrthogonal
    (S : Submodule ℂ BoundaryMatrix) :
    Disjoint S (hilbertSchmidtOrthogonal S) := by
  rw [Submodule.disjoint_def]
  intro X hXS hXorth
  have hzero : hilbertSchmidtPair X X = 0 :=
    (mem_hilbertSchmidtOrthogonal_iff S X).1 hXorth X hXS
  have hinner : inner ℂ (boundaryHSLinearEquiv X)
      (boundaryHSLinearEquiv X) = 0 := by
    rw [inner_boundaryHSLinearEquiv]
    exact hzero
  apply boundaryHSLinearEquiv.injective
  simpa using inner_self_eq_zero.mp hinner

theorem exists_add_mem_hilbertSchmidtOrthogonal
    (S : Submodule ℂ BoundaryMatrix) (X : BoundaryMatrix) :
    ∃ Y ∈ S, ∃ Z ∈ hilbertSchmidtOrthogonal S, X = Y + Z := by
  let S' := S.map boundaryHSLinearEquiv.toLinearMap
  obtain ⟨Y', hY', Z', hZ', hsum⟩ := S'.exists_add_mem_mem_orthogonal
    (boundaryHSLinearEquiv X)
  refine ⟨boundaryHSLinearEquiv.symm Y', ?_,
    boundaryHSLinearEquiv.symm Z', ?_, ?_⟩
  · rcases hY' with ⟨Y, hY, hYY'⟩
    have : Y = boundaryHSLinearEquiv.symm Y' := by
      apply boundaryHSLinearEquiv.injective
      simpa using hYY'
    simpa [← this] using hY
  · change boundaryHSLinearEquiv (boundaryHSLinearEquiv.symm Z') ∈
      (S.map boundaryHSLinearEquiv.toLinearMap).orthogonal
    simpa using hZ'
  · apply boundaryHSLinearEquiv.injective
    simpa using hsum

theorem hilbertSchmidtOrthogonal_star_closed_of_star_closed
    {S : Submodule ℂ BoundaryMatrix}
    (hS : IsStarClosedSubmodule S) :
    IsStarClosedSubmodule (hilbertSchmidtOrthogonal S) := by
  intro X hX
  rw [mem_hilbertSchmidtOrthogonal_iff] at hX ⊢
  intro A hA
  apply (hilbertSchmidtPair_eq_zero_comm A Xᴴ).2
  rw [hilbertSchmidtPair, Matrix.conjTranspose_conjTranspose,
    Matrix.trace_mul_comm]
  have h := hX Aᴴ (hS hA)
  simpa [hilbertSchmidtPair] using h

theorem hilbertSchmidtOrthogonal_bimodule_of_bimodule
    {N S : Submodule ℂ BoundaryMatrix}
    (hNstar : IsStarClosedSubmodule N)
    (hS : IsBimoduleSubmodule N S) :
    IsBimoduleSubmodule N (hilbertSchmidtOrthogonal S) := by
  intro A X hA hX
  rw [mem_hilbertSchmidtOrthogonal_iff] at hX
  constructor
  · rw [mem_hilbertSchmidtOrthogonal_iff]
    intro Y hY
    have hAY : Aᴴ * Y ∈ S := (hS (hNstar hA) hY).1
    have h := hX (Aᴴ * Y) hAY
    change Matrix.trace (Yᴴ * (A * X)) = 0
    simpa only [hilbertSchmidtPair, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, mul_assoc] using h
  · rw [mem_hilbertSchmidtOrthogonal_iff]
    intro Y hY
    have hYA : Y * Aᴴ ∈ S := (hS (hNstar hA) hY).2
    have h := hX (Y * Aᴴ) hYA
    change Matrix.trace (Yᴴ * (X * A)) = 0
    calc
      Matrix.trace (Yᴴ * (X * A)) = Matrix.trace ((Yᴴ * X) * A) := by
        simp only [mul_assoc]
      _ = Matrix.trace (A * (Yᴴ * X)) := Matrix.trace_mul_comm _ _
      _ = 0 := by
        simpa only [hilbertSchmidtPair, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, mul_assoc] using h

theorem hilbertSchmidtOrthogonal_bot :
    hilbertSchmidtOrthogonal (⊥ : Submodule ℂ BoundaryMatrix) = ⊤ := by
  ext X
  rw [mem_hilbertSchmidtOrthogonal_iff]
  simp [hilbertSchmidtPair]

theorem hilbertSchmidtOrthogonal_top :
    hilbertSchmidtOrthogonal (⊤ : Submodule ℂ BoundaryMatrix) = ⊥ := by
  have h := hilbertSchmidtOrthogonal_orthogonal
    (⊥ : Submodule ℂ BoundaryMatrix)
  rw [hilbertSchmidtOrthogonal_bot] at h
  exact h

theorem starSubalgebra_space_star_closed
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    IsStarClosedSubmodule N.toSubalgebra.toSubmodule := by
  intro X hX
  exact N.star_mem' hX

theorem central_projection_cross_mem_orthogonal
    (N : StarSubalgebra ℂ BoundaryMatrix) {q : BoundaryMatrix}
    (hqidem : q * q = q)
    (hqcentral : ∀ A ∈ N, q * A = A * q)
    (X : BoundaryMatrix) :
    q * X * (1 - q) ∈
        hilbertSchmidtOrthogonal N.toSubalgebra.toSubmodule ∧
      (1 - q) * X * q ∈
        hilbertSchmidtOrthogonal N.toSubalgebra.toSubmodule := by
  have hqone : q * (1 - q) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hqidem, sub_self]
  have honeq : (1 - q) * q = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, hqidem, sub_self]
  constructor
  · rw [mem_hilbertSchmidtOrthogonal_iff]
    intro A hA
    have hAstar : Aᴴ ∈ N := N.star_mem' hA
    change Matrix.trace (Aᴴ * (q * X * (1 - q))) = 0
    calc
      Matrix.trace (Aᴴ * (q * X * (1 - q))) =
          Matrix.trace ((Aᴴ * q * X) * (1 - q)) := by
            simp only [mul_assoc]
      _ = Matrix.trace ((1 - q) * (Aᴴ * q * X)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace (((1 - q) * q) * (Aᴴ * X)) := by
        rw [(hqcentral Aᴴ hAstar).symm]
        simp only [mul_assoc]
      _ = 0 := by rw [honeq]; simp
  · rw [mem_hilbertSchmidtOrthogonal_iff]
    intro A hA
    have hAstar : Aᴴ ∈ N := N.star_mem' hA
    change Matrix.trace (Aᴴ * ((1 - q) * X * q)) = 0
    calc
      Matrix.trace (Aᴴ * ((1 - q) * X * q)) =
          Matrix.trace ((Aᴴ * (1 - q) * X) * q) := by
            simp only [mul_assoc]
      _ = Matrix.trace (q * (Aᴴ * (1 - q) * X)) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((Aᴴ * (q * (1 - q))) * X) := by
        have hcomm : q * Aᴴ = Aᴴ * q := hqcentral Aᴴ hAstar
        congr 1
        calc
          q * (Aᴴ * (1 - q) * X) = (q * Aᴴ) * ((1 - q) * X) := by
            simp only [mul_assoc]
          _ = (Aᴴ * q) * ((1 - q) * X) := by rw [hcomm]
          _ = (Aᴴ * (q * (1 - q))) * X := by simp only [mul_assoc]
      _ = 0 := by rw [hqone]; simp

/-! The following three definitions are proof-local names for the commutant
complement, its ternary hull, and the orthogonal residual of that hull. -/

def starComplement (N : StarSubalgebra ℂ BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix :=
  hilbertSchmidtOrthogonal N.toSubalgebra.toSubmodule

def starComplementHull (N : StarSubalgebra ℂ BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix :=
  ternaryHull (starComplement N)

def hullComplement (N : StarSubalgebra ℂ BoundaryMatrix) :
    Submodule ℂ BoundaryMatrix :=
  hilbertSchmidtOrthogonal (starComplementHull N)

theorem starComplement_le_hull (N : StarSubalgebra ℂ BoundaryMatrix) :
    starComplement N ≤ starComplementHull N := by
  exact le_ternaryHull _

theorem hullComplement_le_algebra
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    hullComplement N ≤ N.toSubalgebra.toSubmodule := by
  have h := hilbertSchmidtOrthogonal_antitone (starComplement_le_hull N)
  rw [starComplement, hilbertSchmidtOrthogonal_orthogonal] at h
  exact h

theorem starComplementHull_star_closed
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    IsStarClosedSubmodule (starComplementHull N) := by
  exact ternaryHull_star_closed (hilbertSchmidtOrthogonal_star_closed N)

theorem starComplementHull_bimodule
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    IsBimoduleSubmodule N.toSubalgebra.toSubmodule
      (starComplementHull N) := by
  exact ternaryHull_bimodule (hilbertSchmidtOrthogonal_bimodule N)

theorem hullComplement_star_closed
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    IsStarClosedSubmodule (hullComplement N) := by
  exact hilbertSchmidtOrthogonal_star_closed_of_star_closed
    (starComplementHull_star_closed N)

theorem hullComplement_bimodule
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    IsBimoduleSubmodule N.toSubalgebra.toSubmodule
      (hullComplement N) := by
  exact hilbertSchmidtOrthogonal_bimodule_of_bimodule
    (starSubalgebra_space_star_closed N)
    (starComplementHull_bimodule N)

theorem hullComplement_orthogonal
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    hilbertSchmidtOrthogonal (hullComplement N) = starComplementHull N := by
  exact hilbertSchmidtOrthogonal_orthogonal _

theorem exists_hullComplement_unit_projection
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    ∃ q : BoundaryMatrix,
      q ∈ hullComplement N ∧
      q ∈ N ∧
      qᴴ = q ∧
      q * q = q ∧
      (1 - q) ∈ starComplementHull N ∧
      (∀ b ∈ hullComplement N, q * b = b ∧ b * q = b) ∧
      (∀ A ∈ N, q * A = A * q) := by
  obtain ⟨q, hqB, r, hrBorth, hdecomp⟩ :=
    exists_add_mem_hilbertSchmidtOrthogonal (hullComplement N) 1
  have hrT : r ∈ starComplementHull N := by
    rw [← hullComplement_orthogonal N]
    exact hrBorth
  have hqN : q ∈ N := hullComplement_le_algebra N hqB
  have hrEq : r = 1 - q := by
    apply eq_sub_iff_add_eq.mpr
    simpa only [add_comm] using hdecomp.symm
  have hrN : r ∈ N := by
    rw [hrEq]
    exact N.sub_mem N.one_mem hqN
  have hTbi := starComplementHull_bimodule N
  have hBbi := hullComplement_bimodule N
  have hdisjoint := disjoint_hilbertSchmidtOrthogonal (hullComplement N)
  have hunit : ∀ b ∈ hullComplement N, q * b = b ∧ b * q = b := by
    intro b hb
    have hbN : b ∈ N := hullComplement_le_algebra N hb
    have hrbB : r * b ∈ hullComplement N := (hBbi hrN hb).1
    have hbrB : b * r ∈ hullComplement N := (hBbi hrN hb).2
    have hrbT : r * b ∈ starComplementHull N := (hTbi hbN hrT).2
    have hbrT : b * r ∈ starComplementHull N := (hTbi hbN hrT).1
    have hrbOrth : r * b ∈
        hilbertSchmidtOrthogonal (hullComplement N) := by
      rwa [hullComplement_orthogonal N]
    have hbrOrth : b * r ∈
        hilbertSchmidtOrthogonal (hullComplement N) := by
      rwa [hullComplement_orthogonal N]
    have hrbZero : r * b = 0 :=
      (Submodule.disjoint_def.mp hdisjoint) (r * b) hrbB hrbOrth
    have hbrZero : b * r = 0 :=
      (Submodule.disjoint_def.mp hdisjoint) (b * r) hbrB hbrOrth
    constructor
    · calc
        q * b = q * b + 0 := by simp
        _ = q * b + r * b := by rw [hrbZero]
        _ = (q + r) * b := by rw [Matrix.add_mul]
        _ = 1 * b := by rw [← hdecomp]
        _ = b := by rw [Matrix.one_mul]
    · calc
        b * q = b * q + 0 := by simp
        _ = b * q + b * r := by rw [hbrZero]
        _ = b * (q + r) := by rw [Matrix.mul_add]
        _ = b * 1 := by rw [← hdecomp]
        _ = b := by rw [Matrix.mul_one]
  have hqidem : q * q = q := (hunit q hqB).1
  have honeSubQ : (1 - q) ∈ starComplementHull N := by
    rw [← hrEq]
    exact hrT
  have hqstarB : qᴴ ∈ hullComplement N :=
    hullComplement_star_closed N hqB
  have hqqstar : q * qᴴ = qᴴ := (hunit qᴴ hqstarB).1
  have hqqstar' : q * qᴴ = q := by
    have h := congrArg Matrix.conjTranspose hqqstar
    simpa only [Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose] using h
  have hqstar : qᴴ = q := hqqstar.symm.trans hqqstar'
  have hcentral : ∀ A ∈ N, q * A = A * q := by
    intro A hA
    have hAqB : A * q ∈ hullComplement N := (hBbi hA hqB).1
    have hqAB : q * A ∈ hullComplement N := (hBbi hA hqB).2
    calc
      q * A = (q * A) * q := (hunit (q * A) hqAB).2.symm
      _ = q * (A * q) := by simp only [mul_assoc]
      _ = A * q := (hunit (A * q) hAqB).1
  exact ⟨q, hqB, hqN, hqstar, hqidem, honeSubQ, hunit, hcentral⟩

theorem hullComplement_unit_projection_extreme
    (N : StarSubalgebra ℂ BoundaryMatrix) {q : BoundaryMatrix}
    (hqB : q ∈ hullComplement N)
    (hqstar : qᴴ = q)
    (hqidem : q * q = q)
    (honeSubQ : (1 - q) ∈ starComplementHull N)
    (hcentral : ∀ A ∈ N, q * A = A * q) :
    q = 0 ∨ q = 1 := by
  by_cases hqzero : q = 0
  · exact Or.inl hqzero
  by_cases hqone : q = 1
  · exact Or.inr hqone
  exfalso
  have honeSubQ_ne : (1 - q) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hqone)
  have hrstar : (1 - q)ᴴ = 1 - q := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hqstar]
  have hridem : (1 - q) * (1 - q) = 1 - q := by
    simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
      Matrix.mul_one, hqidem]
    abel
  let J : TwoSidedIdeal BoundaryMatrix :=
    TwoSidedIdeal.span ({1 - q} : Set BoundaryMatrix)
  have honeJ : (1 : BoundaryMatrix) ∈ J := by
    apply IsSimpleRing.one_mem_of_ne_zero_mem J honeSubQ_ne
    exact TwoSidedIdeal.subset_span (Set.mem_singleton (1 - q))
  have honeClosure : (1 : BoundaryMatrix) ∈
      AddSubgroup.closure
        ((Set.univ : Set BoundaryMatrix) *
          ({1 - q} : Set BoundaryMatrix) *
          (Set.univ : Set BoundaryMatrix)) := by
    exact TwoSidedIdeal.mem_span_iff_mem_addSubgroup_closure.mp honeJ
  have hcompressed : ∀ {X : BoundaryMatrix},
      X ∈ AddSubgroup.closure
          ((Set.univ : Set BoundaryMatrix) *
            ({1 - q} : Set BoundaryMatrix) *
            (Set.univ : Set BoundaryMatrix)) →
        q * X * q ∈ starComplementHull N := by
    intro X hX
    induction hX using AddSubgroup.closure_induction with
    | mem X hX =>
        rcases hX with ⟨ar, ⟨a, ha, r, hr, har⟩, b, hb, hX⟩
        have hrEq : r = 1 - q := by simpa using hr
        subst r
        subst ar
        subst X
        have hleftE :=
          (central_projection_cross_mem_orthogonal N hqidem hcentral a).1
        have hrightE :=
          (central_projection_cross_mem_orthogonal N hqidem hcentral b).2
        have hleftT : q * a * (1 - q) ∈ starComplementHull N :=
          starComplement_le_hull N hleftE
        have hrightT : (1 - q) * b * q ∈ starComplementHull N :=
          starComplement_le_hull N hrightE
        have hternary := (ternaryHull_closed (starComplement N))
          hleftT honeSubQ hrightT
        have hproduct :
            (q * a * (1 - q)) * (1 - q)ᴴ * ((1 - q) * b * q) =
              q * (a * (1 - q) * b) * q := by
          rw [hrstar]
          calc
            (q * a * (1 - q)) * (1 - q) * ((1 - q) * b * q) =
                q * a * (((1 - q) * (1 - q)) * (1 - q)) * b * q := by
              simp only [mul_assoc]
            _ = q * a * (1 - q) * b * q := by rw [hridem, hridem]
            _ = q * (a * (1 - q) * b) * q := by simp only [mul_assoc]
        rw [hproduct] at hternary
        exact hternary
    | zero => simp
    | add X Y _ _ hX hY =>
        simpa only [Matrix.mul_add, Matrix.add_mul] using
          (starComplementHull N).add_mem hX hY
    | neg X _ hX =>
        simpa only [Matrix.mul_neg, Matrix.neg_mul] using
          (starComplementHull N).neg_mem hX
  have hqT : q ∈ starComplementHull N := by
    have := hcompressed honeClosure
    simpa only [Matrix.mul_one, hqidem] using this
  have hqOrth : q ∈ hilbertSchmidtOrthogonal (hullComplement N) := by
    rwa [hullComplement_orthogonal N]
  have : q = 0 :=
    (Submodule.disjoint_def.mp
      (disjoint_hilbertSchmidtOrthogonal (hullComplement N)))
      q hqB hqOrth
  exact hqzero this

theorem starComplementHull_eq_self_or_top
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    starComplementHull N = starComplement N ∨
      starComplementHull N = ⊤ := by
  obtain ⟨q, hqB, _hqN, hqstar, hqidem, honeSubQ,
      hunit, hcentral⟩ := exists_hullComplement_unit_projection N
  rcases hullComplement_unit_projection_extreme N hqB hqstar hqidem
      honeSubQ hcentral with hqzero | hqone
  · right
    have hBbot : hullComplement N = ⊥ := by
      apply eq_bot_iff.mpr
      intro b hb
      have hqb : q * b = b := (hunit b hb).1
      rw [hqzero, Matrix.zero_mul] at hqb
      exact hqb.symm
    have horth := hullComplement_orthogonal N
    rw [hBbot, hilbertSchmidtOrthogonal_bot] at horth
    exact horth.symm
  · left
    have hBN : hullComplement N = N.toSubalgebra.toSubmodule := by
      apply le_antisymm
      · exact hullComplement_le_algebra N
      · intro A hA
        have hAq : A * q ∈ hullComplement N :=
          (hullComplement_bimodule N hA hqB).1
        simpa only [hqone, Matrix.mul_one] using hAq
    have horth := hullComplement_orthogonal N
    rw [hBN] at horth
    change starComplement N = starComplementHull N at horth
    exact horth.symm

theorem isCompl_algebra_starComplement
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    IsCompl N.toSubalgebra.toSubmodule (starComplement N) := by
  rw [isCompl_iff]
  constructor
  · exact disjoint_hilbertSchmidtOrthogonal _
  · rw [codisjoint_iff]
    apply top_unique
    intro X _
    obtain ⟨A, hA, B, hB, hX⟩ :=
      exists_add_mem_hilbertSchmidtOrthogonal
        N.toSubalgebra.toSubmodule X
    rw [Submodule.mem_sup]
    exact ⟨A, hA, B, hB, hX.symm⟩

def signSecondLinearEquiv
    (S T : Submodule ℂ BoundaryMatrix) :
    (S × T) ≃ₗ[ℂ] (S × T) where
  toFun x := (x.1, -x.2)
  invFun x := (x.1, -x.2)
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp

def gradingLinearEquiv
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    BoundaryMatrix ≃ₗ[ℂ] BoundaryMatrix :=
  let e := N.toSubalgebra.toSubmodule.prodEquivOfIsCompl
    (starComplement N) (isCompl_algebra_starComplement N)
  e.symm.trans ((signSecondLinearEquiv _ _).trans e)

theorem gradingLinearEquiv_apply_add
    (N : StarSubalgebra ℂ BoundaryMatrix)
    {A B : BoundaryMatrix} (hA : A ∈ N) (hB : B ∈ starComplement N) :
    gradingLinearEquiv N (A + B) = A - B := by
  let e := N.toSubalgebra.toSubmodule.prodEquivOfIsCompl
    (starComplement N) (isCompl_algebra_starComplement N)
  have hpair : e.symm (A + B) =
      (⟨A, hA⟩, ⟨B, hB⟩) := by
    apply e.injective
    simp only [e, LinearEquiv.apply_symm_apply,
      Submodule.coe_prodEquivOfIsCompl']
  change e (signSecondLinearEquiv _ _ (e.symm (A + B))) = A - B
  rw [hpair]
  rfl

theorem gradingLinearEquiv_apply_algebra
    (N : StarSubalgebra ℂ BoundaryMatrix)
    {A : BoundaryMatrix} (hA : A ∈ N) :
    gradingLinearEquiv N A = A := by
  simpa using gradingLinearEquiv_apply_add N hA
    (show (0 : BoundaryMatrix) ∈ starComplement N from Submodule.zero_mem _)

theorem gradingLinearEquiv_apply_complement
    (N : StarSubalgebra ℂ BoundaryMatrix)
    {B : BoundaryMatrix} (hB : B ∈ starComplement N) :
    gradingLinearEquiv N B = -B := by
  simpa using gradingLinearEquiv_apply_add N N.zero_mem hB

theorem starComplement_mul_mem_algebra
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N))
    {X Y : BoundaryMatrix}
    (hX : X ∈ starComplement N) (hY : Y ∈ starComplement N) :
    X * Y ∈ N := by
  change X * Y ∈ N.toSubalgebra.toSubmodule
  rw [← hilbertSchmidtOrthogonal_orthogonal
    N.toSubalgebra.toSubmodule]
  rw [mem_hilbertSchmidtOrthogonal_iff]
  intro Z hZ
  have hternary : Y * Zᴴ * X ∈ starComplement N :=
    hclosed hY hZ hX
  have honeOrth : hilbertSchmidtPair 1 (Y * Zᴴ * X) = 0 :=
    (mem_hilbertSchmidtOrthogonal_iff
      N.toSubalgebra.toSubmodule (Y * Zᴴ * X)).1
      hternary 1 N.one_mem
  change Matrix.trace (Zᴴ * (X * Y)) = 0
  calc
    Matrix.trace (Zᴴ * (X * Y)) = Matrix.trace ((Zᴴ * X) * Y) := by
      simp only [mul_assoc]
    _ = Matrix.trace (Y * (Zᴴ * X)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace (1ᴴ * (Y * Zᴴ * X)) := by
      simp only [Matrix.conjTranspose_one, Matrix.one_mul, mul_assoc]
    _ = 0 := honeOrth

theorem algebra_mul_starComplement_mem
    (N : StarSubalgebra ℂ BoundaryMatrix)
    {A X : BoundaryMatrix} (hA : A ∈ N) (hX : X ∈ starComplement N) :
    A * X ∈ starComplement N ∧ X * A ∈ starComplement N := by
  exact hilbertSchmidtOrthogonal_bimodule N hA hX

theorem gradingLinearEquiv_map_one
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    gradingLinearEquiv N 1 = 1 :=
  gradingLinearEquiv_apply_algebra N N.one_mem

theorem gradingLinearEquiv_map_star
    (N : StarSubalgebra ℂ BoundaryMatrix) (X : BoundaryMatrix) :
    gradingLinearEquiv N Xᴴ = (gradingLinearEquiv N X)ᴴ := by
  obtain ⟨A, hA, B, hB, hX⟩ :=
    exists_add_mem_hilbertSchmidtOrthogonal
      N.toSubalgebra.toSubmodule X
  rw [hX, Matrix.conjTranspose_add,
    gradingLinearEquiv_apply_add N hA hB]
  have hAstar : Aᴴ ∈ N := N.star_mem' hA
  have hBstar : Bᴴ ∈ starComplement N :=
    hilbertSchmidtOrthogonal_star_closed N hB
  rw [gradingLinearEquiv_apply_add N hAstar hBstar]
  simp only [Matrix.conjTranspose_sub]

theorem gradingLinearEquiv_map_mul
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N))
    (X Y : BoundaryMatrix) :
    gradingLinearEquiv N (X * Y) =
      gradingLinearEquiv N X * gradingLinearEquiv N Y := by
  obtain ⟨A, hA, B, hB, hX⟩ :=
    exists_add_mem_hilbertSchmidtOrthogonal
      N.toSubalgebra.toSubmodule X
  obtain ⟨C, hC, D, hD, hY⟩ :=
    exists_add_mem_hilbertSchmidtOrthogonal
      N.toSubalgebra.toSubmodule Y
  rw [hX, hY]
  have hAC : A * C ∈ N := N.mul_mem hA hC
  have hBD : B * D ∈ N :=
    starComplement_mul_mem_algebra N hclosed hB hD
  have hAD : A * D ∈ starComplement N :=
    (algebra_mul_starComplement_mem N hA hD).1
  have hBC : B * C ∈ starComplement N :=
    (algebra_mul_starComplement_mem N hC hB).2
  have heven : A * C + B * D ∈ N := N.add_mem hAC hBD
  have hodd : A * D + B * C ∈ starComplement N :=
    (starComplement N).add_mem hAD hBC
  have hproduct :
      (A + B) * (C + D) =
        (A * C + B * D) + (A * D + B * C) := by
    noncomm_ring
  rw [hproduct, gradingLinearEquiv_apply_add N heven hodd,
    gradingLinearEquiv_apply_add N hA hB,
    gradingLinearEquiv_apply_add N hC hD]
  noncomm_ring

def gradingAlgEquiv
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    BoundaryMatrix ≃ₐ[ℂ] BoundaryMatrix :=
  AlgEquiv.ofLinearEquiv (gradingLinearEquiv N)
    (gradingLinearEquiv_map_one N)
    (gradingLinearEquiv_map_mul N hclosed)

def gradingStarAlgEquiv
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    BoundaryMatrix ≃⋆ₐ[ℂ] BoundaryMatrix :=
  StarAlgEquiv.ofAlgEquiv (gradingAlgEquiv N hclosed)
    (gradingLinearEquiv_map_star N)

theorem gradingStarAlgEquiv_continuous
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    Continuous (gradingStarAlgEquiv N hclosed) := by
  exact (gradingLinearEquiv N).toLinearMap.continuous_of_finiteDimensional

abbrev BoundaryEuclidean := EuclideanSpace ℂ (Fin 4)

def gradingCLMStarAlgEquiv
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    (BoundaryEuclidean →L[ℂ] BoundaryEuclidean) ≃⋆ₐ[ℂ]
      (BoundaryEuclidean →L[ℂ] BoundaryEuclidean) :=
  Matrix.toEuclideanCLM.symm.trans
    ((gradingStarAlgEquiv N hclosed).trans Matrix.toEuclideanCLM)

theorem gradingCLMStarAlgEquiv_continuous
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    Continuous (gradingCLMStarAlgEquiv N hclosed) := by
  exact (gradingCLMStarAlgEquiv N hclosed).toAlgEquiv.toLinearEquiv.toLinearMap
    |>.continuous_of_finiteDimensional

theorem exists_unitary_grading_matrix
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    ∃ S : BoundaryMatrix,
      IsMatrixUnitary S ∧
      ∀ X : BoundaryMatrix,
        gradingStarAlgEquiv N hclosed X = S * X * Sᴴ := by
  obtain ⟨U, hU⟩ :=
    StarAlgEquiv.eq_linearIsometryEquivConjStarAlgEquiv
      (gradingCLMStarAlgEquiv N hclosed)
      (gradingCLMStarAlgEquiv_continuous N hclosed)
  let e : BoundaryMatrix ≃⋆ₐ[ℂ]
      (BoundaryEuclidean →L[ℂ] BoundaryEuclidean) :=
    Matrix.toEuclideanCLM
  let S : BoundaryMatrix :=
    e.symm
      U.toContinuousLinearEquiv.toContinuousLinearMap
  have hSmap : e S = U.toContinuousLinearEquiv.toContinuousLinearMap := by
    simp only [S, e, StarAlgEquiv.apply_symm_apply]
  have hSstarMap : e Sᴴ =
      U.toContinuousLinearEquiv.toContinuousLinearMap.adjoint := by
    calc
      e Sᴴ = e (star S) := by rw [Matrix.star_eq_conjTranspose]
      _ = star (e S) := map_star e S
      _ = star U.toContinuousLinearEquiv.toContinuousLinearMap := by rw [hSmap]
      _ = U.toContinuousLinearEquiv.toContinuousLinearMap.adjoint := rfl
  refine ⟨S, ?_, ?_⟩
  · constructor
    · apply e.injective
      change e (Sᴴ * S) = e 1
      rw [map_mul, hSstarMap, hSmap, map_one]
      rw [LinearIsometryEquiv.adjoint_eq_symm]
      apply ContinuousLinearMap.ext
      intro x
      change U.symm (U x) = x
      exact U.symm_apply_apply x
    · apply e.injective
      change e (S * Sᴴ) = e 1
      rw [map_mul, hSmap, hSstarMap, map_one]
      rw [LinearIsometryEquiv.adjoint_eq_symm]
      apply ContinuousLinearMap.ext
      intro x
      change U (U.symm x) = x
      exact U.apply_symm_apply x
  · intro X
    apply e.injective
    change e (gradingStarAlgEquiv N hclosed X) = e (S * X * Sᴴ)
    have happly := congrArg
      (fun f : (BoundaryEuclidean →L[ℂ] BoundaryEuclidean) ≃⋆ₐ[ℂ]
        (BoundaryEuclidean →L[ℂ] BoundaryEuclidean) =>
          f (e X)) hU
    rw [map_mul, map_mul, hSmap, hSstarMap]
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    calc
      e (gradingStarAlgEquiv N hclosed X) =
          U.toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((e X).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by
        simpa only [e, gradingCLMStarAlgEquiv, StarAlgEquiv.trans_apply,
          StarAlgEquiv.symm_apply_apply,
          LinearIsometryEquiv.conjStarAlgEquiv_apply] using happly
      _ = U.toContinuousLinearEquiv.toContinuousLinearMap * e X *
          U.symm.toContinuousLinearEquiv.toContinuousLinearMap := by
        rfl

theorem gradingStarAlgEquiv_apply_twice
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N))
    (X : BoundaryMatrix) :
    gradingStarAlgEquiv N hclosed
        (gradingStarAlgEquiv N hclosed X) = X := by
  obtain ⟨A, hA, B, hB, hX⟩ :=
    exists_add_mem_hilbertSchmidtOrthogonal
      N.toSubalgebra.toSubmodule X
  change gradingLinearEquiv N (gradingLinearEquiv N X) = X
  rw [hX, gradingLinearEquiv_apply_add N hA hB]
  have hnegB : -B ∈ starComplement N := (starComplement N).neg_mem hB
  rw [show A - B = A + (-B) by abel,
    gradingLinearEquiv_apply_add N hA hnegB]
  abel

theorem exists_unitary_grading_matrix_with_scalar_square
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    ∃ S : BoundaryMatrix, ∃ alpha : ℂ,
      IsMatrixUnitary S ∧
      (∀ X : BoundaryMatrix,
        gradingStarAlgEquiv N hclosed X = S * X * Sᴴ) ∧
      S * S = alpha • (1 : BoundaryMatrix) ∧
      star alpha * alpha = 1 := by
  obtain ⟨S, hS, hconj⟩ := exists_unitary_grading_matrix N hclosed
  have hcancel : Sᴴ * Sᴴ * S * S = (1 : BoundaryMatrix) := by
    calc
      Sᴴ * Sᴴ * S * S = Sᴴ * (Sᴴ * S) * S := by
        simp only [mul_assoc]
      _ = 1 := by rw [hS.1]; simpa using hS.1
  have hsquareComm : ∀ X : BoundaryMatrix,
      X * (S * S) = (S * S) * X := by
    intro X
    have htwice : S * (S * X * Sᴴ) * Sᴴ = X := by
      rw [← hconj X,
        ← hconj (gradingStarAlgEquiv N hclosed X)]
      exact gradingStarAlgEquiv_apply_twice N hclosed X
    calc
      X * (S * S) = (S * (S * X * Sᴴ) * Sᴴ) * (S * S) := by
        rw [htwice]
      _ = (S * S) * X * (Sᴴ * Sᴴ * S * S) := by
        noncomm_ring
      _ = (S * S) * X := by rw [hcancel]; simp
  have hcenter : S * S ∈ Subalgebra.center ℂ BoundaryMatrix :=
    (Subalgebra.mem_center_iff).2 hsquareComm
  obtain ⟨alpha, halpha⟩ :=
    (Algebra.IsCentral.mem_center_iff (K := ℂ)).1 hcenter
  have hscalar : S * S = alpha • (1 : BoundaryMatrix) := by
    simpa [Algebra.algebraMap_eq_smul_one] using halpha
  have hSSunitary : IsMatrixUnitary (S * S) :=
    isMatrixUnitary_mul hS hS
  have halphaUnit : star alpha * alpha = 1 := by
    have hentry := congrArg
      (fun M : BoundaryMatrix => M (0 : Fin 4) (0 : Fin 4)) hSSunitary.1
    rw [hscalar] at hentry
    simpa [Matrix.mul_apply, Fin.sum_univ_four] using hentry
  exact ⟨S, alpha, hS, hconj, hscalar, halphaUnit⟩

theorem exists_selfadjoint_involutive_grading_matrix
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    ∃ R : BoundaryMatrix,
      IsMatrixUnitary R ∧
      Rᴴ = R ∧
      R * R = 1 ∧
      ∀ X : BoundaryMatrix,
        gradingStarAlgEquiv N hclosed X = R * X * R := by
  obtain ⟨S, alpha, hS, hconj, hscalar, halphaUnit⟩ :=
    exists_unitary_grading_matrix_with_scalar_square N hclosed
  have halphaNe : alpha ≠ 0 := by
    intro halphaZero
    rw [halphaZero] at halphaUnit
    simp at halphaUnit
  obtain ⟨beta, hbetaPow⟩ :=
    IsAlgClosed.exists_pow_nat_eq (alpha⁻¹) (by norm_num : 0 < 2)
  have hnormSqAlpha : Complex.normSq alpha = 1 := by
    have hcast : (Complex.normSq alpha : ℂ) = 1 := by
      rw [Complex.normSq_eq_conj_mul_self]
      simpa using halphaUnit
    exact_mod_cast hcast
  have hnormSqAlphaInv : Complex.normSq alpha⁻¹ = 1 := by
    rw [Complex.normSq_inv, hnormSqAlpha]
    norm_num
  have hnormSqBetaMul :
      Complex.normSq beta * Complex.normSq beta = 1 := by
    have h := congrArg Complex.normSq hbetaPow
    simpa [pow_two, Complex.normSq_mul, hnormSqAlphaInv] using h
  have hnormSqBeta : Complex.normSq beta = 1 := by
    nlinarith [Complex.normSq_nonneg beta]
  have hbetaUnit : star beta * beta = 1 := by
    have hcast : (Complex.normSq beta : ℂ) = 1 := by
      exact_mod_cast hnormSqBeta
    rw [Complex.normSq_eq_conj_mul_self] at hcast
    simpa using hcast
  have hbetaUnitRight : beta * star beta = 1 := by
    simpa [mul_comm] using hbetaUnit
  have hbetaMul : beta * beta = alpha⁻¹ := by
    simpa [pow_two] using hbetaPow
  let R : BoundaryMatrix := beta • S
  have hRunitary : IsMatrixUnitary R := by
    constructor
    · rw [show Rᴴ = star beta • Sᴴ by
        simp only [R, Matrix.conjTranspose_smul]]
      calc
        (star beta • Sᴴ) * (beta • S) =
            (star beta * beta) • (Sᴴ * S) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 1 := by rw [hbetaUnit, hS.1]; simp
    · calc
        (beta • S) * (beta • S)ᴴ =
            (beta • S) * (star beta • Sᴴ) := by
              rw [Matrix.conjTranspose_smul]
        _ = (beta * star beta) • (S * Sᴴ) := by
          rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 1 := by rw [hbetaUnitRight, hS.2]; simp
  have hRsquare : R * R = 1 := by
    calc
      R * R = (beta * beta) • (S * S) := by
        simp only [R]
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
      _ = alpha⁻¹ • (alpha • (1 : BoundaryMatrix)) := by
        rw [hbetaMul, hscalar]
      _ = 1 := by
        simp only [smul_smul, inv_mul_cancel₀ halphaNe, one_smul]
  have hRstar : Rᴴ = R := by
    calc
      Rᴴ = Rᴴ * 1 := by rw [Matrix.mul_one]
      _ = Rᴴ * (R * R) := by rw [hRsquare]
      _ = (Rᴴ * R) * R := by simp only [mul_assoc]
      _ = R := by rw [hRunitary.1, Matrix.one_mul]
  have hRconj : ∀ X : BoundaryMatrix,
      gradingStarAlgEquiv N hclosed X = R * X * R := by
    intro X
    calc
      gradingStarAlgEquiv N hclosed X = S * X * Sᴴ := hconj X
      _ = R * X * Rᴴ := by
        simp only [R, Matrix.conjTranspose_smul]
        rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
          smul_smul, hbetaUnit, one_smul]
      _ = R * X * R := by rw [hRstar]
  exact ⟨R, hRunitary, hRstar, hRsquare, hRconj⟩

def involutionProjection (R : BoundaryMatrix) : BoundaryMatrix :=
  (1 / 2 : ℂ) • (1 + R)

theorem scalar_sandwich
    (a b : ℂ) (A X B : BoundaryMatrix) :
    (a • A) * X * (b • B) = (a * b) • (A * X * B) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul]
  rw [mul_comm]

theorem scalar_mul
    (a b : ℂ) (A B : BoundaryMatrix) :
    (a • A) * (b • B) = (a * b) • (A * B) := by
  rw [smul_mul_assoc, mul_smul_comm, smul_smul]

theorem involutionProjection_star
    {R : BoundaryMatrix} (hRstar : Rᴴ = R) :
    (involutionProjection R)ᴴ = involutionProjection R := by
  simp [involutionProjection, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_add, hRstar]

theorem involutionProjection_mul_self
    {R : BoundaryMatrix} (hRsquare : R * R = 1) :
    involutionProjection R * involutionProjection R =
      involutionProjection R := by
  rw [involutionProjection, scalar_mul]
  have hpoly : (1 + R) * (1 + R) =
      (2 : ℂ) • (1 + R) := by
    calc
      (1 + R) * (1 + R) = 1 + R + R + R * R := by
        noncomm_ring
      _ = 1 + R + R + 1 := by rw [hRsquare]
      _ = (2 : ℂ) • (1 + R) := by module
  rw [hpoly, smul_smul]
  norm_num

theorem one_sub_involutionProjection (R : BoundaryMatrix) :
    1 - involutionProjection R = (1 / 2 : ℂ) • (1 - R) := by
  rw [involutionProjection]
  module

theorem involutionProjection_cross_sum
    (R X : BoundaryMatrix) :
    involutionProjection R * X * (1 - involutionProjection R) +
        (1 - involutionProjection R) * X * involutionProjection R =
      (1 / 2 : ℂ) • (X - R * X * R) := by
  rw [one_sub_involutionProjection, involutionProjection,
    scalar_sandwich, scalar_sandwich]
  have hpoly :
      (1 + R) * X * (1 - R) + (1 - R) * X * (1 + R) =
        (2 : ℂ) • (X - R * X * R) := by
    calc
      (1 + R) * X * (1 - R) + (1 - R) * X * (1 + R) =
          (X - R * X * R) + (X - R * X * R) := by
            noncomm_ring
      _ = (2 : ℂ) • (X - R * X * R) := by module
  rw [← smul_add, hpoly, smul_smul]
  norm_num

theorem mem_starComplement_iff_grading_eq_neg
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N))
    (X : BoundaryMatrix) :
    X ∈ starComplement N ↔
      gradingStarAlgEquiv N hclosed X = -X := by
  constructor
  · exact gradingLinearEquiv_apply_complement N
  · intro hodd
    obtain ⟨A, hA, B, hB, hX⟩ :=
      exists_add_mem_hilbertSchmidtOrthogonal
        N.toSubalgebra.toSubmodule X
    change gradingLinearEquiv N X = -X at hodd
    rw [hX, gradingLinearEquiv_apply_add N hA hB] at hodd
    have htwoA : A + A = 0 := by
      calc
        A + A = (A - B) + (A + B) := by abel
        _ = -(A + B) + (A + B) := by rw [hodd]
        _ = 0 := neg_add_cancel _
    have hAzero : A = 0 := by
      ext i j
      apply add_self_eq_zero.mp
      exact congrArg (fun M : BoundaryMatrix => M i j) htwoA
    rw [hX, hAzero, zero_add]
    exact hB

theorem starComplement_eq_projection_cross
    (N : StarSubalgebra ℂ BoundaryMatrix)
    (hclosed : IsTernaryClosed (starComplement N)) :
    ∃ P : BoundaryMatrix,
      Pᴴ = P ∧
      P * P = P ∧
      ∀ X : BoundaryMatrix,
        X ∈ starComplement N ↔
          X = P * X * (1 - P) + (1 - P) * X * P := by
  obtain ⟨R, _hRunitary, hRstar, hRsquare, hRconj⟩ :=
    exists_selfadjoint_involutive_grading_matrix N hclosed
  refine ⟨involutionProjection R,
    involutionProjection_star hRstar,
    involutionProjection_mul_self hRsquare, ?_⟩
  intro X
  rw [mem_starComplement_iff_grading_eq_neg N hclosed X, hRconj X]
  constructor
  · intro hodd
    rw [involutionProjection_cross_sum, hodd]
    module
  · intro hcross
    rw [involutionProjection_cross_sum] at hcross
    have htwo := congrArg
      (fun Y : BoundaryMatrix => (2 : ℂ) • Y) hcross
    norm_num [smul_smul] at htwo
    have hxneg : X = -(R * X * R) := by
      apply add_left_cancel (a := X)
      simpa [two_smul, sub_eq_add_neg] using htwo
    have hneg := congrArg (fun Z : BoundaryMatrix => -Z) hxneg
    simpa using hneg.symm

theorem starComplementHull_exhaustive
    (N : StarSubalgebra ℂ BoundaryMatrix) :
    starComplementHull N = ⊥ ∨
      (∃ P : BoundaryMatrix,
        Pᴴ = P ∧
        P * P = P ∧
        P ≠ 0 ∧
        P ≠ 1 ∧
        ∀ X : BoundaryMatrix,
          X ∈ starComplementHull N ↔
            X = P * X * (1 - P) + (1 - P) * X * P) ∨
      starComplementHull N = ⊤ := by
  rcases starComplementHull_eq_self_or_top N with hself | htop
  · by_cases hzero : starComplement N = ⊥
    · left
      exact hself.trans hzero
    · right
      left
      have hclosed : IsTernaryClosed (starComplement N) := by
        rw [← hself]
        exact ternaryHull_closed (starComplement N)
      obtain ⟨P, hPstar, hPidem, hPmem⟩ :=
        starComplement_eq_projection_cross N hclosed
      have hPzero : P ≠ 0 := by
        intro hP
        apply hzero
        apply eq_bot_iff.mpr
        intro X hX
        have hXcross := (hPmem X).1 hX
        rw [hP] at hXcross
        simpa using hXcross
      have hPone : P ≠ 1 := by
        intro hP
        apply hzero
        apply eq_bot_iff.mpr
        intro X hX
        have hXcross := (hPmem X).1 hX
        rw [hP] at hXcross
        simpa using hXcross
      refine ⟨P, hPstar, hPidem, hPzero, hPone, ?_⟩
      intro X
      rw [hself]
      exact hPmem X
  · exact Or.inr (Or.inr htop)

/-- For every unitary stationary parent, the completed defect bimodule is
zero, a conjugate two-block off-diagonal pair, or the full matrix algebra. -/
theorem stationary_completeDefectBimodule_exhaustive
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) :
    completeDefectBimodule (stationaryBoundaryDefect V) = ⊥ ∨
      (∃ P : BoundaryMatrix,
        Pᴴ = P ∧
        P * P = P ∧
        P ≠ 0 ∧
        P ≠ 1 ∧
        ∀ X : BoundaryMatrix,
          X ∈ completeDefectBimodule (stationaryBoundaryDefect V) ↔
            X = P * X * (1 - P) + (1 - P) * X * P) ∨
      completeDefectBimodule (stationaryBoundaryDefect V) = ⊤ := by
  have hcomplete :
      completeDefectBimodule (stationaryBoundaryDefect V) =
        starComplementHull (stationaryCommonCommutant V) := by
    rw [completeDefectBimodule, starComplementHull, starComplement,
      stationary_defectSeed_eq_commutant_orthogonal V hV]
  rw [hcomplete]
  exact starComplementHull_exhaustive (stationaryCommonCommutant V)






end
end BoundaryV2
