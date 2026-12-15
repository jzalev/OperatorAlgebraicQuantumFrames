module
public import PartIVProjectedGramV2
public import PartIVMassV2
@[expose] public section

/-!
# Part IV · one stationary refinement and the revised structural consequences

This module supplies the composition-order bridge required by Part IV.0 of the
v2 challenge.  A single parent-window direction is inserted *before* the four
fixed Pauli branch actions.  The four child windows are consequently derived
as `K_μ V K_μ†`; they are not four independently supplied `U(4)` matrices.

The module also records the common-frame/central-phase covariance in the
barred superoperator representation and exposes the already proved general
Part-IV consequences without using the older `U * K_μ` parent-tuple shortcut.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

/-! ## IV.0(i) · one parent direction, then the four branch actions -/

section CommonStationaryRefinement

variable {ι ω : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]

/-- The child endpoint obtained by inserting the one stationary boundary
direction `V` before the fixed branch action `K`.

The order is

`(I ⊗ K) (I ⊗ V) (parent ⊗ I)`.

It is intentionally different from `recursiveChild V K parent`, whose order
is `(I ⊗ V) (I ⊗ K) (parent ⊗ I)` and whose relative cancels `K` completely.
-/
def commonStationaryChild
    (V K : Matrix ω ω ℂ) (parent : Matrix ι ι ℂ) :
    Matrix (ι × ω) (ι × ω) ℂ :=
  boundaryPrefix K * boundaryPrefix V * inheritedOperator parent

theorem commonStationaryChild_unitary
    {V K : Matrix ω ω ℂ} {parent : Matrix ι ι ℂ}
    (hV : IsMatrixUnitary V) (hK : IsMatrixUnitary K)
    (hparent : IsMatrixUnitary parent) :
    IsMatrixUnitary (commonStationaryChild V K parent) := by
  exact isMatrixUnitary_mul
    (isMatrixUnitary_mul (boundaryPrefix_unitary hK)
      (boundaryPrefix_unitary hV))
    (inheritedOperator_unitary hparent)

/-- Relative to the branch endpoint with no inserted direction, the one
stationary insertion is seen in branch `K` as `K V K†`. -/
theorem commonStationaryChild_relative
    (V K : Matrix ω ω ℂ) (parent : Matrix ι ι ℂ)
    (hparent : IsMatrixUnitary parent) :
    commonStationaryChild V K parent * (extendedBranch K parent)ᴴ =
      boundaryPrefix (K * V * Kᴴ) := by
  rw [commonStationaryChild, extendedBranch, Matrix.conjTranspose_mul]
  calc
    (boundaryPrefix K * boundaryPrefix V * inheritedOperator parent) *
        ((inheritedOperator parent)ᴴ * (boundaryPrefix K)ᴴ) =
      boundaryPrefix K * boundaryPrefix V *
        (inheritedOperator parent * (inheritedOperator parent)ᴴ) *
          (boundaryPrefix K)ᴴ := by simp only [mul_assoc]
    _ = boundaryPrefix K * boundaryPrefix V * (boundaryPrefix K)ᴴ := by
      rw [(inheritedOperator_unitary (ω := ω) hparent).2, mul_one]
    _ = boundaryPrefix (K * V * Kᴴ) := by
      rw [boundaryPrefix_adjoint, boundaryPrefix_mul, boundaryPrefix_mul]

/-- Once the parent and branch action are fixed, one stationary child endpoint
determines the inserted direction uniquely. -/
theorem commonStationaryChild_direction_unique
    [Nonempty ι]
    {V W K : Matrix ω ω ℂ} {parent : Matrix ι ι ℂ}
    (hK : IsMatrixUnitary K) (hparent : IsMatrixUnitary parent)
    (hchild : commonStationaryChild V K parent =
      commonStationaryChild W K parent) :
    V = W := by
  have hrelative := congrArg
    (fun child => child * (extendedBranch K parent)ᴴ) hchild
  rw [commonStationaryChild_relative V K parent hparent,
    commonStationaryChild_relative W K parent hparent] at hrelative
  have hconjugated : K * V * Kᴴ = K * W * Kᴴ :=
    boundaryPrefix_injective hrelative
  have hrecover (A : Matrix ω ω ℂ) :
      Kᴴ * (K * A * Kᴴ) * K = A := by
    calc
      Kᴴ * (K * A * Kᴴ) * K =
          (Kᴴ * K) * A * (Kᴴ * K) := by
            simp only [mul_assoc]
      _ = A := by rw [hK.1, one_mul, mul_one]
  calc
    V = Kᴴ * (K * V * Kᴴ) * K := (hrecover V).symm
    _ = Kᴴ * (K * W * Kᴴ) * K := by rw [hconjugated]
    _ = W := hrecover W

end CommonStationaryRefinement

/-- Part II now carries exactly one unitary direction at each parent.  This
local name is retained only to keep the IV.0 statements readable. -/
abbrev StationaryParentDirectionFamily := WindowUnitaryFamily

/-- Package all four child endpoints produced by one stationary insertion. -/
def commonStationaryFourChildren
    {k : ℕ} (V : WindowOperator)
    (parent : Matrix (FrameIndex k × FrameIndex k)
      (FrameIndex k × FrameIndex k) ℂ) :
    Fin 4 → Matrix
      ((FrameIndex k × FrameIndex k) × WindowIndex)
      ((FrameIndex k × FrameIndex k) × WindowIndex) ℂ :=
  fun μ => commonStationaryChild V (windowBranch μ) parent

theorem commonStationaryFourChildren_unitary
    {k : ℕ} (V : WindowOperator) (hV : IsMatrixUnitary V)
    (parent : Matrix (FrameIndex k × FrameIndex k)
      (FrameIndex k × FrameIndex k) ℂ)
    (hparent : IsMatrixUnitary parent) :
    ∀ μ, IsMatrixUnitary (commonStationaryFourChildren V parent μ) := by
  intro μ
  exact commonStationaryChild_unitary hV (windowBranch_unitary μ) hparent

/-- Equality of two complete four-child families forces equality of their one
inserted parent directions. -/
theorem commonStationaryFourChildren_direction_unique
    {k : ℕ} {V W : WindowOperator}
    {parent : Matrix (FrameIndex k × FrameIndex k)
      (FrameIndex k × FrameIndex k) ℂ}
    (hparent : IsMatrixUnitary parent)
    (hchildren : commonStationaryFourChildren V parent =
      commonStationaryFourChildren W parent) :
    V = W := by
  let _ : Nonempty (FrameIndex k × FrameIndex k) :=
    ⟨(origin k, origin k)⟩
  have hzero := congrFun hchildren 0
  exact commonStationaryChild_direction_unique
    (windowBranch_unitary 0) hparent hzero

@[simp] theorem stationaryFourWindowDirections_value
    (V : StationaryParentDirectionFamily)
    (k : ℕ) (w : Word k) (μ : Fin 4) :
    derivedChildWindow V k w μ =
      windowBranch μ * V.value k w * (windowBranch μ)ᴴ := rfl

/-- The temporal branch recovers the single parent direction, so the derived
four-window map is injective in its parent datum. -/
theorem stationaryFourWindowDirections_temporal
    (V : StationaryParentDirectionFamily) (k : ℕ) (w : Word k) :
    derivedChildWindow V k w 0 = V.value k w :=
  derivedChildWindow_temporal V k w

/-- In the existing recursive frame construction, the derived window
`K_μ V K_μ†` cancels only the adjacent `K_μ† K_μ`; the resulting endpoint is
exactly the common stationary child `(I⊗K_μ)(I⊗V)(parent⊗I)`. -/
theorem stationaryFourWindow_child_eq_commonStationaryChild
    (V : StationaryParentDirectionFamily)
    (k : ℕ) (w : Word k) (μ : Fin 4) :
    tensorCoordinates k
        (stationaryRefinementFrames V (k+1) (w, μ)) =
      commonStationaryChild (V.value k w) (windowBranch μ)
        (alignByPrescribedWindow V k w
          (stationaryRefinementFrames V k w)) := by
  rw [tensorCoordinates_stationaryRefinementFrames_succ]
  simp only [recursiveChild, extendedBranch, commonStationaryChild,
    stationaryFourWindowDirections_value]
  let parent : Matrix
      ((FrameIndex k × FrameIndex k) × WindowIndex)
      ((FrameIndex k × FrameIndex k) × WindowIndex) ℂ :=
    inheritedOperator (ω := WindowIndex)
      (alignByPrescribedWindow V k w
        (stationaryRefinementFrames V k w))
  calc
    boundaryPrefix
          (windowBranch μ * V.value k w * (windowBranch μ)ᴴ) *
        (boundaryPrefix (windowBranch μ) * parent) =
      boundaryPrefix
          ((windowBranch μ * V.value k w * (windowBranch μ)ᴴ) *
            windowBranch μ) * parent := by
        rw [← mul_assoc, boundaryPrefix_mul]
    _ = boundaryPrefix (windowBranch μ * V.value k w) * parent := by
      rw [show
          (windowBranch μ * V.value k w * (windowBranch μ)ᴴ) *
              windowBranch μ = windowBranch μ * V.value k w by
        calc
          (windowBranch μ * V.value k w * (windowBranch μ)ᴴ) *
              windowBranch μ =
            windowBranch μ * V.value k w *
              ((windowBranch μ)ᴴ * windowBranch μ) := by
                simp only [mul_assoc]
          _ = windowBranch μ * V.value k w := by
            rw [(windowBranch_unitary μ).1, mul_one]]
    _ = (boundaryPrefix (windowBranch μ) *
          boundaryPrefix (V.value k w)) * parent := by
      rw [boundaryPrefix_mul]
    _ = boundaryPrefix (windowBranch μ) *
        (boundaryPrefix (V.value k w) * parent) := by
      rw [mul_assoc]
    _ = _ := by simp only [parent, mul_assoc]

/-- The relative extracted by Part II is therefore the branch conjugate of
the one parent direction. -/
theorem stationaryFourWindow_actualRelative
    (V : StationaryParentDirectionFamily)
    (k : ℕ) (w : Word k) (μ : Fin 4) :
    actualBoundaryRelative
        (stationaryRefinementFrames V) k w μ =
      boundaryPrefix
        (windowBranch μ * V.value k w * (windowBranch μ)ᴴ) := by
  exact stationaryRefinement_actualRelative V k w μ

/-- The recursively generated family from the one parent direction is a
closed ensemble; frame unitarity and uniform inherited action are conclusions
of the stationary construction. -/
theorem stationaryFourWindowFrames_closed
    (V : StationaryParentDirectionFamily) :
    ClosedEnsembleFrameFamily
      (stationaryRefinementFrames V) :=
  stationaryRefinementFrames_closed V

/-- Left-to-right realization of the revised joint construction.  One
unitary direction is supplied at each parent (there is no branch index in
`V`); the recursively generated frame family is closed, and both the actual
relative and the recovered child alignment are the four branch conjugates of
that one value. -/
theorem stationaryParentDirections_realize_jointClosedEnsemble
    (V : StationaryParentDirectionFamily) :
    ∃ F : FrameFamily,
      ClosedEnsembleFrameFamily F ∧
      (∀ k w μ,
        actualBoundaryRelative F k w μ =
          boundaryPrefix
            (windowBranch μ * V.value k w * (windowBranch μ)ᴴ)) ∧
      (∀ k w μ,
        frameWindowAlignment F (k+1) (w, μ) =
          windowBranch μ * V.value k w * (windowBranch μ)ᴴ) := by
  refine ⟨stationaryRefinementFrames V,
    stationaryFourWindowFrames_closed V, ?_, ?_⟩
  · exact stationaryFourWindow_actualRelative V
  · intro k w μ
    exact stationaryRefinement_windowAlignment_succ
      V k w μ

/-- All four restrictions are a function of the same parent value. -/
theorem stationaryFourWindow_jointly_determined
    (V W : StationaryParentDirectionFamily)
    (k : ℕ) (w : Word k)
    (hparent : V.value k w = W.value k w) :
    ∀ μ : Fin 4,
      derivedChildWindow V k w μ = derivedChildWindow W k w μ := by
  intro μ
  simp only [stationaryFourWindowDirections_value, hparent]

/-! ### The same family in the `Fin 4` coordinates used by IV.1--IV.4 -/

/-- Reindex the four windows to the boundary carrier used by the defect
bimodule.  This is the actual one-parent domain for IV.1--IV.4. -/
def stationaryBoundaryFourWindow (V : BoundaryMatrix) : OneWindowTuple :=
  fun μ =>
    boundaryWindowBranch μ * V * (boundaryWindowBranch μ)ᴴ

theorem stationaryBoundaryFourWindow_unitary
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) :
    IsUnitaryOneWindowTuple (stationaryBoundaryFourWindow V) := by
  intro μ
  exact isMatrixUnitary_mul
    (isMatrixUnitary_mul (boundaryWindowBranch_unitary μ) hV)
    (isMatrixUnitary_adjoint (boundaryWindowBranch_unitary μ))

@[simp] theorem stationaryBoundaryFourWindow_temporal
    (V : BoundaryMatrix) :
    stationaryBoundaryFourWindow V 0 = V := by
  simp [stationaryBoundaryFourWindow, boundaryWindowBranch_temporal]

theorem stationaryBoundaryFourWindow_injective :
    Function.Injective stationaryBoundaryFourWindow := by
  intro U V h
  have h0 := congrFun h 0
  simpa only [stationaryBoundaryFourWindow_temporal] using h0

/-- Reindexing commutes with the jointly derived branch conjugation. -/
theorem stationaryBoundaryFourWindow_reindex
    (V : WindowOperator) (μ : Fin 4) :
    stationaryBoundaryFourWindow (windowToBoundary V) μ =
      windowToBoundary
        (windowBranch μ * V * (windowBranch μ)ᴴ) := by
  simp only [stationaryBoundaryFourWindow, boundaryWindowBranch,
    map_mul]
  rw [show
      (windowToBoundary (windowBranch μ))ᴴ =
        windowToBoundary ((windowBranch μ)ᴴ) by
      simp [windowToBoundary]]

/-- The defect family used downstream is now a function of one parent window,
not an ambient `U(4)^4` argument. -/
def stationaryBoundaryDefect (V : BoundaryMatrix) :
    (Fin 4 × Fin 4) → BoundaryDefect :=
  oneWindowDefect (stationaryBoundaryFourWindow V)

/-- All four restrictions of the same stationary parent, expressed in the
ordered Pauli coordinates used by the marked projectors. -/
def stationaryPauliFourWindow (V : BoundaryMatrix) : OneWindowTuple :=
  simultaneousFrameGauge windowPauliFrameᴴ (stationaryBoundaryFourWindow V)

@[simp] theorem stationaryPauliFourWindow_temporal (V : BoundaryMatrix) :
    stationaryPauliFourWindow V 0 = boundaryInPauliCoordinates V := by
  simp [stationaryPauliFourWindow, simultaneousFrameGauge, boundaryInPauliCoordinates]

def stationaryPauliDefect (V : BoundaryMatrix) :
    (Fin 4 × Fin 4) → BoundaryDefect :=
  oneWindowDefect (stationaryPauliFourWindow V)

/-- The Pauli-coordinate defects are the conjugated effects of the original
stationary defects. Both sides refer to the same outgoing parent direction. -/
theorem stationaryPauliDefect_intertwines
    (V : BoundaryMatrix) (p : Fin 4 × Fin 4) (X : BoundaryMatrix) :
    act (stationaryPauliDefect V p) (boundaryInPauliCoordinates X) =
      boundaryInPauliCoordinates (act (stationaryBoundaryDefect V p) X) := by
  simpa only [stationaryPauliDefect, stationaryBoundaryDefect, oneWindowDefect,
    actionNonclosure_apply, stationaryPauliFourWindow, simultaneousFrameGauge,
    boundaryInPauliCoordinates] using
    windowNonclosure_simultaneousFrameGauge windowPauliFrameᴴ
      (stationaryBoundaryFourWindow V p.1) (stationaryBoundaryFourWindow V p.2)
      X (isMatrixUnitary_adjoint windowPauliFrame_unitary)

/-- For the identity parent direction all four derived child windows are the
identity.  This is a consequence of the stationary conjugation rule, not a
separately chosen four-tuple. -/
@[simp] theorem stationaryBoundaryFourWindow_one (μ : Fin 4) :
    stationaryBoundaryFourWindow (1 : BoundaryMatrix) μ = 1 := by
  rw [stationaryBoundaryFourWindow, mul_one]
  exact (boundaryWindowBranch_unitary μ).2

/-- Hence the stationary identity direction has no boundary non-closure. -/
@[simp] theorem stationaryBoundaryDefect_one (p : Fin 4 × Fin 4) :
    stationaryBoundaryDefect (1 : BoundaryMatrix) p = 0 := by
  simp [stationaryBoundaryDefect, oneWindowDefect,
    actionNonclosureMatrix, actionPlaquetteMatrix, matrixPlaquette,
    barredUnitary_one]

/-- The corrected stationary family is not the older one-sided tuple
`V K_μ`.  Already at the identity direction the stationary family is
constant while the one-sided tuple contains the nontrivial branch matrices.
Consequently results proved only for `parentBoundaryBranchFamily` cannot be
transferred to the stationary family without a new proof. -/
theorem stationaryBoundaryFourWindow_one_ne_parentBoundaryBranchFamily_one :
    stationaryBoundaryFourWindow (1 : BoundaryMatrix) ≠
      parentBoundaryBranchFamily (1 : BoundaryMatrix) := by
  intro h
  have h1 := congrFun h 1
  have h00 := congrArg (fun M : BoundaryMatrix => M 0 0) h1
  norm_num [parentBoundaryBranchFamily, boundaryWindowBranch_eq_explicit,
    boundaryWindowBranchExplicit] at h00

/-! ## IV.0(ii)--(iii) · common-frame and central-phase covariance -/

/-- The coordinate change allowed in IV.0: one common frame conjugation and
one invisible central phase for each of the four implementing unitaries. -/
def stationaryCoordinateChange
    (F : BoundaryMatrix) (phase : Fin 4 → ℂ)
    (U : OneWindowTuple) : OneWindowTuple :=
  simultaneousFrameGauge F (centralPhaseTwist phase U)

theorem stationaryCoordinateChange_plaquette
    (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (phase : Fin 4 → ℂ)
    (hphase : ∀ μ, star (phase μ) * phase μ = 1)
    (U : OneWindowTuple) (μ ν : Fin 4) :
    matrixPlaquette
        (stationaryCoordinateChange F phase U μ)
        (stationaryCoordinateChange F phase U ν) =
      adjointAction F (matrixPlaquette (U μ) (U ν)) := by
  change matrixPlaquette
      (adjointAction F (centralPhaseTwist phase U μ))
      (adjointAction F (centralPhaseTwist phase U ν)) = _
  calc
    _ = adjointAction F
        (matrixPlaquette
          (centralPhaseTwist phase U μ)
          (centralPhaseTwist phase U ν)) :=
      matrixPlaquette_simultaneousFrameGauge F _ _ hF
    _ = adjointAction F (matrixPlaquette (U μ) (U ν)) := by
      exact congrArg (adjointAction F)
        (matrixPlaquette_centralPhaseTwist
          (phase μ) (phase ν) (hphase μ) (hphase ν) (U μ) (U ν))

theorem stationaryCoordinateChange_nonclosure
    (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (phase : Fin 4 → ℂ)
    (hphase : ∀ μ, star (phase μ) * phase μ = 1)
    (U : OneWindowTuple) (μ ν : Fin 4) (X : BoundaryMatrix) :
    windowNonclosure
        (stationaryCoordinateChange F phase U μ)
        (stationaryCoordinateChange F phase U ν)
        (adjointAction F X) =
      adjointAction F (windowNonclosure (U μ) (U ν) X) := by
  change windowNonclosure
      (adjointAction F (centralPhaseTwist phase U μ))
      (adjointAction F (centralPhaseTwist phase U ν))
      (adjointAction F X) = _
  calc
    _ = adjointAction F
        (windowNonclosure
          (centralPhaseTwist phase U μ)
          (centralPhaseTwist phase U ν) X) :=
      windowNonclosure_simultaneousFrameGauge F _ _ X hF
    _ = adjointAction F (windowNonclosure (U μ) (U ν) X) := by
      exact congrArg (adjointAction F)
        (windowNonclosure_centralPhaseTwist
          (phase μ) (phase ν) (hphase μ) (hphase ν) (U μ) (U ν) X)

theorem act_superoperator_mul
    (S T : BoundaryDefect) (X : BoundaryMatrix) :
    act (S * T) X = act S (act T X) := by
  apply Matrix.ext
  intro i j
  change ((S * T) *ᵥ vec X) (i, j) =
    (S *ᵥ (T *ᵥ vec X)) (i, j)
  rw [Matrix.mulVec_mulVec]

theorem act_boundaryMatrixUnit_entry
    (S : BoundaryDefect) (a b c d : Fin 4) :
    act S (E c d) a b = S (a, b) (c, d) := by
  have hvec : vec (E c d) = Pi.single (c, d) 1 := by
    ext p
    rcases p with ⟨i, j⟩
    simp [vec, E, Matrix.single_apply, Pi.single_apply, eq_comm]
  change (S *ᵥ vec (E c d)) (a, b) = S (a, b) (c, d)
  rw [hvec, Matrix.mulVec_single_one]
  rfl

/-- Matrix multiplication of barred actions is the `∘` composition in the
challenge.  This is the exact intertwining equation
`D₂ ∘ F̄ = F̄ ∘ D₁`. -/
theorem stationaryCoordinateChange_defect_intertwines
    (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (phase : Fin 4 → ℂ)
    (hphase : ∀ μ, star (phase μ) * phase μ = 1)
    (U : OneWindowTuple) (p : Fin 4 × Fin 4) :
    oneWindowDefect (stationaryCoordinateChange F phase U) p *
        barredUnitary F =
      barredUnitary F * oneWindowDefect U p := by
  apply Matrix.ext
  rintro ⟨a, b⟩ ⟨c, d⟩
  have hpoint := stationaryCoordinateChange_nonclosure F hF phase hphase U
    p.1 p.2 (E c d)
  have hcomposition :
      act
          (oneWindowDefect (stationaryCoordinateChange F phase U) p *
            barredUnitary F) (E c d) =
        act (barredUnitary F * oneWindowDefect U p) (E c d) := by
    rw [act_superoperator_mul, act_superoperator_mul]
    rw [barredUnitary_apply, barredUnitary_apply]
    rw [oneWindowDefect, actionNonclosure_apply,
      oneWindowDefect, actionNonclosure_apply]
    exact hpoint
  have hentry := congrArg (fun X : BoundaryMatrix => X a b) hcomposition
  simpa only [act_boundaryMatrixUnit_entry] using hentry

/-! ## Revised Part-IV certificate: general consequences used downstream -/

/-- The currently unconditional Part-IV structural package.  It records only
consequences already derived for an actual finite defect family; it does not
assert that an arbitrary ambient TRO signature is realized. -/
theorem revisedPartIV_structural_certificate
    {κ : Type*} [Fintype κ] (D : κ → BoundaryDefect) :
    IsTernaryClosed (completeDefectBimodule D) ∧
    (∀ A X B : BoundaryMatrix,
      A ∈ leftAlgebraSpace (completeDefectBimodule D) →
      X ∈ completeDefectBimodule D →
      B ∈ rightAlgebraSpace (completeDefectBimodule D) →
      A * X * B ∈ completeDefectBimodule D) := by
  exact ⟨completeDefectBimodule_closed D,
    fun A X B hA hX hB => completeDefect_bimodule_relation D hA hX hB⟩

/-- The ternary closure and bimodule relation applied to the defect family
actually generated by one arbitrary stationary parent direction. -/
theorem stationaryBoundaryDefect_structural_certificate
    (V : BoundaryMatrix) :
    IsTernaryClosed (completeDefectBimodule (stationaryBoundaryDefect V)) ∧
    (∀ A X B : BoundaryMatrix,
      A ∈ leftAlgebraSpace
          (completeDefectBimodule (stationaryBoundaryDefect V)) →
      X ∈ completeDefectBimodule (stationaryBoundaryDefect V) →
      B ∈ rightAlgebraSpace
          (completeDefectBimodule (stationaryBoundaryDefect V)) →
      A * X * B ∈ completeDefectBimodule
          (stationaryBoundaryDefect V)) := by
  exact revisedPartIV_structural_certificate (stationaryBoundaryDefect V)

/-- Before any derived spatial or sector projection, the positive quadratic
of the actual stationary four-window family acts on the complete
four-dimensional boundary carrier and therefore has four roots counted with
algebraic multiplicity. -/
theorem stationaryBoundaryQuadratic_root_count (V : BoundaryMatrix) :
    (oneWindowQuadratic (stationaryBoundaryFourWindow V)).charpoly.roots.card =
      4 := by
  exact oneWindowQuadratic_root_count (stationaryBoundaryFourWindow V)

/-- The unconditional package obtained from one arbitrary unitary parent
direction: four derived unitary children, the ternary-closed actual defect
bimodule, and the four-root full-boundary quadratic. -/
theorem stationaryPartIV_arbitrary_unitary_certificate
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) :
    IsUnitaryOneWindowTuple (stationaryBoundaryFourWindow V) ∧
      IsTernaryClosed
        (completeDefectBimodule (stationaryBoundaryDefect V)) ∧
      (oneWindowQuadratic
        (stationaryBoundaryFourWindow V)).charpoly.roots.card = 4 := by
  exact ⟨stationaryBoundaryFourWindow_unitary V hV,
    (stationaryBoundaryDefect_structural_certificate V).1,
    stationaryBoundaryQuadratic_root_count V⟩

/-- The spatial carrier used by the symbolic spectral problem has exactly
three complex dimensions; the corresponding positive quadratic has three
roots counted with algebraic multiplicity. -/
theorem revisedPartIV_three_root_certificate
    {κ : Type*} [Fintype κ] (X : κ → Operator (Fin 3)) :
    Module.finrank ℂ spatialPauliSpace = 3 ∧
    (quadraticDefectMatrix X).charpoly.roots.card = 3 := by
  exact ⟨spatialPauliSpace_finrank, quadraticDefectMatrix_root_count X⟩

/-- The IV.4 generator quadratic is invariant under the removed common scalar
and vanishes exactly on generators intertwining every selected defect sample. -/
theorem revisedPartIV_generator_certificate
    {κ L R : Type*}
    [Fintype κ] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (X : κ → Matrix L R ℂ)
    (HL : Matrix L L ℂ) (HR : Matrix R R ℂ) (a : ℂ) :
    generatorResponse X (HL + a • 1) (HR + a • 1) =
        generatorResponse X HL HR ∧
      (generatorResponse X HL HR = 0 ↔
        ∀ s, HL * X s = X s * HR) := by
  exact ⟨generatorResponse_common_scalar X HL HR a,
    generatorResponse_eq_zero_iff X HL HR⟩

end
end BoundaryV2




















