module
public import Solution.Parts
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ChallengeIV.IV5Derivative
public import PartV6DilationPlaquetteBalance
public import PartV6WindowCouplingResponse
public import PartV6ConditionalEventBalance
public import PartIVRank32CommonActionV2
public import EnsemblePartI
public import Mathlib.Analysis.Matrix.Spectrum
public import PartIIIFieldV2
public import PartIIIMetricFromHistoryV2
public import PartV6BuresFromTransitions
public import PartVRegionalCount
public import PartIVBosonicEnumerationV2
public import PartVStationaryMomentumDerivation
public import ChallengeIV.IV1Ordered
public import ChallengeIV.FaceGrams
public import ParentDerivedQuadratic
public import PartVOccurrenceRestriction
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import ChallengeIV.IV3Conjugate
public import PartV6LocalInertiaBranches
public import ParentDerivedActiveResolution
public import PartIVPhaseTableV2
public import NeutralResponse
public import ParentDerivedFullRank
public import PartIVImageV2
public import PartVCarrierDilationMatch
public import PartVIncidentInteraction
public import PartVForcedIncomingRestriction
@[expose] public section
/-!
# Solution

Operator-algebraic proofs expressed in the notation of Challenge.lean.
The mathematical exposition is given in Solution.md and the five parts under docs/Solution/.
-/
namespace PalomarChallenge

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder
 abbrev positionHilbert (I : Type) := lp (fun _ : I => ℂ) 2
 abbrev HSColumns (I : Type) := lp (fun _ : I => positionHilbert I) 2

def discreteBasis (I : Type) : HilbertBasis I ℂ (positionHilbert I) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩
 def initialIndex (I : Type) [Infinite I] : I := Classical.choice inferInstance
 def initialVector (I : Type) [Infinite I] : positionHilbert I :=
  discreteBasis I (initialIndex I)
 def initialSupport (I : Type) [Infinite I] : Submodule ℂ (positionHilbert I) :=
  ℂ ∙ initialVector I

def outerColumns {I : Type} (x y : positionHilbert I) : HSColumns I :=
  ⟨fun j => star (y j) • x, by apply ((lp.memℓp y).norm.const_mul ‖x‖).mono; intro j; simp [norm_smul, mul_comm]⟩
 def supportedColumns {I : Type} (S : Submodule ℂ (positionHilbert I)) : Submodule ℂ (HSColumns I) :=
  (Submodule.span ℂ {X | ∃ x ∈ S, ∃ y ∈ S, X = outerColumns x y}).topologicalClosure
 instance {I : Type} (S : Submodule ℂ (positionHilbert I)) :
    CompleteSpace (supportedColumns S) :=
  Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
 def compression {I : Type} (S : Submodule ℂ (positionHilbert I)) :=
  (supportedColumns S).starProjection
 def compatible {I : Type} (S : Submodule ℂ (positionHilbert I)) (U V : HSColumns I ≃ₗᵢ[ℂ] HSColumns I) : Prop :=
  compression S * V.toContinuousLinearEquiv.toContinuousLinearMap * compression S =
    compression S * U.toContinuousLinearEquiv.toContinuousLinearMap * compression S

def completionEnsemble {I : Type} (S : Submodule ℂ (positionHilbert I)) (U : HSColumns I ≃ₗᵢ[ℂ] HSColumns I) := {V | compatible S U V}
 def globalCorner (I : Type) [Infinite I] : HSColumns I →L[ℂ] HSColumns I :=
  InnerProductSpace.rankOne ℂ
    (outerColumns (initialVector I) (initialVector I))
    (outerColumns (initialVector I) (initialVector I))
 def globalSnapshot {I : Type} (ρ : HSColumns I →L[ℂ] HSColumns I) (_ : ℕ) := ρ
section Ambient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 def forwardSupport (S : Submodule ℂ H) (V : H ≃ₗᵢ[ℂ] H) : Submodule ℂ H :=
  S ⊔ S.map (V : H →ₗ[ℂ] H)

def innovation (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H) : S →L[ℂ] H :=
  ((1 - S.starProjection).comp V.toContinuousLinearEquiv.toContinuousLinearMap).comp
    S.subtypeL
 structure RealizedAdvance (S : Submodule ℂ H) [FiniteDimensional ℂ S] where
  direction : H ≃ₗᵢ[ℂ] H
  inherit : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H)
  onSupport : ∀ A, (inherit A).comp S.subtypeL = S.subtypeL.comp A
  transport : ∀ A,
    direction.toContinuousLinearEquiv.toContinuousLinearMap.comp (inherit A) =
      (inherit A).comp direction.toContinuousLinearEquiv.toContinuousLinearMap
  advancing : innovation S direction ≠ 0
end Ambient

section AdvanceInterface
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Submodule ℂ H} [FiniteDimensional ℂ S]

/-- MD G002/G003: expose the same inherited action to the original WholeFrameStep API. -/
def RealizedAdvance.sourceStep (r : RealizedAdvance S) : BoundaryV2.WholeFrameStep S r.direction :=
  ⟨r.inherit,r.onSupport,r.transport⟩

/-- The positive innovation scale is obtained by the original inherited-action theorem. -/
theorem realized_advance_positive_gram (r : RealizedAdvance S) :
    ∃ c : ℝ, 0 < c ∧ (innovation S r.direction).adjoint.comp (innovation S r.direction) =
      (c : ℂ) • ContinuousLinearMap.id ℂ S :=
  r.sourceStep.positive_gram r.advancing

/-- The original support-growth theorem applies to each realized advance. -/
theorem realized_advance_doubles (r : RealizedAdvance S) :
    Module.finrank ℂ (forwardSupport S r.direction) = 2 * Module.finrank ℂ S :=
  r.sourceStep.doubles r.advancing
end AdvanceInterface

 structure FiniteSupport (I : Type) where
  space : Submodule ℂ (positionHilbert I)
  finite : FiniteDimensional ℂ space
attribute [instance] FiniteSupport.finite
/-- MD G003. The support advance on a finite subspace of the ambient space. -/ abbrev SupportAdvance {I : Type} (S : FiniteSupport I) := RealizedAdvance S.space

abbrev Operator (ι : Type) := Matrix ι ι ℂ

abbrev Superoperator (ι : Type) := Matrix (ι × ι) (ι × ι) ℂ

section Coordinates
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def E (a b : ι) : Operator ι := Matrix.single a b 1

def T (α β : ι × ι) : Superoperator ι := Matrix.single α β 1

def vec (X : Operator ι) (a : ι × ι) : ℂ := X a.1 a.2

def act (F : Superoperator ι) (X : Operator ι) : Operator ι :=
  fun a b => (F *ᵥ vec X) (a,b)

def pairing (A B : Operator ι) : ℂ := Matrix.trace (Aᴴ * B)

def rawOuter (A B : Operator ι) : Superoperator ι :=
  Matrix.vecMulVec (vec A) (star (vec B))

def twoSided (A B : Operator ι) : Superoperator ι := A ⊗ₖ Bᵀ

def leftAction (A : Operator ι) : Superoperator ι := twoSided A 1

def adjointAction (U X : Operator ι) : Operator ι := U * X * Uᴴ

def IsMatrixUnitary (U : Operator ι) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1

def IsProjection (C : Operator ι) : Prop := Cᴴ = C ∧ C * C = C
end Coordinates

section ProjectionCoordinates
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- MD D008. Linear action of an operator-space matrix. -/
def linearAct (F : Superoperator ι) : Operator ι →ₗ[ℂ] Operator ι where
  toFun := act F
  map_add' X Y := by ext a b; exact congrFun (Matrix.mulVec_add F (vec X) (vec Y)) (a,b)
  map_smul' c X := by ext a b; exact congrFun (Matrix.mulVec_smul F c (vec X)) (a,b)
/-- MD D025. A self-adjoint idempotent whose linear-action range is S. -/
def IsProjectionOnto (S : Submodule ℂ (Operator ι)) (C : Superoperator ι) : Prop :=
  IsProjection C ∧ (linearAct C).range = S

theorem coordinate_action_range (C : Superoperator ι) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C).range =
      (linearAct C).range.map (BoundaryV2.liouvilleCoordinates ι).toLinearMap := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨act C ((BoundaryV2.liouvilleCoordinates ι).symm y),
      ⟨(BoundaryV2.liouvilleCoordinates ι).symm y, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨z, rfl⟩, rfl⟩
    exact ⟨BoundaryV2.liouvilleCoordinates ι z, rfl⟩

theorem coordinate_projection (C : Superoperator ι) (hC : IsProjection C) :
    IsStarProjection ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C) := by
  constructor
  · change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C * (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C = _
    rw [← map_mul, hC.2]
  · change star ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C) = _
    rw [← map_star]
    exact congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) hC.1

/-- MD D025. Every operator subspace has exactly one orthogonal projector. -/
theorem exists_unique_projection (S : Submodule ℂ (Operator ι)) :
    ∃! C : Superoperator ι, IsProjectionOnto S C := by
  let L := BoundaryV2.liouvilleCoordinates ι
  let T := S.map L.toLinearMap
  let C : Superoperator ι := (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)).symm T.starProjection
  have hC : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C = T.starProjection :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)).apply_symm_apply _
  have projection : IsProjection C := by
    constructor
    · apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)).injective
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) (star C) = (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C
      rw [map_star, hC]
      exact isSelfAdjoint_starProjection T
    · apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)).injective
      rw [map_mul]
      change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C *
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C =
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C
      rw [hC]
      exact T.isIdempotentElem_starProjection
  have range : (linearAct C).range = S := by
    apply Submodule.map_injective_of_injective L.injective
    rw [← coordinate_action_range, hC, Submodule.range_starProjection]
  refine ⟨C, ⟨projection, range⟩, ?_⟩
  intro D hD
  apply (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)).injective
  apply ContinuousLinearMap.IsStarProjection.ext
    (coordinate_projection D hD.1) (coordinate_projection C projection)
  rw [coordinate_action_range, coordinate_action_range, hD.2, range]

/-- MD D025. The uniquely determined orthogonal projector onto S. -/
def opProjection (S : Submodule ℂ (Operator ι)) : Superoperator ι :=
  Classical.choose (exists_unique_projection S).exists

theorem opProjection_spec (S : Submodule ℂ (Operator ι)) :
    IsProjectionOnto S (opProjection S) :=
  Classical.choose_spec (exists_unique_projection S).exists

theorem opProjection_eq (S : Submodule ℂ (Operator ι)) (C : Superoperator ι)
    (hC : IsProjectionOnto S C) : opProjection S = C :=
  ((exists_unique_projection S).unique (opProjection_spec S) hC)

theorem opProjection_coordinates (S : Submodule ℂ (Operator ι)) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) (opProjection S) =
      (S.map (BoundaryV2.liouvilleCoordinates ι).toLinearMap).starProjection := by
  apply ContinuousLinearMap.IsStarProjection.ext
    (coordinate_projection _ (opProjection_spec S).1) isStarProjection_starProjection
  rw [coordinate_action_range, (opProjection_spec S).2, Submodule.range_starProjection]
end ProjectionCoordinates

def FrameIndex : ℕ → Type | 0 => Unit | k+1 => FrameIndex k × Fin 2

def Word : ℕ → Type | 0 => Unit | k+1 => Word k × Fin 4

instance frameFintype : (k : ℕ) → Fintype (FrameIndex k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := frameFintype k; inferInstanceAs (Fintype (FrameIndex k × Fin 2))

instance wordFintype : (k : ℕ) → Fintype (Word k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := wordFintype k; inferInstanceAs (Fintype (Word k × Fin 4))

instance frameDecidable : (k : ℕ) → DecidableEq (FrameIndex k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := frameDecidable k; inferInstanceAs (DecidableEq (FrameIndex k × Fin 2))

instance wordDecidable : (k : ℕ) → DecidableEq (Word k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := wordDecidable k; inferInstanceAs (DecidableEq (Word k × Fin 4))

def origin : (k : ℕ) → FrameIndex k | 0 => () | k+1 => (origin k, 0)

def pauli : Fin 4 → Operator (Fin 2) :=
  ![1, !![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]]

def pauliLine (μ : Fin 4) : Superoperator (Fin 2) :=
  (2 : ℂ)⁻¹ • rawOuter (pauli μ) (pauli μ)

def Q : (k : ℕ) → Word k → Operator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => Q k j ⊗ₖ pauli μ

def frameElement (k : ℕ) (j : Word k) := rawOuter (Q k j) (Q k j)

def frameCorner (k : ℕ) (j : Word k) := ((2 : ℂ)^k)⁻¹ • frameElement k j

def zeroExtend (ι : Type) [Fintype ι] [DecidableEq ι] :
    Operator ι →ₗ[ℂ] Operator (ι × Fin 2) := BoundaryV2.zeroExtend ι

def prefixHistory : (k : ℕ) → Word k → Submodule ℂ (Operator (FrameIndex k))
  | 0, j => ℂ ∙ Q 0 j
  | k+1, (j,μ) => (prefixHistory k j).map (zeroExtend (FrameIndex k)) ⊔
      ℂ ∙ Q (k+1) (j,μ)

def piHistory (k : ℕ) (j : Word k) := opProjection (prefixHistory k j)

def historyEntropy (k : ℕ) (j : Word k) : ℝ := Real.log (piHistory k j).rank

abbrev WindowIndex := Fin 2 × Fin 2

abbrev WindowOperator := Superoperator (Fin 2)

abbrev WindowHilbert := EuclideanSpace ℂ WindowIndex

abbrev ParentDirections := (k : ℕ) → Word k → WindowOperator

def UnitaryDirections (V : ParentDirections) : Prop :=
  ∀ k j, IsMatrixUnitary (V k j)

def windowLeft (μ : Fin 4) : WindowOperator := leftAction (pauli μ)

def recordedBlock (V : WindowOperator) (μ : Fin 4) : WindowOperator :=
  (windowLeft μ)ᴴ * pauliLine μ * V

def closedDilation (V : WindowOperator) : Operator (Fin 4 × WindowIndex) :=
  fun (μ,a) (ν,b) => ((windowLeft μ)ᴴ * pauliLine (μ-ν) * V) a b

def dilationBlock (D : Operator (Fin 4 × WindowIndex)) (μ ν : Fin 4) : WindowOperator := fun a b => D (μ,a) (ν,b)

def measurementEffect (V : WindowOperator) (μ : Fin 4) : WindowOperator :=
  (recordedBlock V μ)ᴴ * recordedBlock V μ

def appendWord {k : ℕ} (j : Word k) : (n : ℕ) → Word n → Word (k+n)
  | 0, _ => j
  | n+1, (η,μ) => (appendWord j n η, μ)

def continuation (V : ParentDirections) (k : ℕ) (j : Word k) :
    (n : ℕ) → Word n → WindowOperator
  | 0, _ => 1
  | n+1, (η,μ) => recordedBlock (V (k+n) (appendWord j n η)) μ *
      continuation V k j n η

def omegaBlock (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η ξ : Word n) : WindowOperator :=
  continuation V k j n η * pauliLine 0 * (continuation V k j n ξ)ᴴ

def Omega (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) : Operator (Word n × WindowIndex) := fun (η,a) (ξ,b) => omegaBlock V k j n η ξ a b

def historyWeight (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) : ℝ := (Matrix.trace (omegaBlock V k j n η η)).re

def conditionalRecord (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) : WindowOperator :=
  ((historyWeight V k j n η : ℂ)⁻¹) • omegaBlock V k j n η η

/-- Identifies the compact binary indices with the original recursive indices. -/
def frameSourceEquiv : (k : ℕ) → FrameIndex k ≃ BoundaryV2.FrameIndex k
  | 0 => Equiv.refl _
  | k+1 => Equiv.prodCongr (frameSourceEquiv k) (Equiv.refl _)
/-- Identifies the compact history labels with the original recursive labels. -/
def wordSourceEquiv : (k : ℕ) → Word k ≃ BoundaryV2.Word k
  | 0 => Equiv.refl _
  | k+1 => Equiv.prodCongr (wordSourceEquiv k) (Equiv.refl _)

/-- Express an original unitary family in the compact history coordinates. -/
def compactWindowFamily (W : BoundaryV2.WindowUnitaryFamily) : ParentDirections :=
  fun k j => W.value k (wordSourceEquiv k j)

/-- The original family's stored unitarity proof supplies the compact requirement. -/
theorem compactWindowFamily_unitary (W : BoundaryV2.WindowUnitaryFamily) :
    UnitaryDirections (compactWindowFamily W) :=
  fun k j => W.unitary k (wordSourceEquiv k j)

/-- Convert a compact family and its proved unitarity to the original family type. -/
def sourceWindowFamily (V : ParentDirections) (hV : UnitaryDirections V) :
    BoundaryV2.WindowUnitaryFamily where
  value k j := V k ((wordSourceEquiv k).symm j)
  unitary k j := hV k ((wordSourceEquiv k).symm j)

theorem sourceWindowFamily_value (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    (sourceWindowFamily V hV).value k (wordSourceEquiv k j) = V k j := by
  simp only [sourceWindowFamily, Equiv.symm_apply_apply]

/-- Concatenation agrees under the single shared history-index identification. -/
theorem appendWord_source {k : ℕ} (j : Word k) (n : ℕ) (η : Word n) :
    wordSourceEquiv (k+n) (appendWord j n η) =
      PartVHistoryConsistency.append k n (wordSourceEquiv k j) (wordSourceEquiv n η) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases η with ⟨η,μ⟩
    change (wordSourceEquiv (k+n) (appendWord j n η),μ) =
      (PartVHistoryConsistency.append k n (wordSourceEquiv k j) (wordSourceEquiv n η),μ)
    rw [ih]
/-- MD C025: transport the original count through the coordinate identification. -/
theorem frame_card (k : ℕ) : Fintype.card (FrameIndex k) = 2^k :=
  (Fintype.card_congr (frameSourceEquiv k)).trans (BoundaryV2.frame_card k)
/-- MD G007 counting clause, without asserting the remaining realization clauses. -/
theorem word_card (k : ℕ) : Fintype.card (Word k) = 4^k :=
  (Fintype.card_congr (wordSourceEquiv k)).trans (BoundaryV2.word_card k)
/-- MD C026: direct original Pauli projection product. -/
theorem pauliLine_product (μ ν : Fin 4) : pauliLine μ * pauliLine ν = if μ = ν then pauliLine μ else 0 := BoundaryV2.pauliLine_product μ ν
/-- MD C026: direct original complete Pauli resolution. -/
theorem pauliLine_sum : (∑ μ, pauliLine μ) = 1 := BoundaryV2.pauliLine_sum

/-- The compact recording block is the original branch in the receiving frame. -/
theorem recordedBlock_source (V : ChallengeIV.U4) (μ : Fin 4) :
    recordedBlock (V : WindowOperator) μ = PartVPropagation.branchStep V μ := by
  change ((windowLeft μ)ᴴ * pauliLine μ) * (V : WindowOperator) =
    (windowLeft μ)ᴴ * (pauliLine μ * (V : WindowOperator))
  exact Matrix.mul_assoc _ _ _

/-- The compact continuation is the original path from the same selected parent. -/
theorem continuation_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    continuation V k j n η = PartVPropagation.path
      (PartVHistoryConsistency.rooted (sourceWindowFamily V hV) k (wordSourceEquiv k j))
      n (wordSourceEquiv n η) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases η with ⟨η,μ⟩
    change recordedBlock (V (k+n) (appendWord j n η)) μ * continuation V k j n η =
      PartVPropagation.branchStep
        (PartVPropagation.parent
          (PartVHistoryConsistency.rooted (sourceWindowFamily V hV) k (wordSourceEquiv k j))
          n (wordSourceEquiv n η)) μ * _
    rw [ih]
    congr 1
    rw [PartVHistoryConsistency.rooted_parent]
    rw [← appendWord_source]
    simpa only [PartVPropagation.parent, sourceWindowFamily, Equiv.symm_apply_apply] using recordedBlock_source
      (PartVPropagation.parent (sourceWindowFamily V hV) (k+n)
        (wordSourceEquiv (k+n) (appendWord j n η))) μ

def recordSourceEquiv (n : ℕ) :
    Word n × WindowIndex ≃ BoundaryV2.Word n × ChallengeIV.Index :=
  Equiv.prodCongr (wordSourceEquiv n) (Equiv.refl _)

/-- Omega is the already generated coherent state, with only its indices identified. -/
theorem Omega_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) :
    Omega V k j n = (PartVGeneratedState.state
      (PartVHistoryConsistency.rooted (sourceWindowFamily V hV) k (wordSourceEquiv k j)) n).submatrix
        (recordSourceEquiv n) (recordSourceEquiv n) := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  change (continuation V k j n η * pauliLine 0 * (continuation V k j n ξ)ᴴ) a b = _
  rw [continuation_source V hV, continuation_source V hV]
  rfl

/-- Positivity is obtained from the original generated state, not supplied as a premise. -/
theorem Omega_positive (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) : (Omega V k j n).PosSemidef := by
  rw [Omega_source V hV]
  exact (PartVGeneratedState.state_positive _ _).submatrix _

/-- Normalization is the original generated-state trace theorem under reindexing. -/
theorem Omega_trace (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) : Matrix.trace (Omega V k j n) = 1 := by
  rw [Omega_source V hV]
  exact ((recordSourceEquiv n).sum_comp (fun i =>
    PartVGeneratedState.state
      (PartVHistoryConsistency.rooted (sourceWindowFamily V hV) k (wordSourceEquiv k j)) n i i)).trans
        (PartVGeneratedState.state_trace _ _)

/-- The original rank-one coherent state is retained by the coordinate identification. -/
theorem Omega_rank_one (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) : (Omega V k j n).rank = 1 := by
  rw [Omega_source V hV, Matrix.rank_submatrix]
  exact PartVGeneratedState.state_rank _ _

/-- The compact matrix is the original closed dilation with block indices flattened. -/
theorem closedDilation_source (V : ChallengeIV.U4) :
    closedDilation (V : WindowOperator) = PartVClosedWindowGenerator.closed V := by
  rw [PartVClosedWindowGenerator.actual_closed]
  ext ⟨μ,a⟩ ⟨ν,b⟩
  simp only [PartVClosedWindowGenerator.flatten, PartVClosedStep.closed,
    PartVClosedStep.alignment, Matrix.diagonal_mul, WindowPauliDilation.closed,
    WindowPauliDilation.parent, Matrix.mul_diagonal, BoundaryV2.measurementDilation]
  change (((windowLeft μ)ᴴ * pauliLine (μ-ν)) * (V : WindowOperator)) a b =
    ((windowLeft μ)ᴴ * (pauliLine (μ-ν) * (V : WindowOperator))) a b
  rw [Matrix.mul_assoc]

/-- MD G008: apply the original unitary dilation and blank-register block theorems. -/
theorem closed_dilation (V : WindowOperator) (hV : IsMatrixUnitary V) :
    IsMatrixUnitary (closedDilation V) ∧
      ∀ μ, dilationBlock (closedDilation V) μ 0 = recordedBlock V μ := by
  let U : ChallengeIV.U4 := ⟨V,hV⟩
  constructor
  · rw [closedDilation_source U]
    exact PartVStationaryMomentumDerivation.actual_closed_unitary U
  · intro μ
    rw [closedDilation_source U, PartVClosedWindowGenerator.actual_closed]
    exact (PartVClosedStep.blank_step U μ).trans (recordedBlock_source U μ).symm

theorem measurementEffect_source (V : ChallengeIV.U4) (μ : Fin 4) :
    measurementEffect (V : WindowOperator) μ = RotatedRecordBaskets.ball V μ := by
  rw [measurementEffect, recordedBlock_source, PartVPropagation.branchStep_gram,
    RotatedRecordBaskets.input_effect]

/-- MD C028: the original rotated effects give the complete sharp measurement. -/
theorem measurement_completeness (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (∀ μ, measurementEffect V μ = Vᴴ * pauliLine μ * V ∧
      (measurementEffect V μ).PosSemidef ∧ IsProjection (measurementEffect V μ)) ∧
      (∑ μ, measurementEffect V μ) = 1 := by
  let U : ChallengeIV.U4 := ⟨V,hV⟩
  constructor
  · intro μ
    refine ⟨?_,Matrix.posSemidef_conjTranspose_mul_self (recordedBlock V μ),?_⟩
    · rw [measurementEffect_source U]
      simp only [RotatedRecordBaskets.ball, ChallengeIV.coordinates, BoundaryV2.adjointAction,
        Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rfl
    · rw [measurementEffect_source U]
      exact ⟨RotatedRecordBaskets.ball_star U μ,
        by simpa using RotatedRecordBaskets.ball_product U μ μ⟩
  · change (∑ μ, measurementEffect (U : WindowOperator) μ) = 1
    simp_rw [measurementEffect_source U]
    exact RotatedRecordBaskets.ball_sum U

/-- MD D040. The four child directions of the actual parent window. -/
def childWindow (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  windowLeft μ * V k j * (windowLeft μ)ᴴ

def barred {ι : Type} (U : Operator ι) : Superoperator ι := twoSided U Uᴴ
def plaquette {ι : Type} [Fintype ι] (U V : Operator ι) : Operator ι := U * V * Uᴴ * Vᴴ
def curvature {ι : Type} [Fintype ι] (U V : Operator ι) : Superoperator ι :=
  barred U * barred V - barred V * barred U
def plaquetteDefect {ι : Type} [Fintype ι] [DecidableEq ι] (U V : Operator ι) : Superoperator ι :=
  barred (plaquette U V) - 1
def windowPlaquette (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  plaquette (childWindow V k j μ) (childWindow V k j ν)
def windowCurvature (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  curvature (childWindow V k j μ) (childWindow V k j ν)
def windowDefect (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  plaquetteDefect (childWindow V k j μ) (childWindow V k j ν)

/-- Only bundles the already proved unitary parent value for the original IV interface. -/
def sourceParent (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) : ChallengeIV.U4 :=
  ⟨V k j, hV k j⟩

theorem childWindow_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    childWindow V k j μ = ChallengeIV.child (sourceParent V hV k j) μ := rfl

theorem childWindow_unitary (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) : IsMatrixUnitary (childWindow V k j μ) :=
  ChallengeIV.child_unitary (sourceParent V hV k j) μ

theorem windowDefect_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    windowDefect V k j μ ν = ChallengeIV.defect (sourceParent V hV k j) μ ν := rfl

theorem windowCurvature_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    windowCurvature V k j μ ν = ChallengeIV.orderedCurvature (sourceParent V hV k j) μ ν := rfl

/-- S.IV.3(i), The defect and curvature generate the same space: the actual factor identity. -/
theorem window_defect_factor (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    windowDefect V k j μ ν = windowCurvature V k j μ ν *
      (barred (childWindow V k j μ))ᴴ * (barred (childWindow V k j ν))ᴴ :=
  ChallengeIV.actual_defect_factor (sourceParent V hV k j) μ ν

/-- Main-theorem common-image clause, directly from S.IV's ordered curvature proof. -/
theorem window_defect_curvature_same_range (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    (linearAct (windowDefect V k j μ ν)).range =
      (linearAct (windowCurvature V k j μ ν)).range := by
  ext X
  exact Set.ext_iff.mp (ChallengeIV.defect_curvature_same_range
    (sourceParent V hV k j) μ ν) X

abbrev Matrix32 := Matrix (Fin 3) (Fin 2) ℂ
abbrev Unit32 := Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
def action32 (G : Unit32) (X : Matrix32) : Matrix32 :=
  (G.1 : Operator (Fin 3)) * X * (G.2 : Operator (Fin 2))ᴴ
def pairing32 (X Y : Matrix32) : ℂ := Matrix.trace (Xᴴ * Y)
theorem action32_one (X : Matrix32) : action32 1 X = X := by simp [action32, Matrix.one_mul, Matrix.mul_one]
theorem action32_mul (G H : Unit32) (X : Matrix32) : action32 (G*H) X = action32 G (action32 H X) := by
  simp only [action32, Prod.fst_mul, Prod.snd_mul, Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- MD G017. The left-right unitary action as a complex-linear equivalence. -/ def action32Equiv (G : Unit32) : Matrix32 ≃ₗ[ℂ] Matrix32 where
  toFun := action32 G
  map_add' X Y := by simp [action32, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X := by simp [action32, Matrix.mul_smul, Matrix.smul_mul]
  invFun := action32 G⁻¹
  left_inv X := (action32_mul G⁻¹ G X).symm.trans (by rw [inv_mul_cancel, action32_one])
  right_inv X := (action32_mul G G⁻¹ X).symm.trans (by rw [mul_inv_cancel, action32_one])
/-- MD G017. Group representation defined by the left-right action on 3-by-2 matrices. -/
def representation32 : Unit32 →* (Matrix32 ≃ₗ[ℂ] Matrix32) where
  toFun := action32Equiv
  map_one' := LinearEquiv.ext action32_one
  map_mul' G H := LinearEquiv.ext (action32_mul G H)
abbrev Faithful32 := Unit32 ⧸ representation32.ker

abbrev SMProduct := Matrix.specialUnitaryGroup (Fin 3) ℂ ×
  Matrix.specialUnitaryGroup (Fin 2) ℂ × unitary ℂ
def smAction (g : SMProduct) (X : Matrix32) : Matrix32 :=
  (g.2.2 : ℂ) • ((g.1 : Operator (Fin 3)) * X * (g.2.1 : Operator (Fin 2))ᴴ)

/-- Reassociate the three unchanged factors to the original source convention. -/
def sourceCoverEquiv : SMProduct ≃* ChallengeIV.Rank32CoverGroup where
  toFun g := ((g.1,g.2.1),g.2.2)
  invFun g := (g.1.1,g.1.2,g.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def smPair : SMProduct →* Unit32 :=
  ChallengeIV.rank32CoverPair.comp sourceCoverEquiv.toMonoidHom

/-- The phase-scaled action is the original unitary-pair action. -/
theorem smAction_source (g : SMProduct) (X : Matrix32) :
    smAction g X = action32 (smPair g) X := by
  change _ = (((g.2.2 : ℂ) • (1 : Operator (Fin 3))) * (g.1 : Operator (Fin 3))) * X *
    (g.2.1 : Operator (Fin 2))ᴴ
  simp only [smAction, Matrix.smul_mul, Matrix.one_mul]

def smActionEquiv (g : SMProduct) : Matrix32 ≃ₗ[ℂ] Matrix32 where
  toFun := smAction g
  map_add' X Y := by
    simp only [smAction_source]
    exact (action32Equiv (smPair g)).map_add X Y
  map_smul' a X := by
    simp only [smAction_source]
    exact (action32Equiv (smPair g)).map_smul a X
  invFun := smAction g⁻¹
  left_inv X := by
    simp only [smAction_source, map_inv]
    exact (action32Equiv (smPair g)).left_inv X
  right_inv X := by
    simp only [smAction_source, map_inv]
    exact (action32Equiv (smPair g)).right_inv X

def smRepresentation : SMProduct →* (Matrix32 ≃ₗ[ℂ] Matrix32) where
  toFun := smActionEquiv
  map_one' := by
    apply LinearEquiv.ext
    intro X
    change smAction 1 X = X
    rw [smAction_source, map_one]
    exact ChallengeIV.rectangularAction_one X
  map_mul' g h := by
    apply LinearEquiv.ext
    intro X
    change smAction (g*h) X = smAction g (smAction h X)
    simp only [smAction_source, map_mul]
    exact ChallengeIV.rectangularAction_mul _ _ _ _ X

theorem smRepresentation_source (g : SMProduct) :
    smRepresentation g = representation32 (smPair g) := by
  apply LinearEquiv.ext
  exact smAction_source g

/-- The kernel is unchanged by the notation and factor-association adapters. -/
theorem smKernel_source (g : SMProduct) :
    g ∈ smRepresentation.ker ↔ sourceCoverEquiv g ∈ ChallengeIV.rank32CoverToFaithful.ker := by
  change smRepresentation g = 1 ↔
    QuotientGroup.mk' ChallengeIV.Rank32GaugeKernel (smPair g) = 1
  rw [smRepresentation_source]
  exact (QuotientGroup.eq_one_iff (N := ChallengeIV.Rank32GaugeKernel) (smPair g)).symm

def smKernelSourceEquiv : smRepresentation.ker ≃* ChallengeIV.rank32CoverToFaithful.ker where
  toFun g := ⟨sourceCoverEquiv g.val,(smKernel_source g.val).mp g.property⟩
  invFun g := ⟨sourceCoverEquiv.symm g.val,
    (smKernel_source _).mpr (by simpa only [sourceCoverEquiv.apply_symm_apply] using g.property)⟩
  left_inv g := Subtype.ext (sourceCoverEquiv.symm_apply_apply g.val)
  right_inv g := Subtype.ext (sourceCoverEquiv.apply_symm_apply g.val)
  map_mul' _ _ := rfl

/-- MD G017: apply the original six-element kernel equivalence. -/
theorem six_element_kernel : Nonempty (smRepresentation.ker ≃* Multiplicative (ZMod 6)) :=
  ⟨smKernelSourceEquiv.trans ChallengeIV.rank32Z6EquivCoverKernel.symm⟩

/-- MD G017: transport the original surjective cover and its kernel quotient. -/
theorem standard_group_form : Nonempty (Faithful32 ≃* (SMProduct ⧸ smRepresentation.ker)) := by
  let f := ChallengeIV.rank32CoverToFaithful.comp sourceCoverEquiv.toMonoidHom
  have hf : Function.Surjective f :=
    ChallengeIV.rank32CoverToFaithful_surjective.comp sourceCoverEquiv.surjective
  have hk : f.ker = smRepresentation.ker := by
    ext g
    exact (smKernel_source g).symm
  exact ⟨((QuotientGroup.quotientMulEquivOfEq hk.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective f hf)).symm⟩

abbrev Generators32 := selfAdjoint (Operator (Fin 3)) × selfAdjoint (Operator (Fin 2))
def commonScalarGenerators : Submodule ℝ Generators32 :=
  Submodule.span ℝ {h | ∃ r : ℝ,
    (h.1 : Operator (Fin 3)) = (r : ℂ) • 1 ∧
    (h.2 : Operator (Fin 2)) = (r : ℂ) • 1}
def generatorAction32 (h : Generators32) (X : Matrix32) : Matrix32 :=
  Complex.I • ((h.1 : Operator (Fin 3)) * X - X * (h.2 : Operator (Fin 2)))

/-- The challenge's scalar span and the original scalar-map range are the same subspace. -/
theorem commonScalarGenerators_source : commonScalarGenerators =
    BoundaryV2.commonScalarGeneratorSubmodule (L := Fin 3) (R := Fin 2) := by
  have hset : {h : Generators32 | ∃ r : ℝ,
      (h.1 : Operator (Fin 3)) = (r : ℂ) • 1 ∧
      (h.2 : Operator (Fin 2)) = (r : ℂ) • 1} =
      (BoundaryV2.commonScalarGeneratorSubmodule (L := Fin 3) (R := Fin 2) : Set Generators32) := by
    ext h
    constructor
    · rintro ⟨r,hr,hk⟩
      refine ⟨r,?_⟩
      apply Prod.ext <;> apply Subtype.ext
      · change r • (1 : Operator (Fin 3)) = _
        simpa using hr.symm
      · change r • (1 : Operator (Fin 2)) = _
        simpa using hk.symm
    · rintro ⟨r,rfl⟩
      exact ⟨r,by simp [BoundaryV2.commonScalarGeneratorMap],
        by simp [BoundaryV2.commonScalarGeneratorMap]⟩
  unfold commonScalarGenerators
  rw [hset, Submodule.span_eq]

/-- MD G017: reuse the original dimension calculation for the scalar quotient. -/
theorem twelve_generators : Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 12 := by
  rw [commonScalarGenerators_source]
  exact BoundaryV2.rank32_bosonicGeneratorCounts.2.2

/-- MD G017: identify the original complex-scalar kernel on Hermitian generators. -/
theorem generator_kernel (h : Generators32) :
    (∀ X, generatorAction32 h X = 0) ↔ h ∈ commonScalarGenerators := by
  have hf : (∀ X, generatorAction32 h X = 0) ↔ ∃ z : ℂ,
      (h.1 : Operator (Fin 3)) = z • 1 ∧ (h.2 : Operator (Fin 2)) = z • 1 :=
    ChallengeIV.rectangularInfinitesimalAction_eq_zero_iff _ _
  rw [hf]
  constructor
  · rintro ⟨z,hL,hR⟩
    have hs : (h.1 : Operator (Fin 3))ᴴ = h.1 := h.1.property
    rw [hL] at hs
    have he := congrArg (fun A : Operator (Fin 3) => (A 0 0).im) hs
    have hi : z.im = 0 := by
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Complex.star_def,
        Complex.conj_im] at he
      linarith
    have hz : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    exact Submodule.subset_span ⟨z.re,by simpa only [hz] using hL,by simpa only [hz] using hR⟩
  · intro hh
    rw [commonScalarGenerators_source] at hh
    rcases hh with ⟨r,hr⟩
    rw [← hr]
    exact ⟨r,by simp [BoundaryV2.commonScalarGeneratorMap],
      by simp [BoundaryV2.commonScalarGeneratorMap]⟩
end
end PalomarChallenge
namespace PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker ComplexOrder

abbrev SourceIndex := WindowIndex × WindowIndex
abbrev SourceOperator := Operator SourceIndex
abbrev RecordIndex := (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
def pauliCoordinates : Matrix (Fin 4) WindowIndex ℂ :=
  fun μ a => (Real.sqrt 2 : ℂ)⁻¹ * star (pauli μ a.1 a.2)
def normalizedPauli (μ : Fin 4) : Operator (Fin 2) :=
  (Real.sqrt 2 : ℂ)⁻¹ • pauli μ
def closedColumn (V : WindowOperator) : Matrix (Fin 4 × WindowIndex) WindowIndex ℂ :=
  fun (μ,a) b => closedDilation V (μ,a) (0,b)
def pauliColumn (V : WindowOperator) : Matrix (Fin 4 × Fin 4) WindowIndex ℂ :=
  ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinates) * closedColumn V
def sourceInclusion (V : WindowOperator) : Matrix RecordIndex SourceIndex ℂ :=
  pauliColumn V ⊗ₖ (pauliColumn V).map (starRingEnd ℂ)

def sample (V : ParentDirections) (h : ℕ) (ell : Word h) (μ ν : Fin 4) (a b : WindowIndex) : WindowOperator :=
  act (windowDefect V h ell μ ν) (E a b)
def leftGram (V : ParentDirections) (h : ℕ) (ell : Word h) (μ ν : Fin 4) :=
  ∑ a : WindowIndex, ∑ b : WindowIndex, sample V h ell μ ν a b * (sample V h ell μ ν a b)ᴴ
def rightGram (V : ParentDirections) (h : ℕ) (ell : Word h) (μ ν : Fin 4) :=
  ∑ a : WindowIndex, ∑ b : WindowIndex, (sample V h ell μ ν a b)ᴴ * sample V h ell μ ν a b
def typeAlgebra (V : ParentDirections) (h : ℕ) (ell : Word h) : StarSubalgebra ℂ SourceOperator :=
  StarAlgebra.adjoin ℂ {A | ∃ μ ν : Fin 4, μ < ν ∧
    (A = leftAction (leftGram V h ell μ ν) ∨
     A = twoSided (1 : WindowOperator) (rightGram V h ell μ ν) ∨
     A = barred (windowPlaquette V h ell μ ν))}

theorem leftGram_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (p : ChallengeIV.Face) :
    leftGram V k j p.val.1 p.val.2 = ChallengeIV.faceLeftGram (sourceParent V hV k j) p := by
  simp only [leftGram, sample, ChallengeIV.faceLeftGram,
    Fintype.sum_prod_type]
  rfl

theorem rightGram_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (p : ChallengeIV.Face) :
    rightGram V k j p.val.1 p.val.2 = ChallengeIV.faceLeftGram (sourceParent V hV k j) p := by
  rw [← ChallengeIV.actual_face_rightGram_eq_left (sourceParent V hV k j) p]
  simp only [rightGram, sample, ChallengeIV.sampleRightGram,
    Fintype.sum_prod_type]
  rfl

/-- The challenge's Gram generators are the existing quadratic algebra generators. -/
theorem typeAlgebra_quadratic (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    typeAlgebra V k j = ParentDerivedQuadratic.quadraticAlgebra (sourceParent V hV k j) := by
  unfold typeAlgebra ParentDerivedQuadratic.quadraticAlgebra
  congr 1
  ext A
  constructor
  · rintro ⟨μ,ν,hmn,h | h | h⟩
    · exact Or.inl (Or.inl ⟨⟨(μ,ν),hmn⟩, h.trans
        (congrArg leftAction (leftGram_source V hV k j ⟨(μ,ν),hmn⟩))⟩)
    · exact Or.inl (Or.inr ⟨⟨(μ,ν),hmn⟩, h.trans
        (congrArg (twoSided (1 : WindowOperator)) (rightGram_source V hV k j ⟨(μ,ν),hmn⟩))⟩)
    · exact Or.inr ⟨⟨(μ,ν),hmn⟩,h⟩
  · rintro ((⟨p,h⟩ | ⟨p,h⟩) | ⟨p,h⟩)
    · exact ⟨p.val.1,p.val.2,p.property,Or.inl (h.trans
        (congrArg leftAction (leftGram_source V hV k j p)).symm)⟩
    · exact ⟨p.val.1,p.val.2,p.property,Or.inr (Or.inl (h.trans
        (congrArg (twoSided (1 : WindowOperator)) (rightGram_source V hV k j p)).symm))⟩
    · exact ⟨p.val.1,p.val.2,p.property,Or.inr (Or.inr h)⟩

/-- S.IV's existing interpolation proof identifies the same actual sector algebra. -/
theorem typeAlgebra_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    typeAlgebra V k j = ChallengeIV.actualSectorAlgebra (sourceParent V hV k j) :=
  (typeAlgebra_quadratic V hV k j).trans (ParentDerivedQuadratic.quadratic_eq_actual _)

/-- MD D052(d): the challenge's conjunction form of a central projection. -/
def IsCentralProjection (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) : Prop :=
  P ∈ A ∧ IsProjection P ∧ ∀ X ∈ A, P * X = X * P
/-- MD D052(d): minimality allows the zero subprojection explicitly. -/
def IsMinimalCentral (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) : Prop :=
  IsCentralProjection A P ∧ P ≠ 0 ∧
    ∀ Q, IsCentralProjection A Q → Q * P = Q → Q = 0 ∨ Q = P

/-- Reformulate the original structure's fields in the challenge's conjunction syntax. -/
theorem centralProjection_source (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) :
    ChallengeIV.IsCentralSectorProjection A P ↔ IsCentralProjection A P ∧ P ≠ 0 := by
  constructor
  · intro h
    exact ⟨⟨h.mem, ⟨h.selfadjoint,h.idempotent⟩,fun X hX => (h.central X hX).eq⟩,h.nonzero⟩
  · rintro ⟨⟨hm,⟨hs,hi⟩,hc⟩,hn⟩
    exact ⟨hm,hs,hi,hn,fun X hX => hc X hX⟩

/-- The two minimality definitions differ only in where zero is excluded. -/
theorem minimalCentral_source (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) :
    ChallengeIV.IsMinimalCentralSectorProjection A P ↔ IsMinimalCentral A P := by
  constructor
  · rintro ⟨hP,hmin⟩
    obtain ⟨hp,hn⟩ := (centralProjection_source A P).mp hP
    refine ⟨hp,hn,?_⟩
    intro Q hQ hQP
    by_cases hz : Q = 0
    · exact Or.inl hz
    · exact Or.inr (hmin Q ((centralProjection_source A Q).mpr ⟨hQ,hz⟩) hQP)
  · rintro ⟨hp,hn,hmin⟩
    refine ⟨(centralProjection_source A P).mpr ⟨hp,hn⟩,?_⟩
    intro Q hQ hQP
    exact (hmin Q ((centralProjection_source A Q).mp hQ).1 hQP).resolve_left hQ.nonzero

/-- MD G018: reuse the original complete central-sector resolution. -/
theorem central_resolution_unique (A : StarSubalgebra ℂ SourceOperator) :
    ∃! S : Finset SourceOperator, ∀ P, P ∈ S ↔ IsMinimalCentral A P := by
  obtain ⟨S,hs,-,-⟩ := ChallengeIV.centralSectorResolution A
  have hS : ∀ P, P ∈ S ↔ IsMinimalCentral A P :=
    fun P => (hs P).trans (minimalCentral_source A P)
  refine ⟨S,hS,?_⟩
  intro T hT
  exact Finset.ext (fun P => (hT P).trans (hS P).symm)

def allTypes (V : ParentDirections) (h : ℕ) (ell : Word h) :=
  Classical.choose (central_resolution_unique (typeAlgebra V h ell))
def active (V : ParentDirections) (h : ℕ) (ell : Word h) (P : SourceOperator) : Prop :=
  ∃ μ ν : Fin 4, μ < ν ∧ ∃ X : WindowOperator,
    act P (act (windowDefect V h ell μ ν) X) ≠ 0
def retainedTypes (V : ParentDirections) (h : ℕ) (ell : Word h) : Finset SourceOperator := by
  classical
  exact (allTypes V h ell).filter (active V h ell)
abbrev TypeAt (V : ParentDirections) (h : ℕ) (ell : Word h) := ↥(retainedTypes V h ell)
def typeSupport (V : ParentDirections) (h : ℕ) (ell : Word h) : SourceOperator :=
  ∑ P ∈ retainedTypes V h ell, P
def retainedInclusion (V : ParentDirections) (h : ℕ) (ell : Word h) :=
  sourceInclusion (V h ell) * typeSupport V h ell

theorem retainedTypes_spec (V : ParentDirections) (k : ℕ) (j : Word k) (P : SourceOperator) :
    P ∈ retainedTypes V k j ↔ IsMinimalCentral (typeAlgebra V k j) P ∧ active V k j P := by
  classical
  exact (Finset.mem_filter).trans (and_congr_left fun _ =>
    (Classical.choose_spec (central_resolution_unique (typeAlgebra V k j))).1 P)

/-- First clause of CanonicalDefectDecomposition: filtering the unique sector set adds no choice. -/
theorem active_sector_resolution_unique (V : ParentDirections) (k : ℕ) (j : Word k) :
    ∃! S : Finset SourceOperator, ∀ P, P ∈ S ↔
      IsMinimalCentral (typeAlgebra V k j) P ∧ active V k j P := by
  refine ⟨retainedTypes V k j, retainedTypes_spec V k j, ?_⟩
  intro S hS
  exact Finset.ext fun P => (hS P).trans (retainedTypes_spec V k j P).symm

def Copies (ι : Type) : ℕ → Type | 0 => Unit | m+1 => ι × Copies ι m
instance copiesFinite (ι : Type) [Fintype ι] : (m : ℕ) → Fintype (Copies ι m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m+1 => letI := copiesFinite ι m; inferInstanceAs (Fintype (ι × Copies ι m))
instance copiesEq (ι : Type) [DecidableEq ι] : (m : ℕ) → DecidableEq (Copies ι m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m+1 => letI := copiesEq ι m; inferInstanceAs (DecidableEq (ι × Copies ι m))

def copyMap {ι κ : Type} [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℂ) :
    (m : ℕ) → Matrix (Copies κ m) (Copies ι m) ℂ
  | 0 => (1 : Operator Unit)
  | m+1 => A ⊗ₖ copyMap A m
def recordWord (p : RecordIndex) : Word 4 := (((((),p.1.1),p.1.2),p.2.1),p.2.2)
def copyWord : (m : ℕ) → Copies RecordIndex m → Word (4*m)
  | 0, _ => ()
  | m+1, (p,r) => cast (congrArg Word ((Nat.add_comm 4 (4*m)).trans (Nat.mul_succ 4 m).symm))
      (appendWord (recordWord p) (4*m) (copyWord m r))
def firstWord (L : ℕ) (μ : Fin 4) (η : Word L) : Word (L+1) :=
  cast (congrArg Word (Nat.add_comm 1 L)) (appendWord (k:=1) ((),μ) L η)
def historyMatrix (V : ParentDirections) (n : ℕ) : Operator (Word n) :=
  fun η ξ => Matrix.trace (omegaBlock V 0 () n η ξ)
def prefixMatrix (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) : Operator (Word n) :=
  fun η ξ => historyMatrix V (k+n) (appendWord j n η) (appendWord j n ξ)
def jointRecord (V : ParentDirections) (k : ℕ) (j : Word k) (L m : ℕ) : Operator (Word L × Copies RecordIndex m) := fun (η,a) (ξ,b) =>
  prefixMatrix V k j (L+4*m) (appendWord η (4*m) (copyWord m a))
    (appendWord ξ (4*m) (copyWord m b))
def rawCarrierState (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) : Operator (Word L × Copies SourceIndex m) :=
  ((1 : Operator (Word L)) ⊗ₖ copyMap (retainedInclusion V h ell) m)ᴴ *
    jointRecord V k j L m *
    ((1 : Operator (Word L)) ⊗ₖ copyMap (retainedInclusion V h ell) m)
def rootPath (V : ParentDirections) : (k : ℕ) → Word k → WindowOperator
  | 0, _ => 1
  | k+1, (j,μ) => childWindow V k j μ * rootPath V k j
def carrierFrame (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (m : ℕ) :=
  copyMap (barred (rootPath V k j * (rootPath V h ell)ᴴ)) m
def jointState (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :=
  adjointAction ((1 : Operator (Word L)) ⊗ₖ carrierFrame V h ell k j m)
    (rawCarrierState V h ell k j L m)
def selectedIncoming (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) : Operator (Word L × Copies SourceIndex m) := fun (η,a) (ξ,b) =>
  jointState V h ell k j (L+1) m (firstWord L μ η,a) (firstWord L μ ξ,b)
def stepComparison (V : ParentDirections) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) :=
  (1 : Operator (Word L)) ⊗ₖ copyMap (barred (childWindow V k j μ)) m
def count (P : SourceOperator) : (m : ℕ) → Operator (Copies SourceIndex m)
  | 0 => 0
  | m+1 => P ⊗ₖ (1 : Operator (Copies SourceIndex m)) +
      (1 : SourceOperator) ⊗ₖ count P m
def countInFrame (V : ParentDirections) (h : ℕ) (ell : Word h) (c : TypeAt V h ell) (k : ℕ) (j : Word k) (m : ℕ) :=
  adjointAction (carrierFrame V h ell k j m) (count c.val m)

/-- S.V.1: the existing marginal of the generated Omega, with tensor factors swapped. -/
theorem historyMatrix_positive (V : ParentDirections) (hV : UnitaryDirections V) (n : ℕ) :
    (historyMatrix V n).PosSemidef := by
  have he : historyMatrix V n = PartVLocalRecord.marginal
      ((Omega V 0 () n).submatrix (Equiv.prodComm WindowIndex (Word n))
        (Equiv.prodComm WindowIndex (Word n))) := by
    ext η ξ
    simp only [historyMatrix, PartVLocalRecord.marginal, Matrix.sum_apply,
      PartVLocalRecord.suffix, Matrix.submatrix_apply, Equiv.prodComm_apply,
      Omega, Matrix.trace, Matrix.diag]
    rfl
  rw [he]
  exact PartVLocalRecord.marginal_positive _ ((Omega_positive V hV 0 () n).submatrix _)

theorem prefixMatrix_positive (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) : (prefixMatrix V k j n).PosSemidef :=
  (historyMatrix_positive V hV (k+n)).submatrix (appendWord j n)

theorem jointRecord_positive (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (L m : ℕ) : (jointRecord V k j L m).PosSemidef :=
  (prefixMatrix_positive V hV k j (L+4*m)).submatrix
    (fun p : Word L × Copies RecordIndex m => appendWord p.1 (4*m) (copyWord m p.2))

/-- Positivity of the actual restriction is the original source-restriction lemma. -/
theorem rawCarrierState_positive (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :
    (rawCarrierState V h ell k j L m).PosSemidef :=
  PartVRepresentedSource.restriction_positive _ _ (jointRecord_positive V hV k j L m)

theorem jointState_positive (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :
    (jointState V h ell k j L m).PosSemidef :=
  (rawCarrierState_positive V hV h ell k j L m).mul_mul_conjTranspose_same _

abbrev EventPoint := Fin 4 → ℝ

abbrev EventQuery (L : ℕ) := Word L → EventPoint

def pauliCharacter (s η : Fin 4) : ℝ := if s=0 ∨ η=0 ∨ s=η then 1 else -1

def fourierKernel : (L : ℕ) → Word L → Word L → ℝ
  | 0, _, _ => 1
  | L+1, (s,σ), (η,μ) => fourierKernel L s η * pauliCharacter σ μ

def fourierCoefficient (L : ℕ) (x : EventQuery L) (α : Fin 4) (s : Word L) : ℝ :=
  (4^L : ℝ)⁻¹ * ∑ η : Word L, x η α * fourierKernel L s η

def fourierPosition (L : ℕ) (a : Fin 4 → Word L → ℝ) : EventQuery L :=
  fun η α => ∑ s : Word L, a α s * fourierKernel L s η

def coordinateObservable (L : ℕ) (x : EventQuery L) (α : Fin 4) : Operator (Word L) :=
  Matrix.diagonal (fun η => (x η α : ℂ))

def eventProjection (L : ℕ) (x : EventQuery L) (M : Set EventPoint) : Operator (Word L) := by
  classical
  exact Matrix.diagonal (fun η => if x η ∈ M then 1 else 0)

def regionalCount (V : ParentDirections) (h : ℕ) (ell : Word h) (c : TypeAt V h ell) (k : ℕ) (j : Word k) (L m : ℕ) (x : EventQuery L) (M : Set EventPoint) :=
  eventProjection L x M ⊗ₖ countInFrame V h ell c k j m
def regionalValue (V : ParentDirections) (h : ℕ) (ell : Word h) (c : TypeAt V h ell) (k : ℕ) (j : Word k) (L m : ℕ) (x : EventQuery L) (M : Set EventPoint) : ℂ :=
  Matrix.trace (jointState V h ell k j L m * regionalCount V h ell c k j L m x M)

def firstMarginal {L m : ℕ} (R : Operator (Word L × Copies SourceIndex (m+1))) : SourceOperator := fun a b =>
  ∑ η : Word L, ∑ r : Copies SourceIndex m, R (η,(a,r)) (η,(b,r))
def firstObservable (L m : ℕ) (B : SourceOperator) : Operator (Word L × Copies SourceIndex (m+1)) :=
  fun (η,(a,r)) (ξ,(b,s)) => if η = ξ ∧ r = s then B a b else 0

/-- Only moves the first carrier factor past the history and remaining factors. -/
def firstFactorEquiv (L m : ℕ) :
    (Word L × Copies SourceIndex m) × SourceIndex ≃ Word L × Copies SourceIndex (m+1) where
  toFun := fun ((η,r),a) => (η,(a,r))
  invFun := fun (η,(a,r)) => ((η,r),a)
  left_inv := by rintro ⟨⟨η,r⟩,a⟩; rfl
  right_inv := by rintro ⟨η,⟨a,r⟩⟩; rfl

theorem firstMarginal_source {L m : ℕ} (R : Operator (Word L × Copies SourceIndex (m+1))) :
    firstMarginal R = PartVLocalRecord.marginal
      (R.submatrix (firstFactorEquiv L m) (firstFactorEquiv L m)) := by
  ext a b
  simp [firstMarginal, PartVLocalRecord.marginal, PartVLocalRecord.suffix,
    Matrix.sum_apply, Fintype.sum_prod_type, firstFactorEquiv]

theorem firstObservable_source (L m : ℕ) (B : SourceOperator) :
    firstObservable L m B = ((1 : Operator (Word L × Copies SourceIndex m)) ⊗ₖ B).submatrix
      (firstFactorEquiv L m).symm (firstFactorEquiv L m).symm := by
  ext ⟨η,⟨a,r⟩⟩ ⟨ξ,⟨b,s⟩⟩
  change (if η = ξ ∧ r = s then B a b else 0) =
    (if (η,r) = (ξ,s) then (1 : ℂ) else 0) * B a b
  simp only [Prod.mk.injEq]
  split_ifs <;> simp

theorem firstObservable_trace_source {L m : ℕ}
    (R : Operator (Word L × Copies SourceIndex (m+1))) (B : SourceOperator) :
    Matrix.trace (R * firstObservable L m B) =
      Matrix.trace (R.submatrix (firstFactorEquiv L m) (firstFactorEquiv L m) *
        ((1 : Operator (Word L × Copies SourceIndex m)) ⊗ₖ B)) := by
  rw [firstObservable_source]
  exact (PartVOccurrenceRestriction.trace_reindex_mul (firstFactorEquiv L m).symm R _).symm

/-- MD G023. The original marginal is positive and uniquely determined by all first-carrier observations. -/
theorem nonlocal_restriction {L m : ℕ} (R : Operator (Word L × Copies SourceIndex (m+1)))
    (hR : R.PosSemidef) : (firstMarginal R).PosSemidef ∧ ∀ Y : SourceOperator,
      (∀ B : SourceOperator, Matrix.trace (Y * B) = Matrix.trace (R * firstObservable L m B)) ↔
        Y = firstMarginal R := by
  rw [firstMarginal_source]
  refine ⟨PartVLocalRecord.marginal_positive _ (hR.submatrix _), ?_⟩
  intro Y
  simp_rw [firstObservable_trace_source]
  exact PartVLocalRecord.marginal_unique _ Y

/-- The same event-coordinate query expressed on the original history labels. -/
def sourceEventQuery (L : ℕ) (x : EventQuery L) : BoundaryV2.Word L → BoundaryV2.EventPoint :=
  fun η => x ((wordSourceEquiv L).symm η)

/-- Coordinate conversion for the already defined Pauli kernel. -/
theorem fourierKernel_source (L : ℕ) (s η : Word L) :
    fourierKernel L s η = BoundaryV2.pauliFourierKernel L
      (wordSourceEquiv L s) (wordSourceEquiv L η) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rcases s with ⟨s,σ⟩
    rcases η with ⟨η,μ⟩
    change fourierKernel L s η * pauliCharacter σ μ =
      BoundaryV2.pauliFourierKernel L (wordSourceEquiv L s) (wordSourceEquiv L η) *
        pauliCharacter σ μ
    rw [ih]

/-- Forward coefficients are the original coefficients with their finite labels identified. -/
theorem fourierCoefficient_source (L : ℕ) (x : EventQuery L) :
    (fun α s => fourierCoefficient L x α ((wordSourceEquiv L).symm s)) =
      BoundaryV2.pauliFourierCoefficient L (sourceEventQuery L x) := by
  funext α s
  unfold fourierCoefficient BoundaryV2.pauliFourierCoefficient
  congr 1
  calc
    _ = ∑ η : Word L, sourceEventQuery L x (wordSourceEquiv L η) α *
        BoundaryV2.pauliFourierKernel L s (wordSourceEquiv L η) := by
      apply Finset.sum_congr rfl
      intro η _
      simp only [sourceEventQuery, Equiv.symm_apply_apply, fourierKernel_source,
        Equiv.apply_symm_apply]
    _ = _ := (wordSourceEquiv L).sum_comp (fun η =>
      sourceEventQuery L x η α * BoundaryV2.pauliFourierKernel L s η)

/-- Reconstructed coordinates are the original reconstruction on the same finite labels. -/
theorem fourierPosition_source (L : ℕ) (a : Fin 4 → Word L → ℝ) (η : Word L) :
    fourierPosition L a η = BoundaryV2.pauliFourierEventPosition L
      (fun α s => a α ((wordSourceEquiv L).symm s)) (wordSourceEquiv L η) := by
  funext α
  unfold fourierPosition BoundaryV2.pauliFourierEventPosition
  simp only [fourierKernel_source]
  simpa only [Equiv.symm_apply_apply] using
    (wordSourceEquiv L).sum_comp (fun s =>
      a α ((wordSourceEquiv L).symm s) *
        BoundaryV2.pauliFourierKernel L s (wordSourceEquiv L η))

/-- MD G021: reuse the original inversion and the generic spectral-coordinate results. -/
theorem fourier_trace_representation (L : ℕ) (x : EventQuery L) :
    fourierPosition L (fourierCoefficient L x) = x ∧
      (∀ α β, coordinateObservable L x α * coordinateObservable L x β =
        coordinateObservable L x β * coordinateObservable L x α) ∧
      ∀ M, IsProjection (eventProjection L x M) :=
  ⟨by
    funext η
    rw [fourierPosition_source, fourierCoefficient_source,
      BoundaryV2.pauliFourier_reconstructs_eventMap]
    exact congrArg x ((wordSourceEquiv L).symm_apply_apply η),
   BoundaryV2.coordinateObservable_commute x,
   fun M => ⟨BoundaryV2.eventProjector_selfadjoint x M,
     BoundaryV2.eventProjector_idempotent x M⟩⟩

-- Reused finite-index and tensor-coordinate adapters from the checked first interface.
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem barred_mul {ι : Type} [Fintype ι] (U V : Operator ι) :
    barred U * barred V = barred (U * V) := BoundaryV2.barredUnitary_mul U V
theorem adjointAction_mul {ι : Type} [Fintype ι] (U V X : Operator ι) :
    adjointAction U (adjointAction V X) = adjointAction (U * V) X :=
  BoundaryV2.adjointAction_comp U V X

theorem copyMap_mul {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (C : Matrix τ κ ℂ) (D : Matrix κ ι ℂ) (m : ℕ) :
    copyMap (C * D) m = copyMap C m * copyMap D m := by
  induction m with
  | zero => change (1 : Operator Unit) = 1 * 1; simp
  | succ m ih =>
    change (C * D) ⊗ₖ copyMap (C * D) m = (C ⊗ₖ copyMap C m) * (D ⊗ₖ copyMap D m)
    rw [ih, Matrix.mul_kronecker_mul]

def wordList : (n : ℕ) → Word n → List (Fin 4)
  | 0, _ => []
  | n+1, (j,μ) => wordList n j ++ [μ]

theorem wordList_injective (n : ℕ) : Function.Injective (wordList n) := by
  induction n with
  | zero => intro a b _; cases a; cases b; rfl
  | succ n ih =>
    rintro ⟨a,μ⟩ ⟨b,ν⟩ he
    have h := congrArg List.reverse he
    simp only [wordList, List.reverse_append, List.reverse_singleton, List.singleton_append] at h
    exact Prod.ext (ih (List.reverse_injective (List.cons.inj h).2)) (List.cons.inj h).1

theorem wordList_cast {a b : ℕ} (h : a = b) (j : Word a) :
    wordList b (cast (congrArg Word h) j) = wordList a j := by cases h; rfl

theorem wordList_append (k n : ℕ) (j : Word k) (η : Word n) :
    wordList (k+n) (appendWord j n η) = wordList k j ++ wordList n η := by
  induction n with
  | zero => cases η; simp [appendWord, wordList]
  | succ n ih =>
    rcases η with ⟨η,μ⟩
    change wordList (k+n) (appendWord j n η) ++ [μ] = wordList k j ++ (wordList n η ++ [μ])
    rw [ih η, List.append_assoc]

theorem wordList_firstWord (n : ℕ) (μ : Fin 4) (η : Word n) :
    wordList (n+1) (firstWord n μ η) = μ :: wordList n η := by
  rw [firstWord, wordList_cast (by omega : 1+n=n+1), wordList_append 1 n (show Word 1 from ((),μ)) η]
  rfl

theorem historyMatrix_word_congr (V : ParentDirections) {a b : ℕ} (h : a = b)
    (j r : Word a) (j' r' : Word b)
    (hj : wordList a j = wordList b j') (hr : wordList a r = wordList b r') :
    historyMatrix V a j r = historyMatrix V b j' r' := by
  subst b
  rw [wordList_injective a hj, wordList_injective a hr]

/-- MD G020. The next local record selects exactly this block of the same global history. -/
theorem jointRecord_next (V : ParentDirections) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4)
    (η ξ : Word L) (a b : Copies RecordIndex m) :
    jointRecord V (k+1) (j,μ) L m (η,a) (ξ,b) =
      jointRecord V k j (L+1) m (firstWord L μ η,a) (firstWord L μ ξ,b) := by
  change historyMatrix V ((k+1)+(L+4*m))
      (appendWord (show Word (k+1) from (j,μ)) (L+4*m) (appendWord η (4*m) (copyWord m a)))
      (appendWord (show Word (k+1) from (j,μ)) (L+4*m) (appendWord ξ (4*m) (copyWord m b))) =
    historyMatrix V (k+((L+1)+4*m))
      (appendWord j ((L+1)+4*m) (appendWord (firstWord L μ η) (4*m) (copyWord m a)))
      (appendWord j ((L+1)+4*m) (appendWord (firstWord L μ ξ) (4*m) (copyWord m b)))
  apply historyMatrix_word_congr V (by omega)
  · simp [wordList_append, wordList_firstWord, wordList, List.append_assoc]
  · simp [wordList_append, wordList_firstWord, wordList, List.append_assoc]

theorem recordCompression_entry {α β σ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype σ] [DecidableEq σ]
    (C : Matrix β σ ℂ) (R : Operator (α × β)) (η ξ : α) (a b : σ) :
    (((1 : Operator α) ⊗ₖ C)ᴴ * R * ((1 : Operator α) ⊗ₖ C)) (η,a) (ξ,b) =
      ∑ r : β, ∑ s : β, star (C r a) * R (η,r) (ξ,s) * C s b := by
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Fintype.sum_prod_type, Finset.sum_mul, Matrix.one_apply, apply_ite]
  rw [Finset.sum_comm]

theorem recordBlock_compression {α β γ σ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype σ] [DecidableEq σ]
    (f : γ → α) (C : Matrix β σ ℂ) (R : Operator (α × β)) :
    (((1 : Operator α) ⊗ₖ C)ᴴ * R * ((1 : Operator α) ⊗ₖ C)).submatrix
      (fun p : γ × σ => (f p.1,p.2)) (fun p : γ × σ => (f p.1,p.2)) =
      ((1 : Operator γ) ⊗ₖ C)ᴴ *
        R.submatrix (fun p : γ × β => (f p.1,p.2)) (fun p : γ × β => (f p.1,p.2)) *
          ((1 : Operator γ) ⊗ₖ C) := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  simp only [Matrix.submatrix_apply, recordCompression_entry]

theorem recordBlock_adjointAction {α β γ : Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (f : γ → α) (U : Operator β) (R : Operator (α × β)) :
    (adjointAction ((1 : Operator α) ⊗ₖ U) R).submatrix
      (fun p : γ × β => (f p.1,p.2)) (fun p : γ × β => (f p.1,p.2)) =
      adjointAction ((1 : Operator γ) ⊗ₖ U)
        (R.submatrix (fun p : γ × β => (f p.1,p.2)) (fun p : γ × β => (f p.1,p.2))) := by
  simpa only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.conjTranspose_conjTranspose, adjointAction] using recordBlock_compression f Uᴴ R

theorem rawCarrierState_next (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k)
    (L m : ℕ) (μ : Fin 4) :
    rawCarrierState V h ell (k+1) (j,μ) L m =
      (rawCarrierState V h ell k j (L+1) m).submatrix
        (fun p : Word L × Copies SourceIndex m => (firstWord L μ p.1,p.2))
        (fun p : Word L × Copies SourceIndex m => (firstWord L μ p.1,p.2)) := by
  rw [rawCarrierState, rawCarrierState, recordBlock_compression]
  congr 2
  ext ⟨η,a⟩ ⟨ξ,b⟩
  exact jointRecord_next V k j L m μ η ξ a b

theorem carrierFrame_next (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k)
    (m : ℕ) (μ : Fin 4) :
    carrierFrame V h ell (k+1) (j,μ) m =
      copyMap (barred (childWindow V k j μ)) m * carrierFrame V h ell k j m := by
  rw [carrierFrame, rootPath, Matrix.mul_assoc,
    ← barred_mul, copyMap_mul]
  rfl

/-- MD G020. The actual receiving joint state is the selected incoming state in the next frame. -/
theorem jointState_next (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k)
    (L m : ℕ) (μ : Fin 4) :
    jointState V h ell (k+1) (j,μ) L m =
      adjointAction (stepComparison V k j L m μ) (selectedIncoming V h ell k j L m μ) := by
  have hs : selectedIncoming V h ell k j L m μ =
      adjointAction ((1 : Operator (Word L)) ⊗ₖ carrierFrame V h ell k j m)
        (rawCarrierState V h ell (k+1) (j,μ) L m) := by
    change (adjointAction ((1 : Operator (Word (L+1))) ⊗ₖ carrierFrame V h ell k j m)
      (rawCarrierState V h ell k j (L+1) m)).submatrix
        (fun p : Word L × Copies SourceIndex m => (firstWord L μ p.1,p.2))
        (fun p : Word L × Copies SourceIndex m => (firstWord L μ p.1,p.2)) = _
    rw [recordBlock_adjointAction, ← rawCarrierState_next]
  have hf : ((1 : Operator (Word L)) ⊗ₖ carrierFrame V h ell (k+1) (j,μ) m) =
      stepComparison V k j L m μ * ((1 : Operator (Word L)) ⊗ₖ carrierFrame V h ell k j m) := by
    rw [stepComparison, ← Matrix.mul_kronecker_mul, one_mul, carrierFrame_next]
  rw [jointState, hf, ← adjointAction_mul, ← hs]

/-- S.V trace-restriction uniqueness applied to the actual selected block and child comparison. -/
theorem next_state_trace_iff (V : ParentDirections) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) (R : Operator (Word L × Copies SourceIndex m)) :
    (∀ X, Matrix.trace (R * X) = Matrix.trace (selectedIncoming V h ell k j L m μ *
      adjointAction (stepComparison V k j L m μ)ᴴ X)) ↔
        R = jointState V h ell (k+1) (j,μ) L m := by
  rw [jointState_next]
  simpa only [PartVRepresentedSource.restriction, adjointAction,
    Matrix.conjTranspose_conjTranspose] using
      PartVRepresentedSource.restriction_unique (stepComparison V k j L m μ)ᴴ
        (selectedIncoming V h ell k j L m μ) R

/-- MD G022. The generated receiving operator is positive and uniquely reproduces all selected traces and event counts. -/
theorem path_conditional_event_description (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) :
    ∃! R : Operator (Word L × Copies SourceIndex m), R.PosSemidef ∧
      (∀ X, Matrix.trace (R * X) = Matrix.trace (selectedIncoming V h ell k j L m μ *
        adjointAction (stepComparison V k j L m μ)ᴴ X)) ∧
      ∀ (c : TypeAt V h ell) (x : EventQuery L) (M : Set EventPoint),
        Matrix.trace (R * regionalCount V h ell c (k+1) (j,μ) L m
          (fourierPosition L (fourierCoefficient L x)) M) =
            regionalValue V h ell c (k+1) (j,μ) L m x M := by
  refine ⟨jointState V h ell (k+1) (j,μ) L m,⟨jointState_positive V hV h ell (k+1) (j,μ) L m,
    (next_state_trace_iff V h ell k j L m μ _).mpr rfl,?_⟩,?_⟩
  · intro c x M
    rw [(fourier_trace_representation L x).1]
    rfl
  · intro R hR
    exact (next_state_trace_iff V h ell k j L m μ R).mp hR.2.1
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable

abbrev EventMatrix := Matrix (Fin 4) (Fin 4) ℝ

/-- MD D062(c). The challenge's event representation; its geometric laws remain separate obligations. -/
structure EventRepresentation where
  events : (k : ℕ) → Word k → (L : ℕ) → EventQuery L
  tangent : (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator
  transport : (k : ℕ) → Word k → Fin 4 → EventMatrix

def pauliCarrier (v : EventPoint) : Operator (Fin 2) :=
  ∑ α : Fin 4, (v α : ℂ) • pauli α

def minkowskiInterval (v : EventPoint) : ℝ :=
  (v 0)^2 - (v 1)^2 - (v 2)^2 - (v 3)^2

def minkowskiForm : EventMatrix := Matrix.diagonal ![1,-1,-1,-1]

def IsLorentzMetric (g : EventMatrix) : Prop :=
  ∃ B : EventMatrix, Matrix.det B ≠ 0 ∧ g = Bᵀ * minkowskiForm * B

/-- MD G024(a): direct original Hermiticity and determinant proofs. -/
theorem pauli_interval (v : EventPoint) : (pauliCarrier v)ᴴ = pauliCarrier v ∧
    Matrix.det (pauliCarrier v) = (minkowskiInterval v : ℂ) :=
  ⟨BoundaryV2.pauliEventCarrier_selfadjoint v, BoundaryV2.pauliEventCarrier_det v⟩

/-- MD D064(a.iii). The approved finite event pushforward. -/
def eventPushforward (L : ℕ) (x : EventQuery L) (w : Word L → ℂ) (M : Set EventPoint) : ℂ :=
  ∑ η : Word L, if x η ∈ M then w η else 0

/-- MD G028(c): the original spectral-action uniqueness in compact coordinates. -/
theorem event_projector (L : ℕ) (x : EventQuery L) (M : Set EventPoint) :
    eventProjection L x M = (∑ η : Word L, if x η ∈ M then E η η else 0) ∧
      ∀ P : Operator (Word L),
        (∀ η, P * E η η = if x η ∈ M then E η η else 0) ↔ P = eventProjection L x M := by
  classical
  constructor
  · symm
    simpa only [eventProjection, E, apply_ite (Matrix.single _ _), Matrix.single_zero]
      using Matrix.sum_single_eq_diagonal (fun η : Word L => if x η ∈ M then (1:ℂ) else 0)
  · intro P
    constructor
    · intro h
      apply BoundaryV2.eventProjector_unique x M P
      intro η
      simpa only [E, BoundaryV2.E, BoundaryV2.eventIndicator, ite_smul, one_smul, zero_smul] using h η
    · rintro rfl η
      simpa only [E, BoundaryV2.E, eventProjection, BoundaryV2.eventProjector,
        BoundaryV2.eventIndicator, ite_smul, one_smul, zero_smul] using
        BoundaryV2.eventProjector_eigenline x M η

def recordObservable (L : ℕ) (o : Word L → ℂ) : Operator (Word L) := Matrix.diagonal o
def recordLift (L m : ℕ) (A : Operator (Word L)) :=
  A ⊗ₖ (1 : Operator (Copies SourceIndex m))
def eventNumerator (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) : ℂ :=
  Matrix.trace (R * recordLift L m (eventProjection L x M * recordObservable L o))
def eventWeight (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (x : EventQuery L) (M : Set EventPoint) : ℂ :=
  eventNumerator L m R x (fun _ => 1) M
def snapshotValue (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (x : EventQuery L) (o : Word L → ℂ) (p : EventPoint) : ℂ :=
  eventNumerator L m R x o {p} / eventWeight L m R x {p}

/-- The compact tensor lift and the original scalar record have identical entries. -/
theorem recordLift_source (L m : ℕ) (o : Word L → ℂ) :
    recordLift L m (recordObservable L o) = PartVRegionalCount.geometricRecord o := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  by_cases h : η = ξ <;>
    simp [recordLift, recordObservable, PartVRegionalCount.geometricRecord,
      PartVRegionalCount.recordOperator, Matrix.kroneckerMap_apply, h]

/-- Definition adapter to the existing joint-state regional trace. -/
theorem eventNumerator_source (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) :
    eventNumerator L m R x o M =
      PartVRegionalCount.value R x (fun η => o η • (1 : Operator (Copies SourceIndex m))) M := by
  unfold PartVRegionalCount.value
  rw [PartVRegionalCount.regional_as_event_selection]
  change _ = Matrix.trace (R * ((eventProjection L x M ⊗ₖ 1) *
    PartVRegionalCount.geometricRecord o))
  rw [← recordLift_source L m o]
  simp only [eventNumerator, recordLift, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

/-- Coordinate adapter: a single record weight is the original diagonal-block trace. -/
theorem atomicWeight_source (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (η : Word L) :
    Matrix.trace (R * recordLift L m (E η η)) =
      Matrix.trace (PartVRegionalCount.diagonalBlock R η) := by
  simpa only [recordLift, E, PartVLocalRecord.suffix, PartVRegionalCount.diagonalBlock,
    Matrix.mul_one] using (PartVLocalRecord.suffix_expectation R η 1).symm

/-- MD C043(a): apply the original joint-state leaf-sum theorem. -/
theorem snapshot_reduction (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) :
    eventNumerator L m R x o M = ∑ η : Word L,
      if x η ∈ M then o η * Matrix.trace (R * recordLift L m (E η η)) else 0 := by
  classical
  rw [eventNumerator_source, PartVRegionalCount.value_leaf_sum]
  simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    atomicWeight_source, BoundaryV2.eventIndicator, ite_mul, one_mul, zero_mul]

/-- MD G028(c): the same original trace identity in pushforward notation. -/
theorem event_pushforward (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) :
    eventNumerator L m R x o M = eventPushforward L x
      (fun η => Matrix.trace (R * recordLift L m (E η η)) * o η) M := by
  simpa only [eventPushforward, mul_comm] using snapshot_reduction L m R x o M

/-- MD C043(a), G028(c): uniqueness uses division by the proved-positive weight. -/
theorem snapshot_unique (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (x : EventQuery L) (o : Word L → ℂ) (p : EventPoint)
    (hp : 0 < (eventWeight L m R x {p}).re) :
    eventWeight L m R x {p} * snapshotValue L m R x o p = eventNumerator L m R x o {p} ∧
      ∃! z : ℂ, eventWeight L m R x {p} * z = eventNumerator L m R x o {p} := by
  have hn : eventWeight L m R x {p} ≠ 0 := fun h => by simp [h] at hp
  have hv : eventWeight L m R x {p} * snapshotValue L m R x o p =
      eventNumerator L m R x o {p} := by
    unfold snapshotValue
    exact mul_div_cancel₀ _ hn
  refine ⟨hv, snapshotValue L m R x o p, hv, ?_⟩
  intro z hz
  exact mul_left_cancel₀ hn (hz.trans hv.symm)
/-- MD G029/G022. Exact receiving-state obligation used by the main theorem. -/
def PathSnapshotContract (V : ParentDirections) (g : EventRepresentation) : Prop :=
  ∀ h (ell : Word h) k (j : Word k) n m μ,
    ∃! R : Operator (Word n × Copies SourceIndex m), R.PosSemidef ∧
      (∀ X, Matrix.trace (R * X) =
        Matrix.trace (selectedIncoming V h ell k j n m μ *
          adjointAction (stepComparison V k j n m μ)ᴴ X)) ∧
      ∀ (c : TypeAt V h ell) (M : Set EventPoint),
        Matrix.trace (R * regionalCount V h ell c (k+1) (j,μ) n m
          (g.events (k+1) (j,μ) n) M) =
        regionalValue V h ell c (k+1) (j,μ) n m (g.events (k+1) (j,μ) n) M

/-- Discharges the complete receiving-state clause for the same unitary family and any event representation. -/
theorem path_snapshot_contract (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) : PathSnapshotContract V g := by
  intro h ell k j n m μ
  refine ⟨jointState V h ell (k+1) (j,μ) n m,⟨jointState_positive V hV h ell (k+1) (j,μ) n m,
    (next_state_trace_iff V h ell k j n m μ _).mpr rfl,?_⟩,?_⟩
  · intro c M
    rfl
  · intro R hR
    exact (next_state_trace_iff V h ell k j n m μ R).mp hR.2.1
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part10Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker ComplexOrder

abbrev SampleIndex := (Fin 4 × Fin 4) × SourceIndex
def sectorSamples (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) (q : SampleIndex) : WindowOperator :=
  if q.1.1 < q.1.2 then act c.val (sample V k j q.1.1 q.1.2 q.2.1 q.2.2) else 0
def sampleQuadratic {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] (X : τ → Operator ι) : Operator ι :=
  ∑ q, ((X q)ᴴ * X q + X q * (X q)ᴴ)
def spatialEmbedding : Matrix WindowIndex (Fin 3) ℂ :=
  fun a s => normalizedPauli s.succ a.1 a.2
def sectorQuadratic (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : Operator (Fin 3) :=
  spatialEmbeddingᴴ * sampleQuadratic (sectorSamples V k j c) * spatialEmbedding

/-- MD G031: apply the original positive sample-quadratic construction to the actual sector samples. -/
theorem sectorQuadratic_pos (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) :
    (sectorQuadratic V k j c).PosSemidef :=
  (ChallengeIV.quadraticDefectMatrix_posSemidef (sectorSamples V k j c)).conjTranspose_mul_mul_same _

def spectralLevels (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : Fin 3 → ℝ :=
  (sectorQuadratic_pos V k j c).isHermitian.eigenvalues

/-- MD G031: the existing Hermitian spectral theorem, with multiplicities retained. -/
theorem three_root_spectrum (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) :
    (∀ g, 0 ≤ spectralLevels V k j c g) ∧ (sectorQuadratic V k j c).charpoly =
      ∏ g : Fin 3, (Polynomial.X - Polynomial.C (spectralLevels V k j c g : ℂ)) :=
  ⟨(sectorQuadratic_pos V k j c).eigenvalues_nonneg,
    (sectorQuadratic_pos V k j c).isHermitian.charpoly_eq⟩

/-- MD G033. The real trace on Hermitian matrices, in the exact challenge signature. -/
def hermitianTrace {ι : Type} [Fintype ι] [DecidableEq ι] :
    selfAdjoint (Operator ι) →ₗ[ℝ] ℝ where
  toFun H := (Matrix.trace (H : Operator ι)).re
  map_add' := by intros; simp
  map_smul' := by intros; simp

/-- MD G033: the original 8+3+1 generator count, with the scalar subspace identified. -/
theorem generator_counts : Module.finrank ℝ (hermitianTrace (ι := Fin 3)).ker = 8 ∧
    Module.finrank ℝ (hermitianTrace (ι := Fin 2)).ker = 3 ∧
    Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1 := by
  rw [commonScalarGenerators_source]
  exact BoundaryV2.rank32_bosonicGeneratorCounts
end
end PalomarChallenge.Part10Draft

/- Reused Hilbert-space adapters from the checked first integration.
   Original S.I supplies the
   WholeFrameStep growth theorem; no first Solution module is imported. -/
namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
def extendFiniteUnitary (S : Submodule ℂ K) [FiniteDimensional ℂ S]
    (U : S ≃ₗᵢ[ℂ] S) : K ≃ₗᵢ[ℂ] K :=
  S.orthogonalDecomposition.trans
    ((LinearIsometryEquiv.withLpProdCongr 2 U
      (LinearIsometryEquiv.refl ℂ Sᗮ)).trans S.orthogonalDecomposition.symm)

theorem extendFiniteUnitary_apply (S : Submodule ℂ K) [FiniteDimensional ℂ S]
    (U : S ≃ₗᵢ[ℂ] S) (x : K) :
    extendFiniteUnitary S U x =
      (U (S.orthogonalProjectionOnto x) : K) + (Sᗮ.orthogonalProjectionOnto x : K) := by
  simp only [extendFiniteUnitary, LinearIsometryEquiv.trans_apply,
    Submodule.orthogonalDecomposition_apply,
    LinearIsometryEquiv.withLpProdCongr_apply,
    Submodule.orthogonalDecomposition_symm_apply]
  rfl

theorem extendFiniteUnitary_on_support (S : Submodule ℂ K) [FiniteDimensional ℂ S]
    (U : S ≃ₗᵢ[ℂ] S) (x : S) :
    extendFiniteUnitary S U (x : K) = (U x : K) := by
  rw [extendFiniteUnitary_apply]
  simp
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]

/-- A finite local frame identification has a complete ambient unitary extension. -/
theorem extend_finite_isometry (S : Submodule ℂ K) [FiniteDimensional ℂ S]
    (f : S →ₗᵢ[ℂ] K) :
    ∃ U : K ≃ₗᵢ[ℂ] K, ∀ x : S, U (x : K) = f x := by
  let T : Submodule ℂ K := S ⊔ f.toLinearMap.range
  have : FiniteDimensional ℂ T := by
    dsimp [T]
    infer_instance
  let S' : Submodule ℂ T := S.comap T.subtype
  let J : S' →ₗᵢ[ℂ] T :=
    { toLinearMap :=
        { toFun := fun x => ⟨f ⟨(x : T), x.property⟩,
            Submodule.mem_sup_right ⟨⟨(x : T), x.property⟩, rfl⟩⟩
          map_add' := by
            intro x y
            apply Subtype.ext
            change f ((⟨(x : T), x.property⟩ : S) + (⟨(y : T), y.property⟩ : S)) =
              f (⟨(x : T), x.property⟩ : S) + f (⟨(y : T), y.property⟩ : S)
            exact f.map_add _ _
          map_smul' := by
            intro c x
            apply Subtype.ext
            change f (c • (⟨(x : T), x.property⟩ : S)) =
              c • f (⟨(x : T), x.property⟩ : S)
            exact f.map_smul c _ }
      norm_map' := fun x => f.norm_map ⟨(x : T), x.property⟩ }
  let V : T ≃ₗᵢ[ℂ] T := J.extend.toLinearIsometryEquiv rfl
  let U := extendFiniteUnitary T V
  refine ⟨U, ?_⟩
  intro x
  let y : T := ⟨x, Submodule.mem_sup_left x.property⟩
  let z : S' := ⟨y, x.property⟩
  have hv : V y = J z := J.extend_apply z
  calc
    U (x : K) = (V y : K) := extendFiniteUnitary_on_support T V y
    _ = (J z : K) := congrArg Subtype.val hv
    _ = f x := rfl
def reindexHilbertBasis {I J E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (b : HilbertBasis J ℂ E) (e : I ≃ J) : HilbertBasis I ℂ E :=
  HilbertBasis.mk (b.orthonormal.comp e e.injective) (by
    have hr : Set.range (fun i => b (e i)) = Set.range b := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨e i, rfl⟩
      · rintro ⟨j, rfl⟩
        exact ⟨e.symm j, by simp⟩
    change ⊤ ≤ (Submodule.span ℂ (Set.range (fun i => b (e i)))).topologicalClosure
    rw [hr, b.dense_span])

variable (I : Type) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [CompleteSpace S]
    [FiniteDimensional ℂ S]

def columnBasisVector (p : I × Fin (Module.finrank ℂ S)) : lp (fun _ : I => S) 2 := by
  classical
  exact lp.single 2 p.1 (stdOrthonormalBasis ℂ S p.2)

omit [CompleteSpace S] in
theorem columnBasisVector_orthonormal : Orthonormal ℂ (columnBasisVector I S) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i = j
  · subst j
    simpa [columnBasisVector, lp.inner_single_left, lp.single_apply] using
      (orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ S).orthonormal a b)
  · simp [columnBasisVector, lp.inner_single_left, lp.single_apply, hij]

omit [CompleteSpace S] in
theorem columnBasisVector_total :
    (Submodule.span ℂ (Set.range (columnBasisVector I S)))ᗮ = ⊥ := by
  classical
  apply le_antisymm
  · intro x hx
    change x = 0
    apply lp.ext
    funext i
    change x i = (0 : S)
    apply (stdOrthonormalBasis ℂ S).repr.injective
    rw [map_zero]
    ext a
    change (stdOrthonormalBasis ℂ S).repr (x i) a = 0
    have h := hx (columnBasisVector I S (i,a)) (Submodule.subset_span ⟨(i,a), rfl⟩)
    simpa only [columnBasisVector, lp.inner_single_left,
      ← OrthonormalBasis.repr_apply_apply] using h
  · exact bot_le

def columnHilbertBasis : HilbertBasis (I × Fin (Module.finrank ℂ S)) ℂ
    (lp (fun _ : I => S) 2) :=
  HilbertBasis.mkOfOrthogonalEqBot (columnBasisVector_orthonormal I S)
    (columnBasisVector_total I S)

theorem infinite_product_equiv (I : Type) [Infinite I] (d : ℕ) (hd : 0 < d) :
    Nonempty (I ≃ I × Fin d) := by
  apply Cardinal.eq.mp
  symm
  calc
    Cardinal.mk (I × Fin d) = Cardinal.mk I * (d : Cardinal) := by simp
    _ = Cardinal.mk I := Cardinal.mul_eq_left (Cardinal.aleph0_le_mk I)
      (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk I)) (by
        exact_mod_cast (Nat.ne_of_gt hd))

/-- A constructed full-space unitary identifying the ambient space with copies
of any nonzero finite local Hilbert space. -/
def copyCoordinates [Infinite I] (hd : 0 < Module.finrank ℂ S) :
    PalomarChallenge.positionHilbert I ≃ₗᵢ[ℂ] lp (fun _ : I => S) 2 :=
  (reindexHilbertBasis (columnHilbertBasis I S)
    (Classical.choice (infinite_product_equiv I (Module.finrank ℂ S) hd))).repr.symm

/-- The local Hilbert space embedded as one column of its copy representation. -/
def singleCopy (i : I) : S →ₗᵢ[ℂ] lp (fun _ : I => S) 2 := by
  classical
  let L : S →ₗ[ℂ] lp (fun _ : I => S) 2 :=
    lp.lsingle (𝕜 := ℂ) (E := fun _ : I => S) 2 i
  refine ⟨L, ?_⟩
  intro x
  change ‖lp.single (E := fun _ : I => S) 2 i x‖ = ‖x‖
  exact lp.norm_single (E := fun _ : I => S) (p := 2) (by norm_num) i x

/-- The copy representation can be chosen so that the actual current support
is its initial copy, with every local vector and matrix coordinate preserved. -/
theorem exists_adapted_copy_coordinates (I : Type) [Infinite I]
    (S : Submodule ℂ (PalomarChallenge.positionHilbert I)) [FiniteDimensional ℂ S]
    (hd : 0 < Module.finrank ℂ S) (i : I) :
    ∃ F : PalomarChallenge.positionHilbert I ≃ₗᵢ[ℂ] lp (fun _ : I => S) 2,
      ∀ x : S, F (x : PalomarChallenge.positionHilbert I) = singleCopy I S i x := by
  let E := copyCoordinates I S hd
  let f : S →ₗᵢ[ℂ] PalomarChallenge.positionHilbert I :=
    E.symm.toLinearIsometry.comp (singleCopy I S i)
  obtain ⟨U, hU⟩ := extend_finite_isometry S f
  refine ⟨U.trans E, ?_⟩
  intro x
  change E (U (x : PalomarChallenge.positionHilbert I)) = singleCopy I S i x
  rw [hU]
  exact E.apply_symm_apply _
end
end BoundaryV2

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace
variable (I : Type) (S : Type) [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    [CompleteSpace S]

/-- Apply the same bounded local operator in every copy. -/
def copyOperator (A : S →L[ℂ] S) :
    lp (fun _ : I => S) 2 →L[ℂ] lp (fun _ : I => S) 2 := by
  let L : lp (fun _ : I => S) 2 →ₗ[ℂ] lp (fun _ : I => S) 2 :=
    { toFun := fun x => ⟨fun i => A (x i),
        (lp.memℓp x).norm.const_mul ‖A‖ |>.mono
          (fun i => by simpa [abs_of_nonneg (norm_nonneg A)] using A.le_opNorm (x i))
          |>.of_norm⟩
      map_add' := by
        intro x y
        apply lp.ext
        funext i
        exact A.map_add _ _
      map_smul' := by
        intro c x
        apply lp.ext
        funext i
        exact A.map_smul c _ }
  apply L.mkContinuous ‖A‖
  intro x
  have hp (i : I) : ‖L x i‖ ≤ ‖((‖A‖ : ℂ) • x) i‖ := by
    change ‖A (x i)‖ ≤ ‖(‖A‖ : ℂ) • x i‖
    simpa only [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg A)] using A.le_opNorm (x i)
  calc
    ‖L x‖ ≤ ‖(‖A‖ : ℂ) • x‖ := lp.norm_mono (by norm_num) hp
    _ = ‖A‖ * ‖x‖ := by
      rw [norm_smul]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg A)]

omit [CompleteSpace S] in
@[simp] theorem copyOperator_apply (A : S →L[ℂ] S)
    (x : lp (fun _ : I => S) 2) (i : I) : copyOperator I S A x i = A (x i) := rfl

theorem copyOperator_adjoint (A : S →L[ℂ] S) :
    copyOperator I S A.adjoint = (copyOperator I S A).adjoint := by
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
  apply tsum_congr
  intro i
  exact ContinuousLinearMap.adjoint_inner_left A (y i) (x i)

/-- The inherited action is a unital complex star-algebra homomorphism. -/
def copyRepresentation :
    (S →L[ℂ] S) →⋆ₐ[ℂ] (lp (fun _ : I => S) 2 →L[ℂ] lp (fun _ : I => S) 2) where
  toFun := copyOperator I S
  map_zero' := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    rfl
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    rfl
  map_add' := by
    intro A B
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    rfl
  map_mul' := by
    intro A B
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    rfl
  commutes' := by
    intro c
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    rfl
  map_star' := by
    intro A
    exact copyOperator_adjoint I S A

/-- A permutation of copy labels is a complete unitary. -/
def permuteCopies (e : I ≃ I) :
    lp (fun _ : I => S) 2 ≃ₗᵢ[ℂ] lp (fun _ : I => S) 2 := by
  let action (q : I ≃ I) (x : lp (fun _ : I => S) 2) : lp (fun _ : I => S) 2 :=
    ⟨fun i => x (q.symm i), by
      apply (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).2
      exact q.symm.summable_iff.mpr
        ((memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).1 (lp.memℓp x))⟩
  exact
    { toFun := action e
      invFun := action e.symm
      left_inv := by
        intro x
        apply lp.ext
        funext i
        exact congrArg (fun j => x j) (e.symm_apply_apply i)
      right_inv := by
        intro x
        apply lp.ext
        funext i
        exact congrArg (fun j => x j) (e.apply_symm_apply i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      norm_map' := by
        intro x
        rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num) x]
        change (∑' i, ‖x (e.symm i)‖ ^ (2 : ENNReal).toReal) ^
          (1 / (2 : ENNReal).toReal) = _
        exact congrArg (fun t : ℝ => t ^ (1 / (2 : ENNReal).toReal))
          (e.symm.tsum_eq (fun i : I => ‖x i‖ ^ (2 : ENNReal).toReal)) }

omit [CompleteSpace S] in
@[simp] theorem permuteCopies_apply (e : I ≃ I) (x : lp (fun _ : I => S) 2) (i : I) :
    permuteCopies I S e x i = x (e.symm i) := rfl

theorem copyRepresentation_commutes (e : I ≃ I) (A : S →L[ℂ] S)
    (x : lp (fun _ : I => S) 2) :
    permuteCopies I S e (copyRepresentation I S A x) =
      copyRepresentation I S A (permuteCopies I S e x) := by
  apply lp.ext
  funext i
  rfl

omit [CompleteSpace S] in
theorem copyOperator_single (A : S →L[ℂ] S) (i : I) (x : S) :
    copyOperator I S A (singleCopy I S i x) = singleCopy I S i (A x) := by
  classical
  apply lp.ext
  funext k
  change A (lp.single (E := fun _ : I => S) 2 i x k) =
    lp.single (E := fun _ : I => S) 2 i (A x) k
  by_cases h : k = i
  · subst k
    rw [lp.single_apply_self, lp.single_apply_self]
  · rw [lp.single_apply_ne (E := fun _ : I => S) 2 i x h,
      lp.single_apply_ne (E := fun _ : I => S) 2 i (A x) h, A.map_zero]

omit [CompleteSpace S] in
theorem permuteCopies_single (e : I ≃ I) (i : I) (x : S) :
    permuteCopies I S e (singleCopy I S i x) = singleCopy I S (e i) x := by
  classical
  apply lp.ext
  funext k
  change lp.single (E := fun _ : I => S) 2 i x (e.symm k) =
    lp.single (E := fun _ : I => S) 2 (e i) x k
  by_cases h : k = e i
  · subst k
    rw [e.symm_apply_apply, lp.single_apply_self, lp.single_apply_self]
  · have hs : e.symm k ≠ i := by
      intro heq
      apply h
      simpa only [e.apply_symm_apply] using congrArg e heq
    rw [lp.single_apply_ne (E := fun _ : I => S) 2 i x hs,
      lp.single_apply_ne (E := fun _ : I => S) 2 (e i) x h]
end
end BoundaryV2
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix BigOperators
theorem initialSupport_rank (I : Type) [Infinite I] :
    Module.finrank ℂ (initialSupport I) = 1 := by
  have hn : ‖initialVector I‖ = 1 :=
    (discreteBasis I).orthonormal.norm_eq_one (initialIndex I)
  apply finrank_span_singleton
  exact norm_ne_zero_iff.mp (by rw [hn]; exact one_ne_zero)
theorem exists_orthogonal_realized_advance (I : Type) [Infinite I]
    (S : Submodule ℂ (positionHilbert I)) [FiniteDimensional ℂ S]
    (positive : 0 < Module.finrank ℂ S) :
    ∃ r : RealizedAdvance S, ∀ x y : S,
      inner ℂ (x : positionHilbert I) (r.direction y) = 0 := by
  classical
  let i := initialIndex I
  obtain ⟨j, hji⟩ := exists_ne i
  obtain ⟨F, hF⟩ := BoundaryV2.exists_adapted_copy_coordinates I S positive i
  let P := BoundaryV2.permuteCopies I S (Equiv.swap i j)
  let V : positionHilbert I ≃ₗᵢ[ℂ] positionHilbert I := F.trans (P.trans F.symm)
  let ρ : (S →L[ℂ] S) →⋆ₐ[ℂ] (positionHilbert I →L[ℂ] positionHilbert I) :=
    F.symm.conjStarAlgEquiv.toStarAlgHom.comp (BoundaryV2.copyRepresentation I S)
  have hV (x : positionHilbert I) : V x = F.symm (P (F x)) := rfl
  have hρ (A : S →L[ℂ] S) (x : positionHilbert I) :
      ρ A x = F.symm (BoundaryV2.copyOperator I S A (F x)) := rfl
  have hold (A : S →L[ℂ] S) (x : S) : ρ A (x : positionHilbert I) = (A x : S) := by
    apply F.injective
    simp only [hρ, F.apply_symm_apply, hF]
    exact BoundaryV2.copyOperator_single I S A i x
  have htransport (A : S →L[ℂ] S) :
      V.toContinuousLinearEquiv.toContinuousLinearMap.comp (ρ A) =
        (ρ A).comp V.toContinuousLinearEquiv.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro x
    change V (ρ A x) = ρ A (V x)
    simp only [hV, hρ, F.apply_symm_apply]
    exact congrArg F.symm
      (BoundaryV2.copyRepresentation_commutes I S (Equiv.swap i j) A (F x))
  have houtside (x : S) (hx : x ≠ 0) : V (x : positionHilbert I) ∉ S := by
    intro hmem
    let y : S := ⟨V x, hmem⟩
    have moved : F (V (x : positionHilbert I)) = BoundaryV2.singleCopy I S j x := by
      rw [hV, F.apply_symm_apply, hF]
      simpa only [P, Equiv.swap_apply_left] using
        BoundaryV2.permuteCopies_single I S (Equiv.swap i j) i x
    have zero : F (V (x : positionHilbert I)) j = 0 := by
      calc
        _ = BoundaryV2.singleCopy I S i y j :=
          congrArg (fun z : lp (fun _ : I => S) 2 => z j) (hF y)
        _ = 0 := by
          change lp.single (E := fun _ : I => S) 2 i y j = 0
          exact lp.single_apply_ne (E := fun _ : I => S) 2 i y hji
    rw [moved] at zero
    change lp.single (E := fun _ : I => S) 2 j x j = 0 at zero
    rw [lp.single_apply_self] at zero
    exact hx zero
  have growing : innovation S V ≠ 0 := by
    intro hz
    have : Nontrivial S := Module.nontrivial_of_finrank_pos positive
    obtain ⟨x, hx⟩ := exists_ne (0 : S)
    apply houtside x hx
    have heq := congrArg (fun T : S →L[ℂ] positionHilbert I => T x) hz
    change V (x : positionHilbert I) - S.starProjection (V x) = 0 at heq
    rw [sub_eq_zero.mp heq]
    exact S.starProjection_apply_mem _
  let r : RealizedAdvance S :=
    { direction := V
      inherit := ρ
      onSupport := by
        intro A
        apply ContinuousLinearMap.ext
        exact hold A
      transport := htransport
      advancing := growing }
  refine ⟨r, ?_⟩
  intro x y
  have moved : F (V (y : positionHilbert I)) = BoundaryV2.singleCopy I S j y := by
    rw [hV, F.apply_symm_apply, hF]
    simpa only [P, Equiv.swap_apply_left] using
      BoundaryV2.permuteCopies_single I S (Equiv.swap i j) i y
  change inner ℂ (x : positionHilbert I) (V y) = 0
  rw [← F.inner_map_map, hF, moved]
  change inner ℂ (lp.single (E := fun _ : I => S) 2 i x)
    (lp.single (E := fun _ : I => S) 2 j y) = 0
  rw [lp.inner_single_left,
    lp.single_apply_ne (E := fun _ : I => S) 2 j y (Ne.symm hji), inner_zero_right]
/-- A finite stage together with the proved nonzero dimension needed by the
next advance. This is internal recursive state, not additional starting data. -/
structure SupportStage (I : Type) where
  support : FiniteSupport I
  positive : 0 < Module.finrank ℂ support.space

def initialStage (I : Type) [Infinite I] : SupportStage I := by
  have : FiniteDimensional ℂ (initialSupport I) := by
    unfold initialSupport
    infer_instance
  exact
    { support := ⟨initialSupport I, inferInstance⟩
      positive := by rw [initialSupport_rank]; norm_num }

def stageAdvance {I : Type} [Infinite I] (s : SupportStage I) :
    SupportAdvance s.support :=
  Classical.choose (exists_orthogonal_realized_advance I s.support.space s.positive)

theorem stageAdvance_orthogonal {I : Type} [Infinite I] (s : SupportStage I)
    (x y : s.support.space) :
    inner ℂ (x : positionHilbert I) ((stageAdvance s).direction y) = 0 :=
  Classical.choose_spec (exists_orthogonal_realized_advance I s.support.space s.positive) x y

def nextStage {I : Type} [Infinite I] (s : SupportStage I) : SupportStage I := by
  have : FiniteDimensional ℂ s.support.space := s.support.finite
  let r := stageAdvance s
  let T := forwardSupport s.support.space r.direction
  have : FiniteDimensional ℂ T := by
    exact Submodule.finiteDimensional_sup s.support.space
      (s.support.space.map (r.direction : positionHilbert I →ₗ[ℂ] positionHilbert I))
  refine { support := ⟨T, inferInstance⟩, positive := ?_ }
  change 0 < Module.finrank ℂ (forwardSupport s.support.space r.direction)
  rw [realized_advance_doubles r]
  exact Nat.mul_pos (by norm_num) s.positive

def supportStage (I : Type) [Infinite I] : ℕ → SupportStage I
  | 0 => initialStage I
  | k+1 => nextStage (supportStage I k)

def realizedSupports (I : Type) [Infinite I] (k : ℕ) : FiniteSupport I :=
  (supportStage I k).support

def realizedAdvances (I : Type) [Infinite I] (k : ℕ) :
    RealizedAdvance (realizedSupports I k).space := stageAdvance (supportStage I k)

theorem realizedAdvances_orthogonal (I : Type) [Infinite I] (k : ℕ)
    (x y : (realizedSupports I k).space) :
    inner ℂ (x : positionHilbert I) ((realizedAdvances I k).direction y) = 0 :=
  stageAdvance_orthogonal (supportStage I k) x y

theorem realizedSupports_zero (I : Type) [Infinite I] :
    (realizedSupports I 0).space = initialSupport I := rfl

theorem realizedSupports_next (I : Type) [Infinite I] (k : ℕ) :
    (realizedSupports I (k+1)).space =
      forwardSupport (realizedSupports I k).space (realizedAdvances I k).direction := rfl

theorem realizedSupports_rank (I : Type) [Infinite I] (k : ℕ) :
    Module.finrank ℂ (realizedSupports I k).space = 2^k := by
  induction k with
  | zero =>
      change Module.finrank ℂ (initialSupport I) = 1
      exact initialSupport_rank I
  | succ k ih =>
      rw [realizedSupports_next, realized_advance_doubles (realizedAdvances I k), ih,
        pow_succ, Nat.mul_comm]

theorem realizedSupports_coordinates (I : Type) [Infinite I] (k : ℕ) :
    Nonempty (EuclideanSpace ℂ (Fin (2^k)) ≃ₗᵢ[ℂ] (realizedSupports I k).space) := by
  rw [← realizedSupports_rank I k]
  exact ⟨(stdOrthonormalBasis ℂ (realizedSupports I k).space).repr.symm⟩

/-- The support and advance part of the challenge's realization, constructed
from the infinite coordinate space with no supplied realized-advance sequence. -/
theorem ambient_support_realization (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Module.finrank ℂ (S k).space = 2^k) ∧
      ∀ k, Nonempty (EuclideanSpace ℂ (Fin (2^k)) ≃ₗᵢ[ℂ] (S k).space) :=
  ⟨realizedSupports I, realizedAdvances I, realizedSupports_zero I,
    realizedSupports_next I, realizedSupports_rank I, realizedSupports_coordinates I⟩
theorem realizedSupports_frame_coordinates (I : Type) [Infinite I] (k : ℕ) :
    Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (realizedSupports I k).space) := by
  let b := stdOrthonormalBasis ℂ (realizedSupports I k).space
  have hc : Fintype.card (FrameIndex k) =
      Fintype.card (Fin (Module.finrank ℂ (realizedSupports I k).space)) := by
    rw [Fintype.card_fin, realizedSupports_rank, frame_card]
  let e := Fintype.equivOfCardEq hc
  exact ⟨(b.reindex e.symm).repr.symm⟩

/-- The main theorem's exact support-coordinate requirement, using the constructed basis. -/
theorem ambient_frame_realization (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      ∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space) :=
  ⟨realizedSupports I, realizedAdvances I, realizedSupports_zero I,
    realizedSupports_next I, realizedSupports_frame_coordinates I⟩
end
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix
def AmbientWindowRealization (I : Type) (S : ℕ → FiniteSupport I)
    (V : ParentDirections) : Prop := ∀ k j,
  ∃ (e : WindowHilbert →ₗᵢ[ℂ] HSColumns I)
    (W : WindowHilbert ≃ₗᵢ[ℂ] WindowHilbert)
    (U : HSColumns I ≃ₗᵢ[ℂ] HSColumns I),
    (∀ x, compression (S k).space (e x) = 0) ∧
    U ∈ completionEnsemble (S k).space (LinearIsometryEquiv.refl ℂ _) ∧
    (∀ x a, W x a = (V k j *ᵥ fun b => x b) a) ∧ ∀ x, U (e x) = e (W x)
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge
open Part9Draft
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace BigOperators Matrix
-- Existing first-integration embedding/completion interface; provenance is
theorem outerColumns_inner {I : Type} (x y a b : positionHilbert I) :
    inner ℂ (outerColumns x y) (outerColumns a b) =
      inner ℂ b y * inner ℂ x a := by
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum b y]
  change (∑' i, inner ℂ (star (y i) • x) (star (b i) • a)) = _
  calc
    _ = ∑' i, inner ℂ (b i) (y i) * inner ℂ x a := by
      apply tsum_congr
      intro i
      simp only [inner_smul_left, inner_smul_right, RCLike.inner_apply,
        starRingEnd_apply, star_star]
      ring
    _ = _ := tsum_mul_right

/-- Fixing a unit second leg gives a linear isometry into Hilbert–Schmidt space. -/
def outerRight {I : Type} (y : positionHilbert I) (hy : ‖y‖ = 1) :
    positionHilbert I →ₗᵢ[ℂ] HSColumns I where
  toFun x := outerColumns x y
  map_add' x z := by
    apply lp.ext
    funext i
    change star (y i) • (x+z) = star (y i) • x + star (y i) • z
    exact smul_add _ _ _
  map_smul' c x := by
    apply lp.ext
    funext i
    change star (y i) • (c • x) = c • (star (y i) • x)
    exact smul_comm _ _ _
  norm_map' x := by
    have h := outerColumns_inner x y x y
    simp only [inner_self_eq_norm_sq_to_K, hy] at h
    norm_num at h
    have hs : ‖outerColumns x y‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h
    change ‖outerColumns x y‖ = ‖x‖
    nlinarith [norm_nonneg (outerColumns x y), norm_nonneg x]

theorem outerRight_orthogonal {I : Type}
    (S : Submodule ℂ (positionHilbert I)) (y : positionHilbert I)
    (hy : y ∈ Sᗮ) (x : positionHilbert I) :
    outerColumns x y ∈ (supportedColumns S)ᗮ := by
  have hle : supportedColumns S ≤ (ℂ ∙ outerColumns x y)ᗮ := by
    apply Submodule.topologicalClosure_minimal _ _ (Submodule.isClosed_orthogonal _)
    apply Submodule.span_le.mpr
    rintro _ ⟨a,ha,b,hb,rfl⟩
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    rw [outerColumns_inner, (S.mem_orthogonal y).mp hy b hb, zero_mul]
  apply ((supportedColumns S).mem_orthogonal _).mpr
  intro z hz
  exact inner_eq_zero_symm.mp
    (Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hz))

/-- Any finite Euclidean coordinate space embeds in the infinite ambient space. -/
def finiteCoordinateEmbedding (I ι : Type) [Infinite I] [Fintype ι] :
    EuclideanSpace ℂ ι →ₗᵢ[ℂ] positionHilbert I := by
  classical
  let e : ι ↪ I := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding I))
  let b := EuclideanSpace.basisFun ι ℂ
  let f : EuclideanSpace ℂ ι →ₗ[ℂ] positionHilbert I :=
    b.toBasis.constr ℂ (fun a => discreteBasis I (e a))
  have hf : f ∘ b.toBasis = fun a => discreteBasis I (e a) := by
    funext a
    exact b.toBasis.constr_basis ℂ (fun a => discreteBasis I (e a)) a
  have horth : Orthonormal ℂ (f ∘ b.toBasis) := by
    rw [hf]
    exact (discreteBasis I).orthonormal.comp e e.injective
  exact f.isometryOfOrthonormal (v := b.toBasis) b.orthonormal horth

/-- A finite nonzero support has a unit vector orthogonal to it, constructed
using the copy coordinates rather than postulated as extra starting data. -/
theorem exists_unit_orthogonal (I : Type) [Infinite I]
    (S : Submodule ℂ (positionHilbert I)) [FiniteDimensional ℂ S]
    (positive : 0 < Module.finrank ℂ S) :
    ∃ y : positionHilbert I, ‖y‖ = 1 ∧ y ∈ Sᗮ := by
  classical
  let i := initialIndex I
  obtain ⟨j,hji⟩ := exists_ne i
  obtain ⟨F,hF⟩ := BoundaryV2.exists_adapted_copy_coordinates I S positive i
  let a := stdOrthonormalBasis ℂ S ⟨0,positive⟩
  let y := F.symm (BoundaryV2.singleCopy I S j a)
  refine ⟨y, ?_, ?_⟩
  · simp only [y, F.symm.norm_map, (BoundaryV2.singleCopy I S j).norm_map]
    exact (stdOrthonormalBasis ℂ S).norm_eq_one _
  · apply (S.mem_orthogonal y).mpr
    intro x hx
    rw [← F.inner_map_map x y, hF ⟨x,hx⟩]
    simp only [y, F.apply_symm_apply]
    change inner ℂ (lp.single (E := fun _ : I => S) 2 i ⟨x,hx⟩)
      (lp.single (E := fun _ : I => S) 2 j a) = 0
    rw [lp.inner_single_left]
    rw [lp.single_apply_ne (E := fun _ : I => S) 2 j a (Ne.symm hji), inner_zero_right]

theorem extendFiniteUnitary_on_orthogonal {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (S : Submodule ℂ K) [FiniteDimensional ℂ S]
    (U : S ≃ₗᵢ[ℂ] S) (x : K) (hx : x ∈ Sᗮ) :
    BoundaryV2.extendFiniteUnitary S U x = x := by
  rw [BoundaryV2.extendFiniteUnitary_apply]
  have hz := Submodule.orthogonalProjectionOnto_apply_of_mem_orthogonal hx
  rw [hz, map_zero, Submodule.coe_zero, zero_add]
  change Sᗮ.starProjection x = x
  exact (Sᗮ.starProjection_eq_self_iff).mpr hx

def matrixUnitaryIsometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Operator ι) (hV : IsMatrixUnitary V) :
    EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι := by
  let E := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
  let A := E V
  have hA : A.adjoint.comp A = ContinuousLinearMap.id ℂ _ := by
    calc
      _ = E (Vᴴ * V) := by
        change star (E V) * E V = E (star V * V)
        rw [map_mul, map_star]
      _ = 1 := by rw [hV.1, map_one]
  let J : EuclideanSpace ℂ ι →ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
    ⟨A.toLinearMap, (ContinuousLinearMap.norm_map_iff_adjoint_comp_self A).mpr hA⟩
  exact J.toLinearIsometryEquiv rfl

theorem matrixUnitaryIsometry_apply {ι : Type} [Fintype ι] [DecidableEq ι]
    (V : Operator ι) (hV : IsMatrixUnitary V) (x : EuclideanSpace ℂ ι) (a : ι) :
    matrixUnitaryIsometry V hV x a = (V *ᵥ fun b => x b) a := rfl

theorem hidden_window_realization (I : Type) [Infinite I]
    (S : Submodule ℂ (positionHilbert I)) [FiniteDimensional ℂ S]
    (positive : 0 < Module.finrank ℂ S) (V : WindowOperator) (hV : IsMatrixUnitary V) :
    ∃ (e : WindowHilbert →ₗᵢ[ℂ] HSColumns I)
      (W : WindowHilbert ≃ₗᵢ[ℂ] WindowHilbert)
      (U : HSColumns I ≃ₗᵢ[ℂ] HSColumns I),
      (∀ x, compression S (e x) = 0) ∧
      U ∈ completionEnsemble S (LinearIsometryEquiv.refl ℂ _) ∧
      (∀ x a, W x a = (V *ᵥ fun b => x b) a) ∧ ∀ x, U (e x) = e (W x) := by
  obtain ⟨y,hy,hyS⟩ := exists_unit_orthogonal I S positive
  let f := finiteCoordinateEmbedding I WindowIndex
  let e := (outerRight y hy).comp f
  have he (x : WindowHilbert) : e x ∈ (supportedColumns S)ᗮ :=
    outerRight_orthogonal S y hyS (f x)
  let W := matrixUnitaryIsometry V hV
  let R := e.toLinearMap.range
  let J := e.equivRange
  let U₀ : R ≃ₗᵢ[ℂ] R := J.symm.trans (W.trans J)
  let U := BoundaryV2.extendFiniteUnitary R U₀
  have fixes (X : HSColumns I) (hX : X ∈ supportedColumns S) : U X = X := by
    apply extendFiniteUnitary_on_orthogonal R U₀ X
    apply (R.mem_orthogonal X).mpr
    rintro _ ⟨x,rfl⟩
    exact (supportedColumns S).inner_left_of_mem_orthogonal hX (he x)
  refine ⟨e,W,U,?_,?_,?_,?_⟩
  · intro x
    exact ((supportedColumns S).starProjection_apply_eq_zero_iff).mpr (he x)
  · change compatible S (LinearIsometryEquiv.refl ℂ _) U
    apply ContinuousLinearMap.ext
    intro X
    change (supportedColumns S).starProjection (U ((supportedColumns S).starProjection X)) =
      (supportedColumns S).starProjection ((supportedColumns S).starProjection X)
    rw [fixes _ ((supportedColumns S).starProjection_apply_mem X)]
  · exact matrixUnitaryIsometry_apply V hV
  · intro x
    have h := BoundaryV2.extendFiniteUnitary_on_support R U₀ (J x)
    change U (e x) = (U₀ (J x) : HSColumns I) at h
    calc
      U (e x) = (U₀ (J x) : HSColumns I) := h
      _ = e (W x) := by
        change e (W (J.symm (J x))) = e (W x)
        rw [J.symm_apply_apply]

theorem ambient_window_realization (I : Type) [Infinite I]
    (V : ParentDirections) (hV : UnitaryDirections V) :
    AmbientWindowRealization I (realizedSupports I) V := by
  intro k j
  apply hidden_window_realization I (realizedSupports I k).space
  · rw [realizedSupports_rank]
    positivity
  · exact hV k j

/-- The initial support, every realized advance, exact finite frame coordinates
and ambient realizations of all unitary parent windows, from the infinite
basis-label type. The family V is a theorem parameter, not a new starting axiom. -/
theorem partI_support_window_realization (I : Type) [Infinite I]
    (V : ParentDirections) (hV : UnitaryDirections V) :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space)) ∧
      AmbientWindowRealization I S V :=
  ⟨realizedSupports I, realizedAdvances I, realizedSupports_zero I,
    realizedSupports_next I, realizedSupports_frame_coordinates I,
    ambient_window_realization I V hV⟩

/-- The Part I witnesses exist from the infinite coordinate space alone.
The same witnesses admit every unitary family of parent windows. -/
theorem partI_realization (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space)) ∧
      ∀ V : ParentDirections, UnitaryDirections V → AmbientWindowRealization I S V :=
  ⟨realizedSupports I, realizedAdvances I, realizedSupports_zero I,
    realizedSupports_next I, realizedSupports_frame_coordinates I,
    ambient_window_realization I⟩

open scoped ComplexOrder

/-- G029: assemble the completed clauses on one support sequence. The remaining
geometry, source identity, full spectral/conjugate decomposition and common
gauge action are not asserted by this supporting theorem. -/
theorem support_state_realization (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space)) ∧
      ∀ V : ParentDirections, UnitaryDirections V → ∀ g : EventRepresentation,
        AmbientWindowRealization I S V ∧ PathSnapshotContract V g ∧
        (∀ k j μ ν, (linearAct (windowDefect V k j μ ν)).range =
          (linearAct (windowCurvature V k j μ ν)).range) ∧
        ∀ k j,
          (∃! sectors : Finset Part8Draft.SourceOperator, ∀ P, P ∈ sectors ↔
            Part8Draft.IsMinimalCentral (Part8Draft.typeAlgebra V k j) P ∧
              Part8Draft.active V k j P) ∧
          ∀ c : Part8Draft.TypeAt V k j, (Part10Draft.sectorQuadratic V k j c).PosSemidef := by
  obtain ⟨S,r,h0,hn,hcoord,hambient⟩ := partI_realization I
  refine ⟨S,r,h0,hn,hcoord,?_⟩
  intro V hV g
  exact ⟨hambient V hV, path_snapshot_contract V hV g,
    window_defect_curvature_same_range V hV,
    fun k j => ⟨Part8Draft.active_sector_resolution_unique V k j,
      Part10Draft.sectorQuadratic_pos V k j⟩⟩
end
end PalomarChallenge
namespace PalomarChallenge.Part10Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators ComplexOrder

section Spectral
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- MD G031. The whole level eigenspace, rather than one vector in it. -/
def IsEigenProjection (A : Operator ι) (level : ℝ) (P : Operator ι) : Prop :=
  IsProjection P ∧ ∀ v : ι → ℂ, P *ᵥ v = v ↔ A *ᵥ v = (level : ℂ) • v

/-- Fixed-space form of the original complete diagonal spectral projector. -/
theorem diagonalSpectralProjector_fixed (a : ι → ℝ) (level : ℝ) (v : ι → ℂ) :
    ChallengeIV.diagonalSpectralProjector a level *ᵥ v = v ↔
      ChallengeIV.diagonalEigenvalueMatrix a *ᵥ v = (level : ℂ) • v := by
  constructor
  · intro hp
    funext i
    have hi := congrFun hp i
    simp only [ChallengeIV.diagonalSpectralProjector, Matrix.mulVec_diagonal] at hi
    simp only [ChallengeIV.diagonalEigenvalueMatrix, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul]
    by_cases h : a i = level
    · rw [h]
    · have hv : v i = 0 := by simpa only [ite_eq_right h, zero_mul] using hi.symm
      simp only [hv, mul_zero]
  · intro ha
    funext i
    have hi := congrFun ha i
    simp only [ChallengeIV.diagonalEigenvalueMatrix, Matrix.mulVec_diagonal,
      Pi.smul_apply, smul_eq_mul] at hi
    simp only [ChallengeIV.diagonalSpectralProjector, Matrix.mulVec_diagonal]
    by_cases h : a i = level
    · simp only [ite_eq_left h, one_mul]
    · have hv : v i = 0 := by
        by_contra hn
        exact h (by exact_mod_cast mul_right_cancel₀ hn hi)
      simp only [ite_eq_right h, hv, mul_zero]

/-- Predicate adapter for the original Hermitian spectral projector construction. -/
theorem hermitianSpectralProjector_fixed {A : Operator ι} (hA : A.IsHermitian)
    (level : ℝ) (v : ι → ℂ) :
    ChallengeIV.hermitianSpectralProjector hA level *ᵥ v = v ↔
      A *ᵥ v = (level : ℂ) • v := by
  let U : Operator ι := hA.eigenvectorUnitary
  let D := ChallengeIV.diagonalEigenvalueMatrix hA.eigenvalues
  let P := ChallengeIV.hermitianSpectralProjector hA level
  let d := ChallengeIV.diagonalSpectralProjector hA.eigenvalues level
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hv : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have inj : Function.Injective (Matrix.mulVec Uᴴ) := by
    intro x y h
    have he := congrArg (Matrix.mulVec U) h
    simpa only [Matrix.mulVec_mulVec, hv, Matrix.one_mulVec] using he
  have hs : A = U * D * Uᴴ := hA.spectral_theorem
  have hp : Uᴴ * P = d * Uᴴ := by
    change Uᴴ * (U * d * Uᴴ) = d * Uᴴ
    calc
      _ = (Uᴴ * U) * d * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.one_mul]
  have hd : Uᴴ * A = D * Uᴴ := by
    rw [hs]
    calc
      _ = (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hu, Matrix.one_mul]
  change P *ᵥ v = v ↔ _
  calc
    _ ↔ Uᴴ *ᵥ (P *ᵥ v) = Uᴴ *ᵥ v := inj.eq_iff.symm
    _ ↔ d *ᵥ (Uᴴ *ᵥ v) = Uᴴ *ᵥ v := by
      rw [Matrix.mulVec_mulVec, hp, ← Matrix.mulVec_mulVec]
    _ ↔ D *ᵥ (Uᴴ *ᵥ v) = (level : ℂ) • (Uᴴ *ᵥ v) :=
      diagonalSpectralProjector_fixed hA.eigenvalues level _
    _ ↔ Uᴴ *ᵥ (A *ᵥ v) = Uᴴ *ᵥ ((level : ℂ) • v) := by
      simp only [Matrix.mulVec_mulVec, hd, Matrix.mulVec_smul]
    _ ↔ A *ᵥ v = (level : ℂ) • v := inj.eq_iff

omit [DecidableEq ι] in
/-- Orthogonal projectors with the same whole fixed space are equal. -/
theorem eigenprojection_unique {A : Operator ι} {level : ℝ} {P Q : Operator ι}
    (hP : IsEigenProjection A level P) (hQ : IsEigenProjection A level Q) : P = Q := by
  have hpq : P * Q = Q := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec]
    apply (hP.2 (Q *ᵥ v)).mpr
    apply (hQ.2 (Q *ᵥ v)).mp
    rw [Matrix.mulVec_mulVec, hQ.1.2]
  have hqp : Q * P = P := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec]
    apply (hQ.2 (P *ᵥ v)).mpr
    apply (hP.2 (P *ᵥ v)).mp
    rw [Matrix.mulVec_mulVec, hP.1.2]
  have hstar := congrArg Matrix.conjTranspose hpq
  simp only [Matrix.conjTranspose_mul, hP.1.1, hQ.1.1] at hstar
  exact hqp.symm.trans hstar

theorem hermitian_eigenprojection_exists_unique {A : Operator ι} (hA : A.IsHermitian)
    (level : ℝ) : ∃! P : Operator ι, IsEigenProjection A level P := by
  refine ⟨ChallengeIV.hermitianSpectralProjector hA level, ?_, ?_⟩
  · exact ⟨⟨ChallengeIV.hermitianSpectralProjector_selfadjoint hA level,
      ChallengeIV.hermitianSpectralProjector_idempotent hA level⟩,
      hermitianSpectralProjector_fixed hA level⟩
  · intro Q hQ
    exact eigenprojection_unique hQ ⟨⟨ChallengeIV.hermitianSpectralProjector_selfadjoint hA level,
      ChallengeIV.hermitianSpectralProjector_idempotent hA level⟩,
      hermitianSpectralProjector_fixed hA level⟩
end Spectral

/-- Apply the existing spectral construction to each actual sector quadratic. -/
theorem sector_eigenprojection_exists_unique (V : ParentDirections) (k : ℕ) (j : Word k)
    (c : Part8Draft.TypeAt V k j) (level : ℝ) :
    ∃! P : Operator (Fin 3), IsEigenProjection (sectorQuadratic V k j c) level P :=
  hermitian_eigenprojection_exists_unique (sectorQuadratic_pos V k j c).isHermitian level
end
end PalomarChallenge.Part10Draft
namespace PalomarChallenge.Part10Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Matrix BigOperators Kronecker ComplexOrder

/-- MD G034. The same matrix-adjunction transport as the original adjointSector. -/
def conjugateProjection (P : SourceOperator) : SourceOperator :=
  fun a b => star (P (a.2,a.1) (b.2,b.1))

theorem conjugateProjection_apply (P : SourceOperator) (X : WindowOperator) :
    act (conjugateProjection P) X = (act P Xᴴ)ᴴ :=
  ChallengeIV.adjoint_sector_apply P X

theorem conjugateProjection_map (P : SourceOperator) :
    conjugateProjection P = (starRingEnd ℂ).mapMatrix
      (Matrix.reindexRingEquiv ℂ (Equiv.prodComm WindowIndex WindowIndex) P) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl
@[simp] theorem conjugateProjection_involutive (P : SourceOperator) :
    conjugateProjection (conjugateProjection P) = P := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [conjugateProjection, star_star]
theorem conjugateProjection_add (P Q : SourceOperator) :
    conjugateProjection (P+Q) = conjugateProjection P + conjugateProjection Q := by
  simp only [conjugateProjection_map, map_add]
theorem conjugateProjection_mul (P Q : SourceOperator) :
    conjugateProjection (P*Q) = conjugateProjection P * conjugateProjection Q := by
  simp only [conjugateProjection_map, map_mul]
@[simp] theorem conjugateProjection_zero : conjugateProjection 0 = 0 := by
  simp only [conjugateProjection_map, map_zero]
theorem conjugateProjection_star (P : SourceOperator) :
    conjugateProjection (star P) = star (conjugateProjection P) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl
theorem conjugateProjection_algebraMap (c : ℂ) :
    conjugateProjection (algebraMap ℂ SourceOperator c) = algebraMap ℂ SourceOperator (star c) := by
  ext ⟨a,b⟩ ⟨c',d⟩
  by_cases ha : a = c' <;> by_cases hb : b = d <;>
    simp [conjugateProjection, Matrix.algebraMap_matrix_apply, Prod.ext_iff, ha, hb]
theorem conjugateProjection_twoSided (A B : WindowOperator) :
    conjugateProjection (twoSided A B) = twoSided Bᴴ Aᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [conjugateProjection, twoSided, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, star_mul, mul_comm]
theorem conjugateProjection_barred (W : WindowOperator) :
    conjugateProjection (barred W) = barred W := by
  rw [barred, conjugateProjection_twoSided, Matrix.conjTranspose_conjTranspose]

/-- The original defect-action identity, at the compact parent type. -/
theorem windowDefect_apply (V : ParentDirections) (k : ℕ) (j : Word k)
    (μ ν : Fin 4) (X : WindowOperator) :
    act (windowDefect V k j μ ν) X = adjointAction (windowPlaquette V k j μ ν) X - X := by
  change act (barred (windowPlaquette V k j μ ν) - 1) X = _
  calc
    _ = act (barred (windowPlaquette V k j μ ν)) X - X := by
      ext a b
      change (((barred (windowPlaquette V k j μ ν) - 1) *ᵥ vec X) (a,b)) = _
      simp only [Matrix.sub_mulVec, Matrix.one_mulVec]
      rfl
    _ = _ := congrArg (fun Y : WindowOperator => Y-X)
      (BoundaryV2.barredUnitary_apply (windowPlaquette V k j μ ν) X)

/-- Reuses IV3Conjugate's adjunction argument; it needs no unitarity premise. -/
theorem windowDefect_respects_adjoint (V : ParentDirections) (k : ℕ) (j : Word k)
    (μ ν : Fin 4) (X : WindowOperator) :
    act (windowDefect V k j μ ν) Xᴴ = (act (windowDefect V k j μ ν) X)ᴴ := by
  rw [windowDefect_apply, windowDefect_apply]
  simp only [adjointAction, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem sample_adjoint (V : ParentDirections) (k : ℕ) (j : Word k)
    (μ ν : Fin 4) (a b : WindowIndex) :
    (sample V k j μ ν a b)ᴴ = sample V k j μ ν b a := by
  unfold sample
  rw [← windowDefect_respects_adjoint]
  congr 1
  simp [E]

theorem rightGram_eq_leftGram (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    rightGram V k j μ ν = leftGram V k j μ ν := by
  unfold rightGram leftGram
  simp only [sample_adjoint]
  exact Finset.sum_comm

theorem leftGram_selfadjoint (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    (leftGram V k j μ ν)ᴴ = leftGram V k j μ ν := by
  have he : leftGram V k j μ ν = ChallengeIV.sampleLeftGram (windowDefect V k j μ ν) := by
    simp only [leftGram, sample, ChallengeIV.sampleLeftGram, Fintype.sum_prod_type]
    rfl
  rw [he]
  exact (ChallengeIV.sample_left_positive _).isHermitian.eq

/-- The original stationaryGramAdjunction_mem proof on the compact Gram generators. -/
theorem typeAlgebra_conjugate_closed (V : ParentDirections) (k : ℕ) (j : Word k)
    {D : SourceOperator} (hD : D ∈ typeAlgebra V k j) :
    conjugateProjection D ∈ typeAlgebra V k j := by
  unfold typeAlgebra at hD ⊢
  induction hD using StarAlgebra.adjoin_induction with
  | mem X hX =>
    rcases hX with ⟨μ,ν,hmn,h | h | h⟩
    · subst X
      rw [leftAction, conjugateProjection_twoSided, Matrix.conjTranspose_one,
        leftGram_selfadjoint, ← rightGram_eq_leftGram]
      exact StarAlgebra.mem_adjoin_of_mem ℂ ⟨μ,ν,hmn,Or.inr (Or.inl rfl)⟩
    · subst X
      rw [conjugateProjection_twoSided, Matrix.conjTranspose_one, rightGram_eq_leftGram,
        leftGram_selfadjoint]
      exact StarAlgebra.mem_adjoin_of_mem ℂ ⟨μ,ν,hmn,Or.inl rfl⟩
    · subst X
      rw [conjugateProjection_barred]
      exact StarAlgebra.mem_adjoin_of_mem ℂ ⟨μ,ν,hmn,Or.inr (Or.inr rfl)⟩
  | algebraMap c => rw [conjugateProjection_algebraMap]; exact algebraMap_mem _ _
  | add X Y _ _ hX hY => rw [conjugateProjection_add]; exact add_mem hX hY
  | mul X Y _ _ hX hY => rw [conjugateProjection_mul]; exact mul_mem hX hY
  | star X _ hX => rw [conjugateProjection_star]; exact star_mem hX

/-- The original central/minimal adjunction argument, independent of coordinate labels. -/
theorem central_conjugate {A : StarSubalgebra ℂ SourceOperator}
    (closed : ∀ D ∈ A, conjugateProjection D ∈ A) {P : SourceOperator}
    (hP : ChallengeIV.IsCentralSectorProjection A P) :
    ChallengeIV.IsCentralSectorProjection A (conjugateProjection P) := by
  refine ⟨closed P hP.mem, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.star_eq_conjTranspose, ← conjugateProjection_star,
      Matrix.star_eq_conjTranspose, hP.selfadjoint]
  · rw [← conjugateProjection_mul, hP.idempotent]
  · intro hz
    apply hP.nonzero
    simpa using congrArg conjugateProjection hz
  · intro D hD
    have h := congrArg conjugateProjection (hP.central _ (closed D hD)).eq
    change conjugateProjection P * D = D * conjugateProjection P
    simpa only [conjugateProjection_mul, conjugateProjection_involutive] using h

theorem minimal_conjugate {A : StarSubalgebra ℂ SourceOperator}
    (closed : ∀ D ∈ A, conjugateProjection D ∈ A) {P : SourceOperator}
    (hP : ChallengeIV.IsMinimalCentralSectorProjection A P) :
    ChallengeIV.IsMinimalCentralSectorProjection A (conjugateProjection P) := by
  refine ⟨central_conjugate closed hP.1, ?_⟩
  intro Q hQ hsub
  have hpre : conjugateProjection Q * P = conjugateProjection Q := by
    simpa only [conjugateProjection_mul, conjugateProjection_involutive] using
      congrArg conjugateProjection hsub
  have h := hP.2 _ (central_conjugate closed hQ) hpre
  simpa only [conjugateProjection_involutive] using congrArg conjugateProjection h

theorem active_conjugate (V : ParentDirections) (k : ℕ) (j : Word k) (P : SourceOperator)
    (hP : active V k j P) : active V k j (conjugateProjection P) := by
  rcases hP with ⟨μ,ν,hmn,X,hX⟩
  refine ⟨μ,ν,hmn,Xᴴ,?_⟩
  intro hz
  apply hX
  have h := congrArg Matrix.conjTranspose hz
  simpa only [conjugateProjection_apply, windowDefect_respects_adjoint,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] using h

def projectedSamples (V : ParentDirections) (k : ℕ) (j : Word k) (P : SourceOperator)
    (q : SampleIndex) : WindowOperator :=
  if q.1.1 < q.1.2 then act P (sample V k j q.1.1 q.1.2 q.2.1 q.2.2) else 0

theorem projectedSample_conjugate (V : ParentDirections) (k : ℕ) (j : Word k)
    (P : SourceOperator) (q : SampleIndex) :
    projectedSamples V k j (conjugateProjection P) q =
      (projectedSamples V k j P (q.1,(q.2.2,q.2.1)))ᴴ := by
  unfold projectedSamples
  split_ifs with h
  · rw [conjugateProjection_apply, sample_adjoint]
  · exact Matrix.conjTranspose_zero.symm

/-- IV3Conjugate.selected_quadratic_conjugate with the challenge's zero-padded face index. -/
theorem projectedQuadratic_conjugate (V : ParentDirections) (k : ℕ) (j : Word k)
    (P : SourceOperator) :
    sampleQuadratic (projectedSamples V k j (conjugateProjection P)) =
      sampleQuadratic (projectedSamples V k j P) := by
  let e : SampleIndex ≃ SampleIndex :=
    Equiv.prodCongr (Equiv.refl (Fin 4 × Fin 4)) (Equiv.prodComm WindowIndex WindowIndex)
  let f (q : SampleIndex) : WindowOperator :=
    (projectedSamples V k j P q)ᴴ * projectedSamples V k j P q +
      projectedSamples V k j P q * (projectedSamples V k j P q)ᴴ
  change (∑ q, _) = ∑ q, f q
  calc
    _ = ∑ q, f (e q) := by
      apply Finset.sum_congr rfl
      intro q _
      rw [projectedSample_conjugate, Matrix.conjTranspose_conjTranspose]
      exact add_comm _ _
    _ = _ := e.sum_comp f

/-- MD G034. The retained conjugate sector exists uniquely and has the identical quadratic. -/
theorem conjugate_sectors (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) :
    ∃! d : TypeAt V k j, d.val = conjugateProjection c.val ∧
      sectorQuadratic V k j d = sectorQuadratic V k j c := by
  have hc := (retainedTypes_spec V k j c.val).mp c.property
  have hm := (minimalCentral_source _ _).mpr hc.1
  have hdmin := minimal_conjugate (fun D hD => typeAlgebra_conjugate_closed V k j hD) hm
  let d : TypeAt V k j := ⟨conjugateProjection c.val,
    (retainedTypes_spec V k j _).mpr
      ⟨(minimalCentral_source _ _).mp hdmin, active_conjugate V k j c.val hc.2⟩⟩
  refine ⟨d, ⟨rfl,?_⟩, ?_⟩
  · change spatialEmbeddingᴴ * sampleQuadratic (projectedSamples V k j (conjugateProjection c.val)) *
      spatialEmbedding = spatialEmbeddingᴴ * sampleQuadratic (projectedSamples V k j c.val) * spatialEmbedding
    rw [projectedQuadratic_conjugate]
  · intro other h
    exact Subtype.ext h.1

/-- MD G029/G031/G034/C041(c). The exact canonical sector-and-spectrum clause. -/
def CanonicalDefectDecomposition (V : ParentDirections) : Prop := ∀ k j,
  (∃! S : Finset SourceOperator, ∀ P, P ∈ S ↔
    IsMinimalCentral (typeAlgebra V k j) P ∧ active V k j P) ∧
  ∀ c : TypeAt V k j, (sectorQuadratic V k j c).PosSemidef ∧
    (∀ level : ℝ, ∃! P : Operator (Fin 3), IsEigenProjection (sectorQuadratic V k j c) level P) ∧
    ∃! d : TypeAt V k j, d.val = conjugateProjection c.val ∧
      sectorQuadratic V k j d = sectorQuadratic V k j c

theorem canonical_defect_decomposition (V : ParentDirections) : CanonicalDefectDecomposition V :=
  fun k j => ⟨active_sector_resolution_unique V k j,
    fun c => ⟨sectorQuadratic_pos V k j c, sector_eigenprojection_exists_unique V k j c,
      conjugate_sectors V k j c⟩⟩
end
end PalomarChallenge.Part10Draft
namespace PalomarChallenge
open Part9Draft Part10Draft
noncomputable section
set_option autoImplicit false
open scoped ComplexOrder

/-- Completed support, state, curvature-image and full canonical-decomposition clauses
assembled on the same witnesses; the remaining main-theorem clauses are separate. -/
theorem support_state_sector_realization (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)),
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space)) ∧
      ∀ V : ParentDirections, UnitaryDirections V → ∀ g : EventRepresentation,
        AmbientWindowRealization I S V ∧ PathSnapshotContract V g ∧
        (∀ k j μ ν, (linearAct (windowDefect V k j μ ν)).range =
          (linearAct (windowCurvature V k j μ ν)).range) ∧ CanonicalDefectDecomposition V := by
  obtain ⟨S,r,h0,hn,hcoord,hrest⟩ := support_state_realization I
  refine ⟨S,r,h0,hn,hcoord,?_⟩
  intro V hV g
  obtain ⟨hambient,hpath,hrange,-⟩ := hrest V hV g
  exact ⟨hambient,hpath,hrange,canonical_defect_decomposition V⟩
end
end PalomarChallenge
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker ComplexOrder
def defectSeed (V : ParentDirections) (k : ℕ) (j : Word k) : Submodule ℂ WindowOperator :=
  Submodule.span ℂ {Y | ∃ μ ν : Fin 4, μ < ν ∧
    ∃ X : WindowOperator, Y = act (windowDefect V k j μ ν) X}
/-- MD D047. Closure under the operator ternary product XYᴴZ. -/ def IsTernaryClosed (S : Submodule ℂ WindowOperator) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X * Yᴴ * Z ∈ S
/-- MD D047. Least complex subspace containing S and closed under XYᴴZ. -/ def ternaryHull (S : Submodule ℂ WindowOperator) : Submodule ℂ WindowOperator :=
  sInf {R | S ≤ R ∧ IsTernaryClosed R}
/-- MD D047. Ternary-closed subspace generated by the actual window-defect images. -/ def defectSpace (V : ParentDirections) (k : ℕ) (j : Word k) :=
  ternaryHull (defectSeed V k j)
def spatialProjection : WindowOperator := 1 - pauliLine 0
/-- MD D050. Sum of the temporal and s Pauli-line projections; a projection when s≠0. -/ def plusProjection (s : Fin 4) : WindowOperator := pauliLine 0 + pauliLine s
/-- MD D051. Defect subspace compressed between the spatial and temporal-plus-s supports. -/ def markedCompression (S : Submodule ℂ WindowOperator) (s : Fin 4) :=
  S.map (linearAct (twoSided spatialProjection (plusProjection s)))
/-- MD D051. Range of the full spatial-to-temporal-plus-s compression map. -/
def fullMarkedSpace (s : Fin 4) :=
  (linearAct (twoSided spatialProjection (plusProjection s))).range
/-- MD G017. The compressed defect space equals the full marked compression space. -/ def MarkedComplete (V : ParentDirections) (k : ℕ) (j : Word k) (s : Fin 4) : Prop :=
  markedCompression (defectSpace V k j) s = fullMarkedSpace s
end
end PalomarChallenge
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable

def scalarPhaseUnitary (u : unitary ℂ) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨(u : ℂ) • 1, by
    obtain ⟨hu,hv⟩ := Unitary.mem_iff.mp u.property
    apply Unitary.mem_iff.mpr
    constructor <;> simp only [star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, hu, hv, one_smul]⟩
abbrev LinkIndex := WindowIndex ⊕ WindowIndex
/-- MD G030. Operators on the direct sum of the two window copies. -/
abbrev LinkOperator := Operator LinkIndex
/-- MD G030. Superoperators on the linking operator space. -/ abbrev LinkAction := Superoperator LinkIndex
/-- MD G030. Embeds a window operator in the upper off-diagonal block, with other blocks zero. -/ def linkUpper (X : WindowOperator) : LinkOperator := Matrix.fromBlocks 0 X 0 0
/-- MD G030. Embeds a window operator in the lower off-diagonal block, with other blocks zero. -/ def linkLower (X : WindowOperator) : LinkOperator := Matrix.fromBlocks 0 0 X 0
/-- MD G030; G034. Applies the type action to each off-diagonal block and annihilates both diagonal blocks. -/
def linkedTypeApply (P : SourceOperator) (X : LinkOperator) : LinkOperator :=
  Matrix.fromBlocks 0 (act P (X.submatrix Sum.inl Sum.inr))
    (act P (X.submatrix Sum.inr Sum.inl)) 0
/-- MD G030. Matrix of the represented type action on linking operators. -/ def linkedType (P : SourceOperator) : LinkAction :=
  fun a b => linkedTypeApply P (E b.1 b.2) a.1 a.2
/-- MD G030. The blank and next outcome columns of the same closed dilation. -/ def linkColumn (V : WindowOperator) : Matrix (Fin 4 × WindowIndex) LinkIndex ℂ :=
  fun a b => b.elim (fun x => closedDilation V a (0,x)) (fun x => closedDilation V a (1,x))
/-- MD G030. Both selected dilation columns expressed in normalized Pauli coordinates. -/ def linkPauliColumn (V : WindowOperator) : Matrix (Fin 4 × Fin 4) LinkIndex ℂ :=
  ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinates) * linkColumn V
/-- MD G030. Conjugation map from the two-orientation operator space into the closed record space. -/
def linkRecordInclusion (V : WindowOperator) : Matrix RecordIndex (LinkIndex × LinkIndex) ℂ :=
  linkPauliColumn V ⊗ₖ (linkPauliColumn V).map (starRingEnd ℂ)
/-- MD G030. Matrix of the selected upper or lower off-diagonal embedding. -/ def linkInsertion (forward : Bool) : Matrix (LinkIndex × LinkIndex) SourceIndex ℂ :=
  fun a b => (if forward then linkUpper (E b.1 b.2) else linkLower (E b.1 b.2)) a.1 a.2
/-- MD G030. Permutation exchanging closed-record outcomes zero and one. -/ def recordSwap : Operator (Fin 4) := !![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1]
/-- MD G030. Complete closed dilation expressed in Pauli coordinates on the window factor. -/
def fullRecordFrame (V : WindowOperator) :=
  ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinates) * closedDilation V
/-- MD G030. Conjugates the outcome swap into the complete Pauli-record coordinates. -/ def recordBridge (V : WindowOperator) : Operator (Fin 4 × Fin 4) :=
  fullRecordFrame V * (recordSwap ⊗ₖ (1 : WindowOperator)) * (fullRecordFrame V)ᴴ
/-- MD G030. Right multiplication by the record-coordinate bridge. -/ def recordRightBridge (V : WindowOperator) : Operator RecordIndex := twoSided 1 (recordBridge V)
/-- MD G030. Left multiplication by the record-coordinate bridge. -/ def recordLeftBridge (V : WindowOperator) : Operator RecordIndex := twoSided (recordBridge V) 1
/-- MD G030. Adjoint branch comparison acting on both window orientations. -/
def linkStep (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) : LinkAction :=
  barred (Matrix.fromBlocks (childWindow V k j μ) 0 0 (childWindow V k j μ))
/-- MD G030. Projection onto the selected off-diagonal orientation in linking operator space. -/ def linkOrientation (forward : Bool) : LinkAction :=
  if forward then twoSided (Matrix.fromBlocks 1 0 0 0) (Matrix.fromBlocks 0 0 0 1)
  else twoSided (Matrix.fromBlocks 0 0 0 1) (Matrix.fromBlocks 1 0 0 0)
/-- MD G030. Unital star algebra generated by represented type actions and the two orientation projections. -/ def neutralAlgebra (V : ParentDirections) (k : ℕ) (j : Word k) : StarSubalgebra ℂ LinkAction :=
  StarAlgebra.adjoin ℂ {A | (∃ B ∈ typeAlgebra V k j, A = linkedType B) ∨
    A = linkOrientation true ∨ A = linkOrientation false}
/-- MD G030. A unitary in the commutant of the represented type-and-orientation algebra. -/ def IsNeutral (V : ParentDirections) (k : ℕ) (j : Word k) (N : LinkAction) : Prop :=
  IsMatrixUnitary N ∧ ∀ A ∈ neutralAlgebra V k j, Commute N A
/-- MD G017; G030. Two columns given by the normalized temporal and selected Pauli directions. -/
def markedRight (s : Fin 4) : Matrix WindowIndex (Fin 2) ℂ :=
  fun a b => normalizedPauli (if b = 0 then 0 else s) a.1 a.2
/-- MD G017; G030. Represents a 3-by-2 matrix between the marked window supports. -/ def markedMatrix (s : Fin 4) (X : Matrix32) : WindowOperator :=
  spatialEmbedding * X * (markedRight s)ᴴ
/-- MD G030. Relative phase on the three-dimensional factor, with identity on the two-dimensional factor. -/ def relativeElement (u : unitary ℂ) : Unit32 :=
  (scalarPhaseUnitary u, 1)
/-- MD G030. Unit complex phase exp(i t), regarded as an element of U(1). -/ def phase (t : ℝ) : unitary ℂ := ⟨Complex.exp ((t : ℂ) * Complex.I), by
  apply Unitary.mem_iff_star_mul_self.mpr
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp⟩
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped InnerProductSpace Matrix BigOperators
set_option maxRecDepth 4096

/-- The finite-completion part of the existing hidden-window proof, with
the embedding fixed before the finite unitary is selected. -/
theorem ambient_comparison_extension (I : Type) (S : Submodule ℂ (positionHilbert I))
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (e : E →ₗᵢ[ℂ] HSColumns I) (he : ∀ x, e x ∈ (supportedColumns S)ᗮ)
    (W : E ≃ₗᵢ[ℂ] E) :
    ∃ U : HSColumns I ≃ₗᵢ[ℂ] HSColumns I,
      U ∈ completionEnsemble S (LinearIsometryEquiv.refl ℂ _) ∧ ∀ x, U (e x) = e (W x) := by
  let R := e.toLinearMap.range
  let J := e.equivRange
  let U₀ : R ≃ₗᵢ[ℂ] R := J.symm.trans (W.trans J)
  let U := BoundaryV2.extendFiniteUnitary R U₀
  have fixes (X : HSColumns I) (hX : X ∈ supportedColumns S) : U X = X := by
    apply extendFiniteUnitary_on_orthogonal R U₀ X
    apply (R.mem_orthogonal X).mpr
    rintro _ ⟨x,rfl⟩
    exact (supportedColumns S).inner_left_of_mem_orthogonal hX (he x)
  refine ⟨U,?_,?_⟩
  · change compatible S (LinearIsometryEquiv.refl ℂ _) U
    apply ContinuousLinearMap.ext
    intro X
    change (supportedColumns S).starProjection (U ((supportedColumns S).starProjection X)) =
      (supportedColumns S).starProjection ((supportedColumns S).starProjection X)
    rw [fixes _ ((supportedColumns S).starProjection_apply_mem X)]
  · intro x
    have h := BoundaryV2.extendFiniteUnitary_on_support R U₀ (J x)
    change U (e x) = (U₀ (J x) : HSColumns I) at h
    calc
      U (e x) = (U₀ (J x) : HSColumns I) := h
      _ = e (W x) := by
        change e (W (J.symm (J x))) = e (W x)
        rw [J.symm_apply_apply]
end
end PalomarChallenge
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
open scoped Matrix BigOperators Kronecker ComplexOrder

/-- Only the fixed row-major coordinate conversion already used by the source. -/
def windowBoundaryCoordinates : WindowOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryMatrix :=
  Matrix.reindexStarAlgEquiv ℂ ℂ BoundaryV2.windowIndexEquiv

theorem ternaryClosed_source (E : Submodule ℂ WindowOperator) :
    IsTernaryClosed E ↔ ChallengeIV.IsTernaryClosed E :=
  ⟨fun h X Y Z hX hY hZ => h X hX Y hY Z hZ,
   fun h _X hX _Y hY _Z hZ => h hX hY hZ⟩

theorem ternaryHull_source (E : Submodule ℂ WindowOperator) :
    ternaryHull E = ChallengeIV.ternaryHull E := by
  unfold ternaryHull ChallengeIV.ternaryHull ChallengeIV.ternaryCandidates
  congr 1
  ext R
  exact and_congr_right fun _ => ternaryClosed_source R

theorem defectSeed_faces (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    defectSeed V k j = ChallengeIV.defectSeed
      (fun p : ChallengeIV.Face => ChallengeIV.defect (sourceParent V hV k j) p.val.1 p.val.2) := by
  unfold defectSeed ChallengeIV.defectSeed ChallengeIV.defectImages
  congr 1
  ext Y
  constructor
  · rintro ⟨μ,ν,hmn,X,hX⟩
    exact ⟨⟨(μ,ν),hmn⟩,X,hX⟩
  · rintro ⟨p,X,hX⟩
    exact ⟨p.val.1,p.val.2,p.property,X,hX⟩

theorem defectSpace_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    defectSpace V k j = ChallengeIV.completeDefectBimodule (ChallengeIV.allDefects (sourceParent V hV k j)) := by
  rw [defectSpace, ternaryHull_source, defectSeed_faces V hV,
    ChallengeIV.six_faces_same_seed]
  rfl

theorem windowDefect_image_mem (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) (X : WindowOperator) :
    act (windowDefect V k j μ ν) X ∈ defectSpace V k j := by
  rw [defectSpace_source V hV]
  exact ChallengeIV.defectSeed_le_completeDefectBimodule _
    (Submodule.subset_span ⟨(μ,ν),X,rfl⟩)

theorem defectSpace_closed (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) : IsTernaryClosed (defectSpace V k j) := by
  apply (ternaryClosed_source _).mpr
  rw [defectSpace_source V hV]
  exact ChallengeIV.completeDefectBimodule_closed _

theorem childWindow_boundary (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :
    windowBoundaryCoordinates (childWindow V k j μ) =
      BoundaryV2.stationaryBoundaryFourWindow (windowBoundaryCoordinates (V k j)) μ := by
  change windowBoundaryCoordinates (windowLeft μ * V k j * (windowLeft μ)ᴴ) =
    windowBoundaryCoordinates (windowLeft μ) * windowBoundaryCoordinates (V k j) *
      (windowBoundaryCoordinates (windowLeft μ))ᴴ
  simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star]

theorem windowDefect_boundary (V : ParentDirections) (k : ℕ) (j : Word k)
    (μ ν : Fin 4) (X : WindowOperator) :
    windowBoundaryCoordinates (act (windowDefect V k j μ ν) X) =
      BoundaryV2.act (BoundaryV2.stationaryBoundaryDefect (windowBoundaryCoordinates (V k j)) (μ,ν))
        (windowBoundaryCoordinates X) := by
  rw [Part10Draft.windowDefect_apply]
  change windowBoundaryCoordinates (adjointAction
    (plaquette (childWindow V k j μ) (childWindow V k j ν)) X - X) = _
  rw [BoundaryV2.stationaryBoundaryDefect, BoundaryV2.oneWindowDefect,
    BoundaryV2.actionNonclosure_apply]
  simp only [BoundaryV2.windowNonclosure, BoundaryV2.windowPlaquette, BoundaryV2.matrixPlaquette,
    BoundaryV2.adjointAction, adjointAction, plaquette, map_sub, map_mul,
    ← Matrix.star_eq_conjTranspose, map_star, childWindow_boundary]

/-- The original full-image parent, expressed in compact window coordinates. -/
def fullParentDirections : ParentDirections :=
  fun _ _ => windowBoundaryCoordinates.symm BoundaryV2.stationaryFullParent

theorem fullParentDirections_unitary : UnitaryDirections fullParentDirections := by
  intro k j
  constructor
  · apply windowBoundaryCoordinates.injective
    change windowBoundaryCoordinates ((fullParentDirections k j)ᴴ * fullParentDirections k j) =
      windowBoundaryCoordinates 1
    simpa only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, map_one,
      fullParentDirections, StarAlgEquiv.apply_symm_apply] using BoundaryV2.stationaryFullParent_unitary.1
  · apply windowBoundaryCoordinates.injective
    change windowBoundaryCoordinates (fullParentDirections k j * (fullParentDirections k j)ᴴ) =
      windowBoundaryCoordinates 1
    simpa only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, map_one,
      fullParentDirections, StarAlgEquiv.apply_symm_apply] using BoundaryV2.stationaryFullParent_unitary.2

/-- Transfer the original full-image proof through its fixed coordinate equivalence. -/
theorem fullParentDirections_defectSpace (k : ℕ) (j : Word k) :
    defectSpace fullParentDirections k j = ⊤ := by
  let φ := windowBoundaryCoordinates
  let E := defectSpace fullParentDirections k j
  let D := E.map φ.toAlgEquiv.toLinearEquiv.toLinearMap
  have hseed : BoundaryV2.defectSeed (BoundaryV2.stationaryBoundaryDefect BoundaryV2.stationaryFullParent) ≤ D := by
    apply Submodule.span_le.mpr
    rintro Y ⟨⟨μ,ν⟩,X,rfl⟩
    refine ⟨act (windowDefect fullParentDirections k j μ ν) (φ.symm X),
      windowDefect_image_mem fullParentDirections fullParentDirections_unitary k j μ ν _, ?_⟩
    change φ (act (windowDefect fullParentDirections k j μ ν) (φ.symm X)) = _
    rw [windowDefect_boundary]
    simp only [φ, fullParentDirections, StarAlgEquiv.apply_symm_apply]
  have hclosed : BoundaryV2.IsTernaryClosed D := by
    rintro X Y Z ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
    refine ⟨x*yᴴ*z, defectSpace_closed fullParentDirections fullParentDirections_unitary k j x hx y hy z hz, ?_⟩
    change φ (x*yᴴ*z) = φ x * (φ y)ᴴ * φ z
    simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star]
  have hall : BoundaryV2.completeDefectBimodule
      (BoundaryV2.stationaryBoundaryDefect BoundaryV2.stationaryFullParent) ≤ D :=
    BoundaryV2.ternaryHull_minimal _ _ hseed hclosed
  rw [BoundaryV2.stationaryFullParent_completeDefectBimodule_eq_top] at hall
  apply top_unique
  intro X _
  obtain ⟨Y,hY,hYX⟩ := hall (Submodule.mem_top (x := φ X))
  have heq : Y = X := φ.injective hYX
  exact heq ▸ hY

theorem fullParentDirections_marked (k : ℕ) (j : Word k) (s : Fin 4) :
    MarkedComplete fullParentDirections k j s := by
  change (defectSpace fullParentDirections k j).map
    (linearAct (twoSided spatialProjection (plusProjection s))) = _
  rw [fullParentDirections_defectSpace, Submodule.map_top]
  rfl

theorem complete_marked_occurrence : ∃ V : ParentDirections, UnitaryDirections V ∧
    ∃ (k : ℕ) (j : Word k), MarkedComplete V k j (1 : Fin 4) :=
  ⟨fullParentDirections,fullParentDirections_unitary,0,(),fullParentDirections_marked 0 () 1⟩
end
end PalomarChallenge
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part10Draft
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open scoped Matrix BigOperators

/-- Evaluate the compact matrix representation of the two linked orientations. -/
theorem linkedType_apply (P : SourceOperator) (X : LinkOperator) :
    act (linkedType P) X = linkedTypeApply P X := by
  ext a b
  cases a <;> cases b <;>
    simp [act, linkedType, linkedTypeApply, E, vec, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fintype.sum_sum_type, Matrix.fromBlocks,
      Matrix.single_apply, Matrix.submatrix_apply]

/-- MD G034. The original adjoint-sector identity on the two linked orientations. -/
theorem linked_conjugation (P : SourceOperator) (X : LinkOperator) :
    act (linkedType (conjugateProjection P)) X = (act (linkedType P) Xᴴ)ᴴ := by
  rw [linkedType_apply, linkedType_apply]
  ext a b
  cases a <;> cases b <;>
    simp only [linkedTypeApply, Matrix.fromBlocks, Matrix.conjTranspose_apply]
  all_goals first
    | exact (star_zero ℂ).symm
    | exact congrFun (congrFun (conjugateProjection_apply P _) _) _
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.GaugeStatements
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open scoped Matrix BigOperators Kronecker

/-- The already constructed Pauli frame, with the compact column labels. -/
theorem pauliCoordinates_source : pauliCoordinates =
    (BoundaryV2.windowPauliFrameᴴ).submatrix id BoundaryV2.windowIndexEquiv := by
  ext μ a
  change _ = star (_ * BoundaryV2.vec (BoundaryV2.pauli μ)
    (BoundaryV2.windowIndexEquiv.symm (BoundaryV2.windowIndexEquiv a)))
  rw [Equiv.symm_apply_apply]
  change (Real.sqrt 2 : ℂ)⁻¹ * star (pauli μ a.1 a.2) =
    star ((Real.sqrt 2 : ℂ)⁻¹ * pauli μ a.1 a.2)
  simp

theorem pauliCoordinates_gram : pauliCoordinatesᴴ * pauliCoordinates = 1 := by
  rw [pauliCoordinates_source, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.conjTranspose_conjTranspose, BoundaryV2.windowPauliFrame_unitary.2]
  ext a b
  simp [Matrix.submatrix_apply, Matrix.one_apply, BoundaryV2.windowIndexEquiv.injective.eq_iff]

def linkInput (b : LinkIndex) : Fin 4 × WindowIndex :=
  b.elim (fun x => (0,x)) (fun x => (1,x))

theorem linkInput_injective : Function.Injective linkInput := by
  intro a b h
  cases a <;> cases b <;> simp_all [linkInput]

theorem linkColumn_gram (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (linkColumn V)ᴴ * linkColumn V = 1 := by
  have hc : linkColumn V = (closedDilation V).submatrix id linkInput := by
    ext a b
    cases b <;> rfl
  rw [hc, Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, (closed_dilation V hV).1.1]
  ext a b
  simp [Matrix.submatrix_apply, Matrix.one_apply, linkInput_injective.eq_iff]

theorem linkPauliColumn_gram (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (linkPauliColumn V)ᴴ * linkPauliColumn V = 1 := by
  simp only [linkPauliColumn, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinatesᴴ)
      ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinates) (linkColumn V),
    ← Matrix.mul_kronecker_mul, one_mul, pauliCoordinates_gram,
    Matrix.one_kronecker_one, Matrix.one_mul, linkColumn_gram V hV]

/-- MD G030 inclusion: apply the original operator-space lift Gram theorem. -/
theorem linkRecordInclusion_gram (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (linkRecordInclusion V)ᴴ * linkRecordInclusion V = 1 :=
  PartVSourceInclusion.operatorLift_gram _ (linkPauliColumn_gram V hV)
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.Part10Draft
noncomputable section
open scoped Matrix

/-- The spatial inclusion is the normalized Pauli inclusion in the source. -/
theorem spatialEmbedding_source : spatialEmbedding = BoundaryV2.spatialPauliEmbedding := rfl

/-- MD D066(b). The spatial Pauli inclusion is isometric and has the stated projection. -/
theorem spatialEmbedding_spec : spatialEmbeddingᴴ * spatialEmbedding = 1 ∧
    spatialEmbedding * spatialEmbeddingᴴ = spatialProjection := by
  rw [spatialEmbedding_source]
  exact ⟨BoundaryV2.spatialPauliEmbedding_isometry,
    PartV6LocalInertiaBranches.spatialPauliEmbedding_range⟩
end
end PalomarChallenge.Part10Draft
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped Matrix

section
variable {ι : Type} [Fintype ι]

theorem act_eq_iff_mulVec (C : Superoperator ι) (X Y : Operator ι) :
    act C X = Y ↔ C *ᵥ vec X = vec Y := by
  constructor
  · intro h
    exact congrArg vec h
  · intro h
    exact Matrix.ext fun a b => congrFun h (a,b)

omit [Fintype ι] in
theorem vec_smul (z : ℂ) (X : Operator ι) : vec (z • X) = z • vec X := rfl

/-- Fixed operators of an idempotent are its linear-action range. -/
theorem projection_fixed_iff_range (P : Superoperator ι) (hP : IsProjection P)
    (X : Operator ι) : act P X = X ↔ X ∈ (linearAct P).range := by
  constructor
  · intro h
    exact ⟨X,h⟩
  · rintro ⟨Y,rfl⟩
    ext a b
    change (P *ᵥ (P *ᵥ vec Y)) (a,b) = _
    rw [Matrix.mulVec_mulVec,hP.2]
    rfl

/-- Express the existing unique range projector by its whole fixed space. -/
theorem projection_fixed_spec (S : Submodule ℂ (Operator ι)) (P : Superoperator ι) :
    IsProjectionOnto S P ↔ IsProjection P ∧ ∀ X : Operator ι, act P X = X ↔ X ∈ S := by
  constructor
  · rintro ⟨hP,hS⟩
    exact ⟨hP,fun X => (projection_fixed_iff_range P hP X).trans (by rw [hS])⟩
  · rintro ⟨hP,h⟩
    exact ⟨hP,Submodule.ext fun X => ((projection_fixed_iff_range P hP X).symm.trans (h X))⟩

/-- The joint linear equations for a sector and one charge level. -/
def jointChargeSpace (P Y : Superoperator ι) (y : ℝ) : Submodule ℂ (Operator ι) :=
  LinearMap.ker (linearAct P - LinearMap.id) ⊓
    LinearMap.ker (linearAct Y - (y : ℂ) • LinearMap.id)

theorem jointChargeSpace_mem (P Y : Superoperator ι) (y : ℝ) (X : Operator ι) :
    X ∈ jointChargeSpace P Y y ↔ act P X = X ∧ act Y X = (y : ℂ) • X := by
  simp [jointChargeSpace,LinearMap.mem_ker,sub_eq_zero,linearAct]

/-- Apply the existing orthogonal-projector theorem to the joint charge equations. -/
theorem joint_charge_resolution [DecidableEq ι] (P Y : Superoperator ι) (y : ℝ) :
    ∃! C : Superoperator ι, IsProjection C ∧ ∀ x : (ι × ι) → ℂ,
      C *ᵥ x = x ↔ P *ᵥ x = x ∧ Y *ᵥ x = (y : ℂ) • x := by
  let S := jointChargeSpace P Y y
  have equiv (C : Superoperator ι) : IsProjectionOnto S C ↔
      IsProjection C ∧ ∀ x : (ι × ι) → ℂ,
        C *ᵥ x = x ↔ P *ᵥ x = x ∧ Y *ᵥ x = (y : ℂ) • x := by
    rw [projection_fixed_spec]
    apply and_congr_right
    intro _
    constructor
    · intro h x
      let X : Operator ι := fun a b => x (a,b)
      have he := (h X).trans (jointChargeSpace_mem P Y y X)
      exact (act_eq_iff_mulVec C X X).symm.trans (he.trans
        (and_congr (act_eq_iff_mulVec P X X) (act_eq_iff_mulVec Y X ((y : ℂ) • X))))
    · intro h X
      have he : act C X = X ↔ act P X = X ∧ act Y X = (y : ℂ) • X := by
        simpa only [act_eq_iff_mulVec,vec_smul] using h (vec X)
      exact he.trans (jointChargeSpace_mem P Y y X).symm
  obtain ⟨C,hC,hu⟩ := exists_unique_projection S
  exact ⟨C,(equiv C).mp hC,fun D hD => hu D ((equiv D).mpr hD)⟩
end
end
end PalomarChallenge
namespace PalomarChallenge.GaugeStatements
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix

/-- MD G030. The unique projector required by the common-action charge clause. -/
theorem linked_charge_resolution (V : ParentDirections) (k : ℕ) (j : Word k)
    (Y : LinkAction) (c : TypeAt V k j) (y : ℝ) :
    ∃! P : LinkAction, IsProjection P ∧ ∀ x : (LinkIndex × LinkIndex) → ℂ,
      P *ᵥ x = x ↔ linkedType c.val *ᵥ x = x ∧ Y *ᵥ x = (y : ℂ) • x :=
  joint_charge_resolution (linkedType c.val) Y y
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped Matrix BigOperators Kronecker

theorem nonzero_action_iff (S : SourceOperator) :
    S ≠ 0 ↔ ∃ X : WindowOperator, act S X ≠ 0 := by
  constructor
  · intro hS
    by_contra h
    push Not at h
    apply hS
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    have hv := congrArg vec (h (fun a b => v (a,b)))
    change S *ᵥ v = 0 at hv
    simpa only [Matrix.zero_mulVec] using hv
  · rintro ⟨X,hX⟩ h
    apply hX
    subst S
    ext a b
    change ((0 : SourceOperator) *ᵥ vec X) (a,b) = 0
    rw [Matrix.zero_mulVec]
    rfl

/-- Convert the compact sample-activity predicate to the original face predicate. -/
theorem active_faces_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (P : SourceOperator) :
    active V k j P ↔ ∃ p : ChallengeIV.Face,
      P * ParentDerivedGeneral.faceD (sourceParent V hV k j) p ≠ 0 := by
  have hd (p : ChallengeIV.Face) :
      ParentDerivedGeneral.faceD (sourceParent V hV k j) p =
        windowDefect V k j p.val.1 p.val.2 := rfl
  have hc (D : SourceOperator) (X : WindowOperator) :
      act (P * D) X = act P (act D X) := ChallengeIV.act_composition P D X
  constructor
  · rintro ⟨μ,ν,hmn,X,hX⟩
    refine ⟨⟨(μ,ν),hmn⟩,?_⟩
    rw [hd]
    apply (nonzero_action_iff _).mpr
    exact ⟨X,by rw [hc]; exact hX⟩
  · rintro ⟨p,hP⟩
    rw [hd p] at hP
    obtain ⟨X,hX⟩ := (nonzero_action_iff _).mp hP
    rw [hc] at hX
    exact ⟨p.val.1,p.val.2,p.property,X,hX⟩

theorem retainedTypes_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    retainedTypes V k j = ParentDerivedActiveResolution.activeSectors (sourceParent V hV k j) := by
  ext P
  rw [retainedTypes_spec,ParentDerivedActiveResolution.mem_active,ParentDerivedGeneral.Active,
    typeAlgebra_source V hV]
  exact and_congr (minimalCentral_source _ _).symm (active_faces_source V hV k j P)

theorem typeSupport_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    typeSupport V k j = ParentDerivedActiveResolution.activeSupport (sourceParent V hV k j) := by
  unfold typeSupport ParentDerivedActiveResolution.activeSupport
  rw [retainedTypes_source V hV]

theorem pauliColumn_gram (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (pauliColumn V)ᴴ * pauliColumn V = 1 := by
  have hc : pauliColumn V = (GaugeStatements.linkPauliColumn V).submatrix id Sum.inl := rfl
  rw [hc,Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    GaugeStatements.linkPauliColumn_gram V hV]
  ext a b
  simp [Matrix.submatrix_apply,Matrix.one_apply]

theorem sourceInclusion_gram (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (sourceInclusion V)ᴴ * sourceInclusion V = 1 :=
  PartVSourceInclusion.operatorLift_gram _ (pauliColumn_gram V hV)

/-- MD C041(a). The original active-sector resolution in compact coordinates. -/
theorem derived_type_resolution (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) :
    (∀ c : TypeAt V h ell, IsProjection c.val) ∧
    (∀ c d : TypeAt V h ell, c ≠ d → c.val * d.val = 0) ∧
    IsProjection (typeSupport V h ell) ∧
    (retainedInclusion V h ell)ᴴ * retainedInclusion V h ell = typeSupport V h ell ∧
    ∀ μ ν : Fin 4, μ < ν → ∀ X : WindowOperator,
      act (typeSupport V h ell) (act (windowDefect V h ell μ ν) X) =
        act (windowDefect V h ell μ ν) X := by
  let W := sourceParent V hV h ell
  have hm (c : TypeAt V h ell) : c.val ∈ ParentDerivedActiveResolution.activeSectors W := by
    rw [← retainedTypes_source V hV]
    exact c.property
  have hs : IsProjection (typeSupport V h ell) := by
    rw [typeSupport_source V hV]
    exact ⟨ParentDerivedActiveResolution.support_selfadj _,ParentDerivedActiveResolution.support_idem _⟩
  refine ⟨?_,?_,hs,?_,?_⟩
  · intro c
    exact ((retainedTypes_spec V h ell c.val).mp c.property).1.1.2.1
  · intro c d hcd
    apply ParentDerivedActiveResolution.orthogonal W
      ((ParentDerivedActiveResolution.mem_sectors W c.val).mpr
        ((ParentDerivedActiveResolution.mem_active W c.val).mp (hm c)).1)
      ((ParentDerivedActiveResolution.mem_sectors W d.val).mpr
        ((ParentDerivedActiveResolution.mem_active W d.val).mp (hm d)).1)
    exact fun he => hcd (Subtype.ext he)
  · simp only [retainedInclusion,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (sourceInclusion (V h ell))ᴴ (sourceInclusion (V h ell)),
      sourceInclusion_gram _ (hV h ell),Matrix.one_mul,hs.1,hs.2]
  · intro μ ν hmn X
    rw [typeSupport_source V hV]
    change BoundaryV2.act (ParentDerivedActiveResolution.activeSupport W)
      (BoundaryV2.act (ParentDerivedGeneral.faceD W ⟨(μ,ν),hmn⟩) X) = _
    rw [← ChallengeIV.act_composition,
      (ParentDerivedActiveResolution.support_defect W ⟨(μ,ν),hmn⟩).1]
    rfl
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped Matrix BigOperators Kronecker

theorem fullRecordFrame_gram (V : WindowOperator) (hV : IsMatrixUnitary V) :
    (fullRecordFrame V)ᴴ * fullRecordFrame V = 1 := by
  simp only [fullRecordFrame, Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinatesᴴ)
      ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinates) (closedDilation V),
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, pauliCoordinates_gram,
    Matrix.one_kronecker_one, Matrix.one_mul, (closed_dilation V hV).1.1]

theorem linkPauliColumn_frame (V : WindowOperator) :
    linkPauliColumn V = (fullRecordFrame V).submatrix id linkInput := by
  rw [fullRecordFrame, Matrix.submatrix_mul _ _ id id linkInput Function.bijective_id]
  simp only [Matrix.submatrix_id_id]
  unfold linkPauliColumn
  congr 1
  ext a b
  cases b <;> rfl

theorem pauliColumn_frame (V : WindowOperator) :
    pauliColumn V = (fullRecordFrame V).submatrix id (fun x => ((0 : Fin 4),x)) := by
  rw [fullRecordFrame, Matrix.submatrix_mul _ _ id id _ Function.bijective_id]
  rfl

theorem recordBridge_column (V : WindowOperator) (hV : IsMatrixUnitary V) :
    recordBridge V * pauliColumn V = (linkPauliColumn V).submatrix id Sum.inr := by
  rw [pauliColumn_frame, linkPauliColumn_frame]
  have hF : recordBridge V * fullRecordFrame V =
      fullRecordFrame V * (recordSwap ⊗ₖ (1 : WindowOperator)) := by
    rw [recordBridge, Matrix.mul_assoc, fullRecordFrame_gram V hV, Matrix.mul_one]
  have he := Matrix.submatrix_mul (recordBridge V) (fullRecordFrame V) id id
    (fun x => ((0 : Fin 4),x)) Function.bijective_id
  simp only [Matrix.submatrix_id_id] at he
  rw [← he, hF]
  ext a b
  simp only [Matrix.submatrix_apply, id_eq, linkInput, Sum.elim_inr,
    Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply]
  rcases b with ⟨b₁,b₂⟩
  fin_cases b₁ <;> fin_cases b₂ <;>
    simp [recordSwap, Matrix.one_apply, Fin.sum_univ_succ]

theorem recordBridge_selfadjoint (V : WindowOperator) :
    (recordBridge V)ᴴ = recordBridge V := by
  have hswap : recordSwapᴴ = recordSwap := by
    ext a b
    fin_cases a <;> fin_cases b <;> norm_num [recordSwap, Matrix.conjTranspose_apply]
  simp only [recordBridge, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hswap, Matrix.mul_assoc]

theorem linkRecord_forward_columns (V : WindowOperator) :
    linkRecordInclusion V * linkInsertion true =
      (linkPauliColumn V).submatrix id Sum.inl ⊗ₖ
        ((linkPauliColumn V).submatrix id Sum.inr).map (starRingEnd ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rcases c with ⟨c₁,c₂⟩
  rcases d with ⟨d₁,d₂⟩
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases d₁ <;> fin_cases d₂ <;>
    simp [linkRecordInclusion, linkInsertion, linkUpper, E, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, Matrix.kroneckerMap_apply,
      Matrix.fromBlocks, Matrix.submatrix_apply, Matrix.single_apply]

theorem linkRecord_reverse_columns (V : WindowOperator) :
    linkRecordInclusion V * linkInsertion false =
      (linkPauliColumn V).submatrix id Sum.inr ⊗ₖ
        ((linkPauliColumn V).submatrix id Sum.inl).map (starRingEnd ℂ) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rcases c with ⟨c₁,c₂⟩
  rcases d with ⟨d₁,d₂⟩
  fin_cases c₁ <;> fin_cases c₂ <;> fin_cases d₁ <;> fin_cases d₂ <;>
    simp [linkRecordInclusion, linkInsertion, linkLower, E, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_sum_type, Matrix.kroneckerMap_apply,
      Matrix.fromBlocks, Matrix.submatrix_apply, Matrix.single_apply]

theorem linkPauliColumn_first (V : WindowOperator) :
    (linkPauliColumn V).submatrix id Sum.inl = pauliColumn V := by
  rw [linkPauliColumn_frame, pauliColumn_frame]
  rfl

theorem recordBridge_transpose (V : WindowOperator) :
    (recordBridge V)ᵀ = (recordBridge V).map (starRingEnd ℂ) := by
  ext a b
  have he := congrArg (fun B => star (B a b)) (recordBridge_selfadjoint V)
  simpa only [Matrix.conjTranspose_apply, star_star, Matrix.transpose_apply,
    Matrix.map_apply, starRingEnd_apply] using he

/-- MD G030 forward_record: vectorize the two selected columns of the same dilation. -/
theorem linkRecord_forward (V : WindowOperator) (hV : IsMatrixUnitary V) :
    linkRecordInclusion V * linkInsertion true =
      recordRightBridge V * sourceInclusion V := by
  rw [linkRecord_forward_columns, linkPauliColumn_first]
  unfold recordRightBridge twoSided sourceInclusion
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, recordBridge_transpose,
    ← PartVSourceInclusion.conjugate_mul, recordBridge_column V hV]

/-- MD G030 reverse_record: the adjoint linking orientation uses left multiplication. -/
theorem linkRecord_reverse (V : WindowOperator) (hV : IsMatrixUnitary V) :
    linkRecordInclusion V * linkInsertion false =
      recordLeftBridge V * sourceInclusion V := by
  rw [linkRecord_reverse_columns, linkPauliColumn_first]
  unfold recordLeftBridge twoSided sourceInclusion
  rw [Matrix.transpose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    recordBridge_column V hV]
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open scoped Matrix Kronecker

/-- S.II.2's existing recursive branch family, with the compact parent labels. -/
def recursiveBranchFrames (V : ParentDirections) (hV : UnitaryDirections V) :
    BoundaryV2.FrameFamily :=
  BoundaryV2.stationaryRefinementFrames (sourceWindowFamily V hV)

theorem recursiveBranchFrames_closed (V : ParentDirections) (hV : UnitaryDirections V) :
    BoundaryV2.ClosedEnsembleFrameFamily (recursiveBranchFrames V hV) :=
  BoundaryV2.stationaryRefinementFrames_closed (sourceWindowFamily V hV)

theorem childWindow_derived (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    BoundaryV2.derivedChildWindow (sourceWindowFamily V hV) k (wordSourceEquiv k j) μ =
      childWindow V k j μ := by
  rw [BoundaryV2.derivedChildWindow, sourceWindowFamily_value]
  rfl

/-- The original induction recovers this exact child window, rather than a fresh unitary. -/
theorem recursiveBranchFrames_alignment (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    BoundaryV2.frameWindowAlignment (recursiveBranchFrames V hV)
        (k+1) (wordSourceEquiv (k+1) (j,μ)) = childWindow V k j μ := by
  change BoundaryV2.frameWindowAlignment
    (BoundaryV2.stationaryRefinementFrames (sourceWindowFamily V hV))
    (k+1) (wordSourceEquiv k j,μ) = _
  rw [BoundaryV2.stationaryRefinement_windowAlignment_succ, childWindow_derived]

/-- Cancel the aligned parent in the original complete branch operator: the prefix is identity. -/
theorem recursiveBranchFrames_relative (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    BoundaryV2.actualBoundaryRelative (recursiveBranchFrames V hV) k
        (wordSourceEquiv k j) μ =
      BoundaryV2.boundaryPrefix (ι := BoundaryV2.FrameIndex k × BoundaryV2.FrameIndex k)
        (childWindow V k j μ) := by
  rw [recursiveBranchFrames, BoundaryV2.stationaryRefinement_actualRelative,
    childWindow_derived]

theorem recursiveBranchFrames_alignment_unique (V : ParentDirections)
    (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (μ : Fin 4)
    (U : WindowOperator)
    (hU : BoundaryV2.actualBoundaryRelative (recursiveBranchFrames V hV) k
      (wordSourceEquiv k j) μ = BoundaryV2.boundaryPrefix U) :
    U = childWindow V k j μ :=
  BoundaryV2.boundaryWindow_unique _ _ _ _ hU
    (recursiveBranchFrames_relative V hV k j μ)
end
end PalomarChallenge
namespace PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
open scoped Matrix Kronecker

/-- Every factor accumulated in rootPath is recovered from the same full recursive family. -/
theorem rootPath_recovered_step (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    rootPath V (k+1) (j,μ) =
      BoundaryV2.frameWindowAlignment (recursiveBranchFrames V hV)
        (k+1) (wordSourceEquiv (k+1) (j,μ)) * rootPath V k j := by
  rw [recursiveBranchFrames_alignment]
  rfl
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators

/-- MD D062(d). The four displacement columns of the existing event coordinates. -/
def eventBasis (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ)
    (η : Word L) : EventMatrix := fun α μ =>
  g.events k j (L+1) (η,μ) α - g.events k j L η α

/-- MD D062(d). The Pauli Minkowski form expressed in those displacement columns. -/
def leafMetric (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ)
    (η : Word L) :=
  ((eventBasis g k j L η)⁻¹)ᵀ * minkowskiForm * (eventBasis g k j L η)⁻¹

/-- The original path-sum uniqueness theorem uses the coordinate differences themselves. -/
theorem events_from_displacements (g : EventRepresentation) (k : ℕ) (j : Word k)
    (hzero : ∀ η : Word 0, g.events k j 0 η = 0) (L : ℕ) (η : Word L) :
    g.events k j L η = BoundaryV2.MetricFromHistory.pathPosition
      (fun k j L η => eventBasis g k ((wordSourceEquiv k).symm j)
        L ((wordSourceEquiv L).symm η)) k (wordSourceEquiv k j)
        L (wordSourceEquiv L η) := by
  have h := BoundaryV2.MetricFromHistory.pathPosition_unique
    (fun k j L η => eventBasis g k ((wordSourceEquiv k).symm j)
      L ((wordSourceEquiv L).symm η)) k (wordSourceEquiv k j)
    (fun L η => g.events k j L ((wordSourceEquiv L).symm η))
    (fun η => hzero ((wordSourceEquiv 0).symm η))
    (by intro n η μ α; simp only [eventBasis, Equiv.symm_apply_apply]; rfl)
    L (wordSourceEquiv L η)
  simpa only [Equiv.symm_apply_apply] using h

/-- MD G025(b). Direct application of the original inverse-basis interval identity. -/
theorem event_interval (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (v : EventPoint) :
    ((dotProduct v (leafMetric g k j L η *ᵥ v) : ℝ) : ℂ) =
      Matrix.det (pauliCarrier ((eventBasis g k j L η)⁻¹ *ᵥ v)) :=
  BoundaryV2.MetricFromHistory.metricFromBasis_interval (eventBasis g k j L η) v

/-- The same original metric theorem proves the signature when these columns are nonsingular. -/
theorem leafMetric_lorentzian (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (hE : Matrix.det (eventBasis g k j L η) ≠ 0) :
    IsLorentzMetric (leafMetric g k j L η) :=
  BoundaryV2.MetricFromHistory.metricFromBasis_lorentzian (eventBasis g k j L η) hE

/-- The original normalization-uniqueness theorem applies to this same event basis. -/
theorem leafMetric_unique (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (hE : Matrix.det (eventBasis g k j L η) ≠ 0)
    (m : EventMatrix) (hm : (eventBasis g k j L η)ᵀ * m *
      eventBasis g k j L η = minkowskiForm) :
    m = leafMetric g k j L η := by
  apply BoundaryV2.MetricFromHistory.metricFromBasis_unique (eventBasis g k j L η) m hE
  convert hm using 1
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [minkowskiForm, BoundaryV2.pauliMinkowskiForm]

/-- S.III.3(i). The original actual-window theorem constructs all four polar arrows
from the same parent and recenters each nonzero child onto its own temporal line. -/
theorem actual_window_bures (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) :
    ∃ B : Fin 4 → WindowOperator,
      (∑ μ : Fin 4, (Real.sqrt (Matrix.trace (pauliLine μ *
        adjointAction (V k j) (pauliLine 0))).re : ℂ) • B μ) =
        adjointAction (V k j) (pauliLine 0) ∧
      ∀ μ : Fin 4, 0 < (Matrix.trace (pauliLine μ *
        adjointAction (V k j) (pauliLine 0))).re →
        (B μ)ᴴ * B μ = adjointAction (V k j) (pauliLine 0) ∧
        B μ * (B μ)ᴴ = pauliLine μ ∧
        ((windowLeft μ)ᴴ * B μ) * ((windowLeft μ)ᴴ * B μ)ᴴ = pauliLine 0 := by
  let U := sourceParent V hV k j
  refine ⟨PartV6BuresFromTransitions.buresTransport U, ?_, ?_⟩
  · exact PartV6BuresFromTransitions.four_bures_arrows U
  · intro μ hμ
    exact ⟨PartV6BuresFromTransitions.bures_initial_support U μ hμ,
      PartV6BuresFromTransitions.bures_final_support U μ hμ,
      PartV6BuresFromTransitions.receiving_bures_final_support U μ hμ⟩
end
end PalomarChallenge.Part9Draft

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker BigOperators ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Coordinate alias of the preserved original outer-product identity. -/
theorem rawOuter_mul (A B C D : Operator ι) :
    rawOuter A B * rawOuter C D = pairing B C • rawOuter A D :=
  BoundaryV2.outer_mul A B C D

/-- MD D062(b.i). Hilbert–Schmidt norm in the challenge's trace convention. -/
def hsLength (A : Operator ι) : ℝ := Real.sqrt (pairing A A).re
/-- MD D062(b.i). Hilbert–Schmidt normalization, including zero input. -/
def normalizedQ (A : Operator ι) : Operator ι := (hsLength A : ℂ)⁻¹ • A
/-- MD D062(b.i). The normalized rank-one operator corner. -/
def normalizedCorner (A : Operator ι) : Superoperator ι :=
  rawOuter (normalizedQ A) (normalizedQ A)
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
open Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- MD D062(b.ii). Spectral square root, with zero value for a non-Hermitian input. -/
def positiveSqrt (A : Operator ι) : Operator ι :=
  if h : A.IsHermitian then
    let U : Operator ι := h.eigenvectorUnitary
    U * Matrix.diagonal (fun i => (Real.sqrt (h.eigenvalues i) : ℂ)) * Uᴴ
  else 0

/-- MD D062(b.ii). Spectral polar factor with zero inverse on the kernel. -/
def Pol (A : Operator ι) : Operator ι :=
  let h := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Operator ι := h.eigenvectorUnitary
  A * U * Matrix.diagonal (fun i => ((Real.sqrt (h.eigenvalues i))⁻¹ : ℂ)) * Uᴴ

/-- A quadratic identity forces every Hermitian eigenvalue to be one of its two roots. -/
theorem eigenvalues_of_quadratic (H : Operator ι) (hH : H.IsHermitian) (c : ℝ)
    (hquad : H * H = (c : ℂ) • H) (i : ι) :
    hH.eigenvalues i = 0 ∨ hH.eigenvalues i = c := by
  let Φ := conjStarAlgAut ℂ (Operator ι) (star hH.eigenvectorUnitary)
  have hd := congrArg Φ hquad
  have hdiag : Φ H = Matrix.diagonal (fun q => (hH.eigenvalues q : ℂ)) :=
    hH.conjStarAlgAut_star_eigenvectorUnitary
  simp only [map_mul, map_smul, hdiag] at hd
  have hi := congrArg (fun M : Operator ι => M i i) hd
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.smul_apply, smul_eq_mul] at hi
  have hr : hH.eigenvalues i * hH.eigenvalues i = c * hH.eigenvalues i := by
    exact_mod_cast hi
  have hz : hH.eigenvalues i * (hH.eigenvalues i - c) = 0 := by nlinarith
  exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp

/-- The challenge's spectral square root fixes every orthogonal projection. -/
theorem positiveSqrt_projection (P : Operator ι) (hP : IsProjection P) :
    positiveSqrt P = P := by
  have hH : P.IsHermitian := hP.1
  have hquad : P * P = (1 : ℂ) • P := by simpa using hP.2
  have hf : (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) =
      (fun i => (hH.eigenvalues i : ℂ)) := by
    funext i
    rcases eigenvalues_of_quadratic P hH 1 hquad i with h | h <;> simp [h]
  rw [positiveSqrt, dite_eq_left hH]
  change (hH.eigenvectorUnitary : Operator ι) *
    Matrix.diagonal (fun i => (Real.sqrt (hH.eigenvalues i) : ℂ)) *
      (hH.eigenvectorUnitary : Operator ι)ᴴ = P
  rw [hf]
  exact hH.spectral_theorem.symm

/-- Spectral inverse square root for a positive multiple of a projection. -/
theorem spectral_inverseSqrt_of_scaled_projection
    (H P : Operator ι) (hH : H.IsHermitian) (c : ℝ) (hc : 0 < c)
    (hP : P * P = P) (hHP : H = (c : ℂ) • P) :
    (hH.eigenvectorUnitary : Operator ι) *
        Matrix.diagonal (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) *
          (hH.eigenvectorUnitary : Operator ι)ᴴ =
      ((Real.sqrt c : ℂ)⁻¹) • P := by
  have hquad : H * H = (c : ℂ) • H := by
    rw [hHP, Matrix.smul_mul, Matrix.mul_smul, hP, smul_smul]
  let t : ℂ := (Real.sqrt c : ℂ)⁻¹ / (c : ℂ)
  have hf : (fun i => ((Real.sqrt (hH.eigenvalues i))⁻¹ : ℂ)) =
      (fun i => t * (hH.eigenvalues i : ℂ)) := by
    funext i
    rcases eigenvalues_of_quadratic H hH c hquad i with h | h
    · simp [h]
    · simp only [h]
      have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
      dsimp [t]
      field_simp
  have hspectral : (hH.eigenvectorUnitary : Operator ι) *
      Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
        (hH.eigenvectorUnitary : Operator ι)ᴴ = H := hH.spectral_theorem.symm
  rw [hf]
  change (hH.eigenvectorUnitary : Operator ι) *
    Matrix.diagonal (t • (fun i => (hH.eigenvalues i : ℂ))) *
      (hH.eigenvectorUnitary : Operator ι)ᴴ = _
  rw [Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul, hspectral, hHP, smul_smul]
  congr 1
  dsimp [t]
  have hcC : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  exact div_mul_cancel₀ _ hcC

/-- The exact spectral polar definition for a matrix with one positive singular value. -/
theorem Pol_of_scaled_projection (A P : Operator ι) (c : ℝ) (hc : 0 < c)
    (hP : P * P = P) (hAP : A * P = A) (hAHA : Aᴴ * A = (c : ℂ) • P) :
    Pol A = ((Real.sqrt c : ℂ)⁻¹) • A := by
  have hinv := spectral_inverseSqrt_of_scaled_projection (Aᴴ * A) P
    (Matrix.isHermitian_conjTranspose_mul_self A) c hc hP hAHA
  let U : Operator ι := (Matrix.isHermitian_conjTranspose_mul_self A).eigenvectorUnitary
  let D : Operator ι := Matrix.diagonal (fun i =>
    ((Real.sqrt ((Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues i))⁻¹ : ℂ))
  change A * U * D * Uᴴ = _
  calc
    A * U * D * Uᴴ = A * (U * D * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hinv, Matrix.mul_smul, hAP]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem pairing_self_nonneg (A : Operator ι) : 0 ≤ pairing A A :=
  (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg

omit [DecidableEq ι] in
theorem pairing_self_eq_hsLength_sq (A : Operator ι) :
    pairing A A = ((hsLength A)^2 : ℝ) := by
  have h := pairing_self_nonneg A
  rw [hsLength, Real.sq_sqrt h.1]
  exact Complex.eq_re_of_ofReal_le h

omit [DecidableEq ι] in
theorem hsLength_pos (A : Operator ι) (hA : A ≠ 0) : 0 < hsLength A := by
  have hn : pairing A A ≠ 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr hA
  have hnonneg : 0 ≤ hsLength A := Real.sqrt_nonneg _
  apply lt_of_le_of_ne hnonneg
  intro hz
  apply hn
  rw [pairing_self_eq_hsLength_sq, ← hz]
  norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem rawOuter_smul (c d : ℂ) (A B : Operator ι) :
    rawOuter (c • A) (d • B) = (c * star d) • rawOuter A B := by
  ext p q
  simp only [rawOuter, Matrix.vecMulVec_apply, vec, Matrix.smul_apply,
    Pi.star_apply, star_mul, smul_eq_mul]
  ring

omit [DecidableEq ι] in
theorem normalizedCorner_eq_line (A : Operator ι) :
    normalizedCorner A = (pairing A A)⁻¹ • rawOuter A A := by
  rw [normalizedCorner, normalizedQ, rawOuter_smul]
  congr 1
  rw [pairing_self_eq_hsLength_sq]
  push_cast
  simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal, pow_two, mul_inv_rev]

theorem normalizedCorner_projection (A : Operator ι) : IsProjection (normalizedCorner A) := by
  rw [normalizedCorner_eq_line]
  constructor
  · have hadj : (rawOuter A A)ᴴ = rawOuter A A := BoundaryV2.outer_adjoint A A
    rw [Matrix.conjTranspose_smul, hadj]
    congr 1
    rw [pairing_self_eq_hsLength_sq]
    simp
  · exact BoundaryV2.operatorLineProjection_idempotent A

theorem normalizedCorner_product (A B : Operator ι) (hA : A ≠ 0)
    (hAB : pairing A B = pairing A A) :
    normalizedCorner A * normalizedCorner B = (pairing B B)⁻¹ • rawOuter A B := by
  rw [normalizedCorner_eq_line, normalizedCorner_eq_line]
  exact BoundaryV2.operatorLineProjection_mul_of_left_pairing A B
    (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr hA) hAB

omit [DecidableEq ι] in
theorem normalizedCorner_smul (c : ℂ) (hc : c ≠ 0) (A : Operator ι) :
    normalizedCorner (c • A) = normalizedCorner A := by
  rw [normalizedCorner_eq_line, normalizedCorner_eq_line, rawOuter_smul]
  simp only [pairing, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, smul_smul]
  congr 1
  rw [mul_inv_rev, mul_inv_rev]
  have hcs : star c ≠ 0 := star_ne_zero.mpr hc
  field_simp
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem cornerProduct_gram (A B : Operator ι) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : pairing A B = pairing A A) :
    (normalizedCorner A * normalizedCorner B)ᴴ * (normalizedCorner A * normalizedCorner B) =
      (((hsLength A / hsLength B)^2 : ℝ) : ℂ) • normalizedCorner B := by
  have hprod := normalizedCorner_product A B hA hAB
  have hadj : (rawOuter A B)ᴴ = rawOuter B A := BoundaryV2.outer_adjoint A B
  rw [hprod, Matrix.conjTranspose_smul, hadj, Matrix.smul_mul, Matrix.mul_smul,
    rawOuter_mul, normalizedCorner_eq_line]
  simp only [smul_smul]
  congr 1
  change star (pairing B B)⁻¹ * ((pairing B B)⁻¹ * pairing A A) = _
  rw [pairing_self_eq_hsLength_sq A, pairing_self_eq_hsLength_sq B]
  push_cast
  simp only [map_inv₀, map_pow, Complex.star_def, Complex.conj_ofReal]
  have hna : (hsLength A : ℂ) ≠ 0 := by exact_mod_cast (hsLength_pos A hA).ne'
  have hnb : (hsLength B : ℂ) ≠ 0 := by exact_mod_cast (hsLength_pos B hB).ne'
  field_simp

/-- MD G024(b). The actual spectral polar of the corner square-root product. -/
theorem polar_of_normalizedCorners (A B : Operator ι) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : pairing A B = pairing A A) :
    Pol (positiveSqrt (normalizedCorner A) * positiveSqrt (normalizedCorner B)) =
      (((hsLength A * hsLength B : ℝ) : ℂ)⁻¹) • rawOuter A B := by
  have hnA := hsLength_pos A hA
  have hnB := hsLength_pos B hB
  have hr : 0 < (hsLength A / hsLength B)^2 := sq_pos_of_pos (div_pos hnA hnB)
  have hAP : (normalizedCorner A * normalizedCorner B) * normalizedCorner B =
      normalizedCorner A * normalizedCorner B := by
    rw [Matrix.mul_assoc, (normalizedCorner_projection B).2]
  rw [positiveSqrt_projection _ (normalizedCorner_projection A),
    positiveSqrt_projection _ (normalizedCorner_projection B)]
  rw [Pol_of_scaled_projection _ _ _ hr (normalizedCorner_projection B).2 hAP
    (cornerProduct_gram A B hA hB hAB), normalizedCorner_product A B hA hAB, smul_smul]
  congr 1
  rw [Real.sqrt_sq_eq_abs, abs_of_pos (div_pos hnA hnB), pairing_self_eq_hsLength_sq]
  push_cast
  have hna : (hsLength A : ℂ) ≠ 0 := by exact_mod_cast hnA.ne'
  have hnb : (hsLength B : ℂ) ≠ 0 := by exact_mod_cast hnB.ne'
  field_simp

/-- The spectral polar has the predecessor and child corners as its initial and final supports. -/
theorem normalizedCorner_polar_certificate (A B : Operator ι) (hA : A ≠ 0) (hB : B ≠ 0)
    (hAB : pairing A B = pairing A A) :
    let T := Pol (positiveSqrt (normalizedCorner A) * positiveSqrt (normalizedCorner B))
    Tᴴ * T = normalizedCorner B ∧ T * Tᴴ = normalizedCorner A ∧
      adjointAction T (normalizedCorner B) = normalizedCorner A := by
  let T := Pol (positiveSqrt (normalizedCorner A) * positiveSqrt (normalizedCorner B))
  have hT : T = BoundaryV2.rankOnePolarTransport A B :=
    polar_of_normalizedCorners A B hA hB hAB
  have hAA : Matrix.trace (Aᴴ * A) = ((hsLength A)^2 : ℝ) := pairing_self_eq_hsLength_sq A
  have hBB : Matrix.trace (Bᴴ * B) = ((hsLength B)^2 : ℝ) := pairing_self_eq_hsLength_sq B
  have ha : 0 < (hsLength A)^2 := sq_pos_of_pos (hsLength_pos A hA)
  have hb : 0 < (hsLength B)^2 := sq_pos_of_pos (hsLength_pos B hB)
  have hi := BoundaryV2.rankOnePolarTransport_initialSupport A B _ _ hAA hBB ha hb
  have hf := BoundaryV2.rankOnePolarTransport_finalSupport A B _ _ hAA hBB ha hb
  have hc := BoundaryV2.rankOnePolarTransport_carriesSupport A B _ _ hAA hBB ha hb
  change Tᴴ * T = normalizedCorner B ∧ T * Tᴴ = normalizedCorner A ∧
    adjointAction T (normalizedCorner B) = normalizedCorner A
  rw [hT, normalizedCorner_eq_line A, normalizedCorner_eq_line B]
  exact ⟨hi, hf, hc⟩
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

section Pairing
variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem pairing_kronecker (A B : Operator ι) (C D : Operator κ) :
    pairing (A ⊗ₖ C) (B ⊗ₖ D) = pairing A B * pairing C D := by
  rw [pairing, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.trace_kronecker]
  rfl

theorem projection_overlap (P : Superoperator ι) (hP : IsProjection P) (X : Operator ι) :
    pairing (act P X) X = pairing (act P X) (act P X) := by
  unfold pairing
  rw [← BoundaryV2.trace_pair, ← BoundaryV2.trace_pair]
  change star (P *ᵥ vec X) ⬝ᵥ vec X = star (P *ᵥ vec X) ⬝ᵥ (P *ᵥ vec X)
  simp only [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hP.1,
    Matrix.mulVec_mulVec, hP.2]
end Pairing

/-- MD N003(a). Complete predecessor in the child comparison grade. -/
def predecessorQ (V : ParentDirections) (k : ℕ) (j : Word k) : Operator (FrameIndex (k+1)) :=
  Q k j ⊗ₖ act (V k j) 1
/-- MD N003(a). The actual selected Pauli component in the same grade. -/
def selectedQ (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) : Operator (FrameIndex (k+1)) :=
  Q k j ⊗ₖ act (pauliLine μ) (act (V k j) 1)
/-- MD G024(b). The challenge's spectral polar of the two corner square roots. -/
def polarStep (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  Pol (positiveSqrt (normalizedCorner (selectedQ V k j μ)) *
    positiveSqrt (normalizedCorner (predecessorQ V k j)))

theorem selectedQ_overlap (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :
    pairing (selectedQ V k j μ) (predecessorQ V k j) =
      pairing (selectedQ V k j μ) (selectedQ V k j μ) := by
  have hP : IsProjection (pauliLine μ) :=
    ⟨BoundaryV2.pauliLine_selfadjoint μ, by simpa using pauliLine_product μ μ⟩
  change pairing (Q k j ⊗ₖ act (pauliLine μ) (act (V k j) 1))
      (Q k j ⊗ₖ act (V k j) 1) =
    pairing (Q k j ⊗ₖ act (pauliLine μ) (act (V k j) 1))
      (Q k j ⊗ₖ act (pauliLine μ) (act (V k j) 1))
  rw [pairing_kronecker, pairing_kronecker, projection_overlap _ hP]

theorem predecessorQ_ne_zero_of_selected (V : ParentDirections) (k : ℕ) (j : Word k)
    (μ : Fin 4) (hμ : selectedQ V k j μ ≠ 0) : predecessorQ V k j ≠ 0 := by
  intro hz
  have hne : pairing (selectedQ V k j μ) (selectedQ V k j μ) ≠ 0 :=
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff.not.mpr hμ
  apply hne
  rw [← selectedQ_overlap, hz]
  simp [pairing]

/-- MD G024(b). Exact positive overlap, spectral polar formula and support transport. -/
theorem bures_temporal_ray (V : ParentDirections) (_hV : UnitaryDirections V) (k : ℕ)
    (j : Word k) (μ : Fin 4) (hμ : selectedQ V k j μ ≠ 0) :
    pairing (selectedQ V k j μ) (predecessorQ V k j) =
      pairing (selectedQ V k j μ) (selectedQ V k j μ) ∧
    0 < (pairing (selectedQ V k j μ) (predecessorQ V k j)).re ∧
    polarStep V k j μ =
      (((hsLength (selectedQ V k j μ) * hsLength (predecessorQ V k j) : ℝ) : ℂ)⁻¹) •
        rawOuter (selectedQ V k j μ) (predecessorQ V k j) ∧
    (polarStep V k j μ)ᴴ * polarStep V k j μ = normalizedCorner (predecessorQ V k j) ∧
    polarStep V k j μ * (polarStep V k j μ)ᴴ = normalizedCorner (selectedQ V k j μ) ∧
    adjointAction (polarStep V k j μ) (normalizedCorner (predecessorQ V k j)) =
      normalizedCorner (selectedQ V k j μ) := by
  have hAB := selectedQ_overlap V k j μ
  have hB := predecessorQ_ne_zero_of_selected V k j μ hμ
  have hp := polar_of_normalizedCorners _ _ hμ hB hAB
  have hc := normalizedCorner_polar_certificate _ _ hμ hB hAB
  refine ⟨hAB, ?_, hp, hc⟩
  rw [hAB, pairing_self_eq_hsLength_sq]
  norm_cast
  exact sq_pos_of_pos (hsLength_pos _ hμ)
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker BigOperators ComplexOrder
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem Q_involution (k : ℕ) (w : Word k) :
    (Q k w)ᴴ = Q k w ∧ Q k w * Q k w = 1 := by
  induction k with
  | zero => simp [Q]
  | succ k ih =>
    obtain ⟨w,μ⟩ := w
    obtain ⟨hs,hp⟩ := ih w
    obtain ⟨a,b⟩ := BoundaryV2.involution_step _ _ hs hp μ
    exact ⟨a,b.trans Matrix.one_kronecker_one⟩

theorem Q_pairing (k : ℕ) (w v : Word k) :
    Matrix.trace ((Q k w)ᴴ * Q k v) = if w = v then ((2^k : ℕ) : ℂ) else 0 := by
  induction k with
  | zero =>
    have h : w = v := Subsingleton.elim (α := Unit) w v
    rw [h, (Q_involution 0 v).1, (Q_involution 0 v).2, Matrix.trace_one, frame_card]
    simp
  | succ k ih =>
    obtain ⟨w,μ⟩ := w
    obtain ⟨v,ν⟩ := v
    change Matrix.trace ((Q k w ⊗ₖ pauli μ)ᴴ * (Q k v ⊗ₖ pauli ν)) =
      if (w,μ) = (v,ν) then _ else _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
      ih]
    have hp : Matrix.trace ((pauli μ)ᴴ * pauli ν) = if μ = ν then 2 else 0 :=
      BoundaryV2.pauli_trace_inner μ ν
    rw [hp]
    by_cases h : w = v <;> by_cases h' : μ = ν <;> simp [h,h',pow_succ]

theorem normalizedCorner_Q (k : ℕ) (j : Word k) :
    normalizedCorner (Q k j) = frameCorner k j := by
  rw [normalizedCorner_eq_line]
  simp only [pairing, Q_pairing, ite_true, Nat.cast_pow, Nat.cast_ofNat, frameCorner, frameElement]

theorem pairing_act_unitary (F : Superoperator ι) (hF : IsMatrixUnitary F) (A B : Operator ι) :
    pairing (act F A) (act F B) = pairing A B := by
  unfold pairing
  rw [← BoundaryV2.trace_pair, ← BoundaryV2.trace_pair]
  change star (F *ᵥ vec A) ⬝ᵥ (F *ᵥ vec B) = star (vec A) ⬝ᵥ vec B
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    hF.1, Matrix.one_mulVec]

theorem normalizedCorner_act_unitary (F : Superoperator ι) (hF : IsMatrixUnitary F)
    (A : Operator ι) :
    normalizedCorner (act F A) = adjointAction F (normalizedCorner A) := by
  rw [normalizedCorner_eq_line, normalizedCorner_eq_line, pairing_act_unitary F hF,
    adjointAction, Matrix.mul_smul, Matrix.smul_mul]
  exact congrArg ((pairing A A)⁻¹ • ·) (BoundaryV2.relative_outer F F A A).symm
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker BigOperators ComplexOrder
/-- MD G012. Regroups inherited-support and new-factor row-column indices. -/ def operatorStepIndex (k : ℕ) :
    ((FrameIndex k × Fin 2) × (FrameIndex k × Fin 2)) ≃
      ((FrameIndex k × FrameIndex k) × WindowIndex) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
/-- MD G012. Star-algebra coordinate identification separating the inherited factor from the window. -/ def tensorCoordinates (k : ℕ) : Superoperator (FrameIndex (k+1)) ≃⋆ₐ[ℂ] Operator ((FrameIndex k × FrameIndex k) × WindowIndex) :=
  Matrix.reindexStarAlgEquiv ℂ ℂ (operatorStepIndex k)
/-- MD D040. Window operator amplified by the identity on the inherited operator factor. -/ def liftWindow (k : ℕ) (W : WindowOperator) : Superoperator (FrameIndex (k+1)) :=
  (tensorCoordinates k).symm ((1 : Superoperator (FrameIndex k)) ⊗ₖ W)
theorem tensorCoordinates_symm_unitary (k : ℕ)
    {U : Operator ((FrameIndex k × FrameIndex k) × WindowIndex)}
    (hU : IsMatrixUnitary U) : IsMatrixUnitary ((tensorCoordinates k).symm U) := by
  constructor
  · simpa only [← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg (tensorCoordinates k).symm hU.1
  · simpa only [← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg (tensorCoordinates k).symm hU.2

theorem liftWindow_unitary (k : ℕ) {U : WindowOperator} (hU : IsMatrixUnitary U) :
    IsMatrixUnitary (liftWindow k U) :=
  tensorCoordinates_symm_unitary k (BoundaryV2.boundaryPrefix_unitary hU)

theorem windowLeft_unitary (μ : Fin 4) : IsMatrixUnitary (windowLeft μ) :=
  BoundaryV2.windowBranch_unitary μ
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem matrixUnitary_adjoint {U : Operator ι} (hU : IsMatrixUnitary U) :
    IsMatrixUnitary Uᴴ := BoundaryV2.isMatrixUnitary_adjoint hU
omit [DecidableEq ι] in
theorem act_twoSided (A B X : Operator ι) : act (twoSided A B) X = A * X * B :=
  BoundaryV2.act_twoSided A B X
omit [Fintype ι] [DecidableEq ι] in
theorem twoSided_adjoint (A B : Operator ι) :
    (twoSided A B)ᴴ = twoSided Aᴴ Bᴴ := BoundaryV2.twoSided_adjoint A B
end
end
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
/-- MD G012. Regroups inherited-support and new-factor row-column indices. -/ def operatorStepIndex (k : ℕ) :
    ((FrameIndex k × Fin 2) × (FrameIndex k × Fin 2)) ≃
      ((FrameIndex k × FrameIndex k) × WindowIndex) where
  toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv := by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
/-- MD G012. Star-algebra coordinate identification separating the inherited factor from the window. -/ def tensorCoordinates (k : ℕ) : Superoperator (FrameIndex (k+1)) ≃⋆ₐ[ℂ] Operator ((FrameIndex k × FrameIndex k) × WindowIndex) :=
  Matrix.reindexStarAlgEquiv ℂ ℂ (operatorStepIndex k)
/-- MD D040. Window operator amplified by the identity on the inherited operator factor. -/ def liftWindow (k : ℕ) (W : WindowOperator) : Superoperator (FrameIndex (k+1)) :=
  (tensorCoordinates k).symm ((1 : Superoperator (FrameIndex k)) ⊗ₖ W)

theorem selectedQ_normalizedCorner (V : ParentDirections) (k : ℕ) (j : Word k)
    (μ : Fin 4) (hμ : selectedQ V k j μ ≠ 0) :
    normalizedCorner (selectedQ V k j μ) = frameCorner (k+1) (j,μ) := by
  let c : ℂ := (2 : ℂ)⁻¹ * pairing (pauli μ) (act (V k j) 1)
  have hcomp : act (pauliLine μ) (act (V k j) 1) = c • pauli μ :=
    BoundaryV2.pauli_measurement μ (act (V k j) 1)
  have hsel : selectedQ V k j μ = c • Q (k+1) (j,μ) := by
    change Q k j ⊗ₖ act (pauliLine μ) (act (V k j) 1) = c • (Q k j ⊗ₖ pauli μ)
    rw [hcomp, Matrix.kronecker_smul]
  have hc : c ≠ 0 := by
    intro hz
    apply hμ
    rw [hsel, hz, zero_smul]
  rw [hsel, normalizedCorner_smul c hc]
  exact normalizedCorner_Q (k+1) (show Word (k+1) from (j,μ))

theorem liftWindow_windowLeft (k : ℕ) (μ : Fin 4) :
    liftWindow k (windowLeft μ) = leftAction ((1 : Operator (FrameIndex k)) ⊗ₖ pauli μ) := by
  apply Matrix.ext
  rintro ⟨⟨a,r⟩,⟨b,s⟩⟩ ⟨⟨c,t⟩,⟨d,u⟩⟩
  change ((1 : Superoperator (FrameIndex k)) (a,b) (c,d) *
    windowLeft μ (r,s) (t,u)) =
      ((1 : Operator (FrameIndex k)) a c * pauli μ r t) *
        (1 : Operator (FrameIndex k × Fin 2)) (d,u) (b,s)
  by_cases hac : a = c <;> by_cases hbd : b = d <;> by_cases hus : u = s <;>
    simp_all [windowLeft, leftAction, twoSided, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Prod.mk.injEq, eq_comm]

theorem liftWindow_windowLeft_selfadjoint (k : ℕ) (μ : Fin 4) :
    (liftWindow k (windowLeft μ))ᴴ = liftWindow k (windowLeft μ) := by
  rw [liftWindow_windowLeft]
  change (leftAction ((1 : Operator (FrameIndex k)) ⊗ₖ pauli μ) :
    Superoperator (FrameIndex k × Fin 2))ᴴ = leftAction ((1 : Operator (FrameIndex k)) ⊗ₖ pauli μ)
  have hμ : (pauli μ)ᴴ = pauli μ := BoundaryV2.pauli_selfadjoint μ
  rw [leftAction, twoSided_adjoint, Matrix.conjTranspose_kronecker]
  simp only [Matrix.conjTranspose_one, hμ]

theorem liftWindow_windowLeft_child (k : ℕ) (j : Word k) (μ : Fin 4) :
    act ((liftWindow k (windowLeft μ))ᴴ) (Q (k+1) (j,μ)) = Q (k+1) (j,0) := by
  rw [liftWindow_windowLeft_selfadjoint, liftWindow_windowLeft]
  change act (leftAction ((1 : Operator (FrameIndex k)) ⊗ₖ pauli μ))
    (Q k j ⊗ₖ pauli μ) = Q k j ⊗ₖ pauli 0
  have hs : pauli μ * pauli μ = 1 := BoundaryV2.pauli_square μ
  rw [leftAction, act_twoSided, mul_one, ← Matrix.mul_kronecker_mul,
    one_mul, hs]
  rfl

theorem receiving_corner (k : ℕ) (j : Word k) (μ : Fin 4) :
    adjointAction ((liftWindow k (windowLeft μ))ᴴ) (frameCorner (k+1) (j,μ)) =
      frameCorner (k+1) (j,0) := by
  let F := (liftWindow k (windowLeft μ))ᴴ
  have hF : IsMatrixUnitary F := matrixUnitary_adjoint (liftWindow_unitary k (windowLeft_unitary μ))
  calc
    adjointAction F (frameCorner (k+1) (j,μ)) =
        adjointAction F (normalizedCorner (Q (k+1) (j,μ))) :=
      congrArg (adjointAction F) (normalizedCorner_Q (k+1) (j,μ)).symm
    _ = normalizedCorner (act F (Q (k+1) (j,μ))) :=
      (normalizedCorner_act_unitary F hF _).symm
    _ = normalizedCorner (Q (k+1) (j,0)) :=
      congrArg normalizedCorner (liftWindow_windowLeft_child k j μ)
    _ = frameCorner (k+1) (j,0) := normalizedCorner_Q (k+1) (j,0)

theorem receiving_pauliLine (μ : Fin 4) :
    adjointAction (windowLeft μ)ᴴ (pauliLine μ) = pauliLine 0 := by
  have hself : (windowLeft μ)ᴴ = windowLeft μ := by
    rw [windowLeft, leftAction, twoSided_adjoint, Matrix.conjTranspose_one]
    rw [show (pauli μ)ᴴ = pauli μ from BoundaryV2.pauli_selfadjoint μ]
  have hact : act (windowLeft μ) (pauli μ) = pauli 0 := by
    have hs : pauli μ * pauli μ = 1 := BoundaryV2.pauli_square μ
    rw [windowLeft, leftAction, act_twoSided, mul_one, hs]
    rfl
  rw [hself, pauliLine, adjointAction, Matrix.mul_smul, Matrix.smul_mul]
  rw [show windowLeft μ * rawOuter (pauli μ) (pauli μ) * (windowLeft μ)ᴴ =
    rawOuter (act (windowLeft μ) (pauli μ)) (act (windowLeft μ) (pauli μ)) from
      BoundaryV2.relative_outer _ _ _ _, hact]
  rfl

/-- MD G024(b). The actual measured corner and its temporal receiving representation. -/
theorem receiving_temporal_line (V : ParentDirections) (_hV : UnitaryDirections V) (k : ℕ)
    (j : Word k) (μ : Fin 4) (hμ : selectedQ V k j μ ≠ 0) :
    normalizedCorner (selectedQ V k j μ) = frameCorner (k+1) (j,μ) ∧
      adjointAction (liftWindow k (windowLeft μ))ᴴ (normalizedCorner (selectedQ V k j μ)) =
        frameCorner (k+1) (j,0) ∧
      adjointAction (windowLeft μ)ᴴ (pauliLine μ) = pauliLine 0 := by
  rw [selectedQ_normalizedCorner V k j μ hμ]
  exact ⟨rfl, receiving_corner k j μ, receiving_pauliLine μ⟩
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.RecordLift
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def represented (C : Matrix ι κ ℂ) (X : Operator κ) : Operator ι := C*X*Cᴴ
def projection (C : Matrix ι κ ℂ) : Operator ι := C*Cᴴ
def complement (C : Matrix ι κ ℂ) : Operator ι := 1-projection C
def lift (C : Matrix ι κ ℂ) (U : Operator κ) : Operator ι := represented C U+complement C

theorem recovery (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    Cᴴ*represented C X*C=X := by
  simp only [represented,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]
  exact Matrix.mul_one X

theorem represented_injective (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) :
    Function.Injective (represented C) := by
  intro X Y h
  have he := congrArg (fun Z => Cᴴ*Z*C) h
  simpa only [recovery C hC] using he

theorem represented_mul (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X Y : Operator κ) :
    represented C X*represented C Y=represented C (X*Y) := by
  simp only [represented,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]

theorem represented_star (C : Matrix ι κ ℂ) (X : Operator κ) :
    (represented C X)ᴴ=represented C Xᴴ := by
  simp only [represented,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem projection_idem (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) :
    projection C*projection C=projection C := by
  simp only [projection,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]

theorem projection_star (C : Matrix ι κ ℂ) : (projection C)ᴴ=projection C := by
  simp [projection,Matrix.conjTranspose_mul]

theorem projection_left (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    projection C*represented C X=represented C X := by
  simp only [projection,represented,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]

theorem projection_right (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    represented C X*projection C=represented C X := by
  simp only [projection,represented,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]

theorem complement_star (C : Matrix ι κ ℂ) : (complement C)ᴴ=complement C := by
  rw [complement,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,projection_star]

theorem complement_idem (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) :
    complement C*complement C=complement C := by
  unfold complement
  noncomm_ring [projection_idem C hC]

theorem complement_left (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    complement C*represented C X=0 := by
  rw [complement,Matrix.sub_mul,Matrix.one_mul,projection_left C hC,sub_self]

theorem complement_right (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    represented C X*complement C=0 := by
  rw [complement,Matrix.mul_sub,Matrix.mul_one,projection_right C hC,sub_self]

theorem lift_star (C : Matrix ι κ ℂ) (U : Operator κ) : (lift C U)ᴴ=lift C Uᴴ := by
  rw [lift,Matrix.conjTranspose_add,represented_star,complement_star]
  rfl

theorem lift_mul (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (U V : Operator κ) :
    lift C U*lift C V=lift C (U*V) := by
  simp only [lift,Matrix.add_mul,Matrix.mul_add,represented_mul C hC,
    complement_left C hC,complement_right C hC,complement_idem C hC,add_zero,zero_add]

theorem lift_one (C : Matrix ι κ ℂ) : lift C (1:Operator κ)=1 := by
  simp only [lift,represented,Matrix.mul_one,complement,projection]
  abel

theorem lift_unitary (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (U : Operator κ)
    (hU : IsMatrixUnitary U) : IsMatrixUnitary (lift C U) := by
  constructor <;> rw [lift_star,lift_mul C hC]
  · rw [hU.1,lift_one]
  · rw [hU.2,lift_one]

theorem same_lift_of_matched_frames (C : Matrix ι κ ℂ)
    (T U V : Operator κ) (hT : IsMatrixUnitary T) (hmatch : V*T=T*U) :
    lift (C*Tᴴ) V=lift C U := by
  have hv : Tᴴ*V*T=U := by
    rw [Matrix.mul_assoc,hmatch,← Matrix.mul_assoc,hT.1,Matrix.one_mul]
  have hp : projection (C*Tᴴ)=projection C := by
    simp only [projection,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᴴ T,hT.1,Matrix.one_mul]
  unfold lift
  rw [show complement (C*Tᴴ)=complement C by rw [complement,hp]; rfl]
  congr 1
  simpa only [represented,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] using congrArg (represented C) hv

theorem lift_column (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1)
    (U : Operator κ) : lift C U*C=C*U := by
  simp only [lift,represented,complement,projection,Matrix.add_mul,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_assoc,hC,Matrix.mul_one,sub_self,add_zero]
end
end PalomarChallenge.RecordLift
namespace PalomarChallenge.GaugeStatements
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped Matrix Kronecker BigOperators

/-- Coordinate form of the source closed dilation's right parent factor. -/
theorem linkColumn_factor (V : WindowOperator) :
    linkColumn V = linkColumn 1 * Matrix.fromBlocks V 0 0 V := by
  ext ⟨μ,a⟩ b
  rcases b with b | b <;>
    simp [linkColumn, closedDilation, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks, Matrix.one_apply]
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.GaugeStatements
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
open scoped Matrix Kronecker BigOperators

theorem linkPauliColumn_factor (V : WindowOperator) :
    linkPauliColumn V = linkPauliColumn 1 * Matrix.fromBlocks V 0 0 V := by
  unfold linkPauliColumn
  rw [linkColumn_factor V, Matrix.mul_assoc]

/-- Existing operator-lift coordinates of unitary conjugation. -/
theorem operatorLift_barred {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : Operator ι) : PartVSourceInclusion.operatorLift U = barred U := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [PartVSourceInclusion.operatorLift, barred, twoSided,
    Matrix.kroneckerMap_apply, Matrix.map_apply, Matrix.conjTranspose_apply]

/-- Both orientations use the same parent-coordinate change on the fixed inclusion. -/
theorem linkRecordInclusion_factor (V : WindowOperator) :
    linkRecordInclusion V = linkRecordInclusion 1 *
      barred (Matrix.fromBlocks V 0 0 V) := by
  change PartVSourceInclusion.operatorLift (linkPauliColumn V) =
    PartVSourceInclusion.operatorLift (linkPauliColumn 1) * _
  rw [linkPauliColumn_factor, PartVSourceInclusion.operatorLift_mul, operatorLift_barred]

theorem linkBasis_unitary (V : WindowOperator) (hV : IsMatrixUnitary V) :
    IsMatrixUnitary (barred (Matrix.fromBlocks V 0 0 V)) := by
  apply BoundaryV2.barredUnitary_unitary
  constructor <;>
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      hV.1, hV.2, Matrix.fromBlocks_one]

/-- The source lift through the fixed complete two-orientation inclusion. -/
def recordLift (S : LinkAction) : Operator RecordIndex :=
  RecordLift.lift (linkRecordInclusion 1) S

/-- Source action written in the parent coordinates of that same inclusion. -/
def incomingRecordAction (V : WindowOperator) (S : LinkAction) : LinkAction :=
  adjointAction (barred (Matrix.fromBlocks V 0 0 V))ᴴ S

theorem recordLift_one : recordLift (1 : LinkAction) = 1 :=
  RecordLift.lift_one _

theorem recordLift_mul (S T : LinkAction) :
    recordLift S * recordLift T = recordLift (S*T) :=
  RecordLift.lift_mul _ (linkRecordInclusion_gram 1 ⟨by simp,by simp⟩) S T

theorem recordLift_unitary (S : LinkAction) (hS : IsMatrixUnitary S) :
    IsMatrixUnitary (recordLift S) :=
  RecordLift.lift_unitary _ (linkRecordInclusion_gram 1 ⟨by simp,by simp⟩) S hS

theorem recordLift_kernel (S : LinkAction) : recordLift S = 1 ↔ S = 1 := by
  constructor
  · intro h
    have hh : RecordLift.lift (linkRecordInclusion 1) S =
        RecordLift.lift (linkRecordInclusion 1) 1 := h.trans recordLift_one.symm
    change RecordLift.represented (linkRecordInclusion 1) S +
        RecordLift.complement (linkRecordInclusion 1) =
      RecordLift.represented (linkRecordInclusion 1) 1 +
        RecordLift.complement (linkRecordInclusion 1) at hh
    exact RecordLift.represented_injective _
      (linkRecordInclusion_gram 1 ⟨by simp,by simp⟩) (add_right_cancel hh)
  · rintro rfl
    exact recordLift_one

theorem recordLift_same_parent (V : WindowOperator) (hV : IsMatrixUnitary V)
    (S : LinkAction) :
    RecordLift.lift (linkRecordInclusion V) (incomingRecordAction V S) = recordLift S := by
  let B : LinkAction := barred (Matrix.fromBlocks V 0 0 V)
  have hB := linkBasis_unitary V hV
  have hm : incomingRecordAction V S * Bᴴ = Bᴴ * S := by
    simp only [incomingRecordAction, adjointAction, B, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, hB.2, Matrix.mul_one]
  have he := RecordLift.same_lift_of_matched_frames (linkRecordInclusion 1)
    Bᴴ S (incomingRecordAction V S) (BoundaryV2.isMatrixUnitary_adjoint hB) hm
  simpa only [Matrix.conjTranspose_conjTranspose, ← linkRecordInclusion_factor,
    B, recordLift] using he

/-- The same closed record operator implements the source action at every unitary parent. -/
theorem recordLift_recording (V : WindowOperator) (hV : IsMatrixUnitary V)
    (S : LinkAction) :
    recordLift S * linkRecordInclusion V =
      linkRecordInclusion V * incomingRecordAction V S := by
  rw [← recordLift_same_parent V hV S]
  exact RecordLift.lift_column _ (linkRecordInclusion_gram V hV) _

/-- The existing lift applied to every element of one supplied carrier representation. -/
def closedRecordHom (ρ : Unit32 →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ) :
    Unit32 →* Matrix.unitaryGroup RecordIndex ℂ where
  toFun G := ⟨recordLift (ρ G : LinkAction), recordLift_unitary _
    ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩⟩
  map_one' := by
    apply Subtype.ext
    change recordLift (ρ 1 : LinkAction) = 1
    rw [map_one]
    exact recordLift_one
  map_mul' G H := by
    apply Subtype.ext
    change recordLift (ρ (G*H) : LinkAction) =
      recordLift (ρ G : LinkAction) * recordLift (ρ H : LinkAction)
    rw [map_mul]
    exact (recordLift_mul _ _).symm

/-- The same representation expressed in each actual parent's coordinates. -/
def frameRecordHom (V : WindowOperator) (hV : IsMatrixUnitary V)
    (ρ : Unit32 →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ) :
    Unit32 →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ where
  toFun G := ⟨incomingRecordAction V (ρ G : LinkAction), by
    change IsMatrixUnitary (incomingRecordAction V (ρ G : LinkAction))
    let B : LinkAction := barred (Matrix.fromBlocks V 0 0 V)
    have hB := linkBasis_unitary V hV
    simpa only [incomingRecordAction, adjointAction, Matrix.conjTranspose_conjTranspose,
      IsMatrixUnitary, BoundaryV2.IsMatrixUnitary] using
      BoundaryV2.isMatrixUnitary_mul (ι := LinkIndex × LinkIndex)
      (BoundaryV2.isMatrixUnitary_mul (ι := LinkIndex × LinkIndex)
        (BoundaryV2.isMatrixUnitary_adjoint (ι := LinkIndex × LinkIndex) hB)
        (show IsMatrixUnitary (ρ G : LinkAction) from
          ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩)) hB⟩
  map_one' := by
    apply Subtype.ext
    change incomingRecordAction V (ρ 1 : LinkAction) = 1
    rw [map_one]
    simpa only [incomingRecordAction, adjointAction, Matrix.conjTranspose_conjTranspose,
      Submonoid.coe_one, Matrix.mul_one] using (linkBasis_unitary V hV).1
  map_mul' G H := by
    apply Subtype.ext
    change incomingRecordAction V (ρ (G*H) : LinkAction) =
      incomingRecordAction V (ρ G : LinkAction) * incomingRecordAction V (ρ H : LinkAction)
    rw [map_mul]
    exact (RecordLift.represented_mul (barred (Matrix.fromBlocks V 0 0 V))ᴴ
      (by simpa only [Matrix.conjTranspose_conjTranspose] using (linkBasis_unitary V hV).2)
      (ρ G : LinkAction) (ρ H : LinkAction)).symm

/-- The recording field uses one closed homomorphism for the entire parent family. -/
theorem common_recording (ρ : Unit32 →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ)
    (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (G : Unit32) :
    (closedRecordHom ρ G : Operator RecordIndex) * linkRecordInclusion (V k j) =
      linkRecordInclusion (V k j) * (frameRecordHom (V k j) (hV k j) ρ G : LinkAction) :=
  recordLift_recording _ (hV k j) _

theorem closedRecordHom_kernel
    (ρ : Unit32 →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ) (G : Unit32) :
    closedRecordHom ρ G = 1 ↔ ρ G = 1 := by
  constructor
  · intro h
    have hh := congrArg
      (fun U : Matrix.unitaryGroup RecordIndex ℂ => (U : Operator RecordIndex)) h
    change recordLift (ρ G : LinkAction) = 1 at hh
    apply Subtype.ext
    exact (recordLift_kernel (ρ G : LinkAction)).mp hh
  · intro h
    apply Subtype.ext
    change recordLift (ρ G : LinkAction) = 1
    rw [h]
    exact recordLift_one
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped Matrix BigOperators
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem act_one (X : Operator ι) : act (1 : Superoperator ι) X = X := by
  ext a b
  simp [act, vec]
omit [DecidableEq ι] in
theorem act_mul (F G : Superoperator ι) (X : Operator ι) :
    act (F * G) X = act F (act G X) := by
  ext a b
  exact congrFun (Matrix.mulVec_mulVec (vec X) F G).symm (a,b)
omit [DecidableEq ι] in
theorem barred_mul (U V : Operator ι) : barred U * barred V = barred (U * V) :=
  BoundaryV2.barredUnitary_mul U V
omit [Fintype ι] [DecidableEq ι] in
theorem barred_adjoint (U : Operator ι) : (barred U)ᴴ = barred Uᴴ :=
  BoundaryV2.barredUnitary_adjoint U
theorem barred_unitary {U : Operator ι} (hU : IsMatrixUnitary U) :
    IsMatrixUnitary (barred U) := BoundaryV2.barredUnitary_unitary hU
omit [DecidableEq ι] in
theorem barred_plaquette (U V : Operator ι) :
    barred (plaquette U V) = barred U * barred V * (barred U)ᴴ * (barred V)ᴴ := by
  rw [barred_adjoint, barred_adjoint, barred_mul, barred_mul, barred_mul]
  rfl
/-- MD D044. Ordered product of the actual child windows along a continuation. -/ def pathComparison (V : ParentDirections) (k : ℕ) (j : Word k) :
    (n : ℕ) → Word n → WindowOperator
  | 0, _ => 1
  | n+1, (η,σ) => childWindow V (k+n) (appendWord j n η) σ * pathComparison V k j n η
end
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators Matrix Kronecker ComplexOrder
/-- MD D062(f). Selects the μ block, subtracts its one-hop origin and applies the branch transport. -/ def advanceEventObservable (g : EventRepresentation) (k : ℕ) (j : Word k) (n : ℕ) (μ : Fin 4) (A : Fin 4 → Operator (Word (n+1))) : Fin 4 → Operator (Word n) :=
  fun α => ∑ β : Fin 4, (g.transport k j μ α β : ℂ) •
    ((A β).submatrix (firstWord n μ) (firstWord n μ) -
      (g.events k j 1 ((),μ) β : ℂ) • (1 : Operator (Word n)))
/-- MD D062(f). Selected μ block of a lifted coordinate observable before rebasing. -/
def selectedCoordinate (g : EventRepresentation) (k : ℕ) (j : Word k) (n m : ℕ) (μ α : Fin 4) : Operator (Word n × Copies SourceIndex m) :=
  fun (η,a) (ξ,b) => recordLift (n+1) m
    (coordinateObservable (n+1) (g.events k j (n+1)) α)
    (firstWord n μ η,a) (firstWord n μ ξ,b)
/-- MD D063(a). Commutator of the two real event-direction transports. -/
def tangentCurvature (g : EventRepresentation) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  g.transport k j μ * g.transport k j ν - g.transport k j ν * g.transport k j μ
/-- MD D063(a). Closed product of two real transports and their inverses. -/ def tangentLoop (g : EventRepresentation) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  g.transport k j μ * g.transport k j ν *
    (g.transport k j μ)⁻¹ * (g.transport k j ν)⁻¹
/-- MD D063(a). Comparison of the two successive-advance orders μν and νμ. -/ def successiveWindowLoop (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  pathComparison V k j 2 (((),ν),μ) * (pathComparison V k j 2 (((),μ),ν))ᴴ
/-- MD D062(e). Squared interval to a reference event in the represented displacement basis. -/ def geometricIntervalComponents (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (reference : EventPoint) : Word L → ℂ := fun η =>
  (minkowskiInterval ((eventBasis g k j L η)⁻¹ *ᵥ
    (g.events k j L η - reference)) : ℂ)
/-- MD D063(b). Curvature components after transforming both endomorphism and both plane indices. -/
def leafRiemann (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (α β γ δ : Fin 4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 4, ∑ b : Fin 4,
    eventBasis g k j L η α a *
    tangentCurvature g (k+L) (appendWord j L η) μ ν a b *
    (eventBasis g k j L η)⁻¹ b β *
    (eventBasis g k j L η)⁻¹ μ γ * (eventBasis g k j L η)⁻¹ ν δ
/-- MD D063(b). Ricci contraction of the represented curvature components. -/ def leafRicci (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) : EventMatrix := fun α β => ∑ γ : Fin 4, leafRiemann g k j L η γ α γ β
/-- MD D063(b). Contraction of the represented Ricci matrix with the inverse represented metric. -/ def leafScalar (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, (leafMetric g k j L η)⁻¹ α β * leafRicci g k j L η α β
/-- MD D063(b). Represented Ricci matrix minus half its scalar contraction times the represented metric. -/ def leafEinstein (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :=
  leafRicci g k j L η - (leafScalar g k j L η / 2) • leafMetric g k j L η
/-- MD G027(a). Represented curvature with the first index lowered by the represented metric. -/
def loweredRiemann (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (α β γ δ : Fin 4) : ℝ :=
  ∑ a : Fin 4, leafMetric g k j L η α a * leafRiemann g k j L η a β γ δ
/-- MD G027(a). Algebraic curvature symmetries: pair antisymmetry, pair interchange and the cyclic identity. -/ def RiemannSymmetries (R : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ a b c d, R a b c d = -R b a c d) ∧
  (∀ a b c d, R a b c d = -R a b d c) ∧
  (∀ a b c d, R a b c d = R c d a b) ∧
  (∀ a b c d, R a b c d + R a c d b + R a d b c = 0)
/-- MD G025(a); G026(a); G026(b); G027(a). Requirements for generated coordinates, Lorentz transports, loop agreement and curvature symmetries. -/ structure RealizesGeometry (V : ParentDirections) (g : EventRepresentation) : Prop where
  origin : ∀ k j, g.events k j 0 () = 0
  update : ∀ k j n μ α,
    coordinateObservable n (g.events (k+1) (j,μ) n) α =
      advanceEventObservable g k j n μ
        (fun β => coordinateObservable (n+1) (g.events k j (n+1)) β) α
  nondegenerate : ∀ k j L η, Matrix.det (eventBasis g k j L η) ≠ 0
  tangent_injective : ∀ k j, Function.Injective (g.tangent k j)
  temporal_line : ∀ k j, g.tangent k j ![1,0,0,0] = pauliLine 0
  step_action : ∀ k j μ v,
    act (barred (childWindow V k j μ)) (g.tangent k j v) =
      g.tangent k j (g.transport k j μ *ᵥ v)
  step_invertible : ∀ k j μ, Matrix.det (g.transport k j μ) ≠ 0
  metric_compatible : ∀ k j μ,
    (g.transport k j μ)ᵀ * minkowskiForm * g.transport k j μ = minkowskiForm
  successive_loop : ∀ k j μ ν v,
    act (barred (successiveWindowLoop V k j μ ν)) (g.tangent k j v) =
      g.tangent k j (tangentLoop g k j μ ν *ᵥ v)
  common_event_metric : ∀ k j L η ξ, g.events k j L η = g.events k j L ξ →
    leafMetric g k j L η = leafMetric g k j L ξ
  riemann_symmetries : ∀ k j L η, RiemannSymmetries (loweredRiemann g k j L η)

theorem tangent_step_adjoint (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (μ : Fin 4) (v : EventPoint) :
    act (barred (childWindow V k j μ))ᴴ (g.tangent k j v) =
      g.tangent k j ((g.transport k j μ)⁻¹ *ᵥ v) := by
  have hu := barred_unitary (childWindow_unitary V hV k j μ)
  have hi : g.transport k j μ *ᵥ ((g.transport k j μ)⁻¹ *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _
      (isUnit_iff_ne_zero.mpr (hg.step_invertible k j μ)), Matrix.one_mulVec]
  have hs := congrArg (act (barred (childWindow V k j μ))ᴴ)
    (hg.step_action k j μ ((g.transport k j μ)⁻¹ *ᵥ v))
  rw [← act_mul, hu.1, act_one, hi] at hs
  exact hs.symm

theorem act_subtract {ι : Type} [Fintype ι] (F G : Superoperator ι) (X : Operator ι) :
    act (F-G) X = act F X - act G X := by
  ext a b
  exact congrFun (Matrix.sub_mulVec F G (vec X)) (a,b)

/-- MD G026(c). The two existing window operators induce the stated tangent actions. -/
theorem geometric_common_action (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (μ ν : Fin 4) (v : EventPoint) :
    act (windowCurvature V k j μ ν) (g.tangent k j v) =
      g.tangent k j (tangentCurvature g k j μ ν *ᵥ v) ∧
    act (windowDefect V k j μ ν) (g.tangent k j v) =
      g.tangent k j ((tangentLoop g k j μ ν - 1) *ᵥ v) := by
  constructor
  · simp only [windowCurvature, curvature, act_subtract, act_mul, hg.step_action,
      tangentCurvature, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, map_sub]
  · simp only [windowDefect, plaquetteDefect, barred_plaquette, act_subtract,
      act_mul, tangent_step_adjoint V hV g hg, hg.step_action, act_one,
      tangentLoop, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, map_sub]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped Matrix BigOperators
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι] in
theorem act_sum {κ : Type} (s : Finset κ) (F : κ → Superoperator ι) (X : Operator ι) :
    act (∑ i ∈ s, F i) X = ∑ i ∈ s, act (F i) X := by
  ext a b
  simp [act, Matrix.sum_mulVec]
end
end PalomarChallenge
namespace PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped Matrix BigOperators

theorem retained_type_detects_defect (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) (hμν : μ < ν) (X : WindowOperator)
    (hX : act (windowDefect V k j μ ν) X ≠ 0) :
    ∃ c : TypeAt V k j, act c.val (act (windowDefect V k j μ ν) X) ≠ 0 := by
  classical
  by_contra hn
  have hz : act (typeSupport V k j) (act (windowDefect V k j μ ν) X) = 0 := by
    rw [typeSupport, act_sum]
    apply Finset.sum_eq_zero
    intro P hP
    by_contra hPZ
    exact hn ⟨⟨P,hP⟩,hPZ⟩
  rw [(derived_type_resolution V hV k j).2.2.2.2 μ ν hμν X] at hz
  exact hX hz

theorem retained_type_detects_curvature (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) (hμν : μ < ν) (Y : WindowOperator)
    (hY : act (windowCurvature V k j μ ν) Y ≠ 0) :
    ∃ c : TypeAt V k j, ∃ X : WindowOperator,
      act c.val (act (windowDefect V k j μ ν) X) ≠ 0 := by
  have hr : act (windowCurvature V k j μ ν) Y ∈
      (linearAct (windowCurvature V k j μ ν)).range := ⟨Y,rfl⟩
  rw [← window_defect_curvature_same_range V hV k j μ ν] at hr
  obtain ⟨X,hX⟩ := hr
  obtain ⟨c,hc⟩ := retained_type_detects_defect V hV k j μ ν hμν X (by
    change act (windowDefect V k j μ ν) X = _ at hX
    rwa [hX])
  exact ⟨c,X,hc⟩
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators Matrix ComplexOrder

/-- MD G026(d). A nonzero represented curvature response has a nonzero retained defect component. -/
theorem defect_type_detects_geometry (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (μ ν : Fin 4) (hμν : μ < ν) (v : EventPoint)
    (hv : tangentCurvature g k j μ ν *ᵥ v ≠ 0) :
    ∃ c : TypeAt V k j, ∃ X : WindowOperator,
      act c.val (act (windowDefect V k j μ ν) X) ≠ 0 := by
  apply retained_type_detects_curvature V hV k j μ ν hμν (g.tangent k j v)
  rw [(geometric_common_action V hV g hg k j μ ν v).1]
  exact fun hz => hv ((hg.tangent_injective k j) (hz.trans (map_zero (g.tangent k j)).symm))
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable

variable (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L)

theorem eventNumerator_congr_on (f g : Word L → ℂ) (M : Set EventPoint)
    (hfg : ∀ η, x η ∈ M → f η = g η) :
    eventNumerator L m R x f M = eventNumerator L m R x g M := by
  rw [snapshot_reduction, snapshot_reduction]
  apply Finset.sum_congr rfl
  intro η _
  by_cases h : x η ∈ M <;> simp [h, hfg η]

theorem snapshot_congr_on (f g : Word L → ℂ) (p : EventPoint)
    (hfg : ∀ η, x η = p → f η = g η) :
    snapshotValue L m R x f p = snapshotValue L m R x g p := by
  unfold snapshotValue
  rw [eventNumerator_congr_on L m R x f g {p} (by simpa using hfg)]

theorem snapshot_add (f g : Word L → ℂ) (p : EventPoint) :
    snapshotValue L m R x (fun η => f η + g η) p =
      snapshotValue L m R x f p + snapshotValue L m R x g p := by
  unfold snapshotValue
  rw [← add_div]
  congr 1
  rw [snapshot_reduction, snapshot_reduction, snapshot_reduction, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro η _
  by_cases h : x η ∈ ({p} : Set EventPoint) <;> simp [h, add_mul]

theorem snapshot_const_mul (c : ℂ) (f : Word L → ℂ) (p : EventPoint) :
    snapshotValue L m R x (fun η => c * f η) p = c * snapshotValue L m R x f p := by
  unfold snapshotValue
  rw [← mul_div_assoc]
  congr 1
  rw [snapshot_reduction, snapshot_reduction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  by_cases h : x η ∈ ({p} : Set EventPoint) <;> simp [h, mul_assoc]

/-- The real part of the existing conditional trace is linear on real observables. -/
def realSnapshotLinear (p : EventPoint) : (Word L → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (snapshotValue L m R x (fun η => (f η : ℂ)) p).re
  map_add' f g := by
    simp only [Pi.add_apply, Complex.ofReal_add]
    rw [snapshot_add, Complex.add_re]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    rw [snapshot_const_mul]
    simp

theorem snapshot_const (c : ℂ) (p : EventPoint) (hw : eventWeight L m R x {p} ≠ 0) :
    snapshotValue L m R x (fun _ => c) p = c := by
  have hone : snapshotValue L m R x (fun _ => 1) p = 1 := by
    change eventWeight L m R x {p} / eventWeight L m R x {p} = 1
    exact div_self hw
  have hc := snapshot_const_mul L m R x c (fun _ => 1) p
  simpa [hone] using hc

theorem positive_weight_nonzero (p : EventPoint) (hp : 0 < (eventWeight L m R x {p}).re) :
    eventWeight L m R x {p} ≠ 0 := by
  intro hz
  rw [hz] at hp
  exact (lt_irrefl 0) hp

theorem event_exists_of_weight_ne_zero (p : EventPoint)
    (hw : eventWeight L m R x {p} ≠ 0) : ∃ η, x η = p := by
  by_contra h
  push Not at h
  apply hw
  unfold eventWeight
  rw [snapshot_reduction]
  simp only [Set.mem_singleton_iff, h, ite_false, Finset.sum_const_zero]

theorem realSnapshot_congr_on (f g : Word L → ℝ) (p : EventPoint)
    (hfg : ∀ η, x η = p → f η = g η) :
    realSnapshotLinear L m R x p f = realSnapshotLinear L m R x p g := by
  change (snapshotValue L m R x (fun η => (f η : ℂ)) p).re =
    (snapshotValue L m R x (fun η => (g η : ℂ)) p).re
  congr 1
  apply snapshot_congr_on L m R x
  intro η hη
  rw [hfg η hη]

theorem realSnapshot_const (c : ℝ) (p : EventPoint) (hw : eventWeight L m R x {p} ≠ 0) :
    realSnapshotLinear L m R x p (fun _ => c) = c := by
  change (snapshotValue L m R x (fun _ => (c : ℂ)) p).re = c
  rw [snapshot_const L m R x _ p hw]
  rfl

theorem realSnapshot_sum {ι : Type} [Fintype ι] (f : ι → Word L → ℝ) (p : EventPoint) :
    realSnapshotLinear L m R x p (fun η => ∑ i, f i η) =
      ∑ i, realSnapshotLinear L m R x p (f i) := by
  have h := map_sum (realSnapshotLinear L m R x p) f Finset.univ
  have hfun : (fun η => ∑ i, f i η) = ∑ i, f i := by
    funext η
    simp only [Finset.sum_apply]
  rw [hfun]
  exact h
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable

/-- MD D063(c). The metric averaged with the challenge's event-conditioned trace. -/
def reducedMetric (g : EventRepresentation) (k : ℕ) (j : Word k) (L m : ℕ)
    (R : Operator (Word L × Copies SourceIndex m)) (p : EventPoint) : EventMatrix :=
  fun α β => (snapshotValue L m R (g.events k j L)
    (fun η => (leafMetric g k j L η α β : ℂ)) p).re
/-- MD D063(c). The same conditional trace applied to the Ricci components. -/
def reducedRicci (g : EventRepresentation) (k : ℕ) (j : Word k) (L m : ℕ)
    (R : Operator (Word L × Copies SourceIndex m)) (p : EventPoint) : EventMatrix :=
  fun α β => (snapshotValue L m R (g.events k j L)
    (fun η => (leafRicci g k j L η α β : ℂ)) p).re
/-- MD D063(d). Contraction with the inverse of the reduced metric. -/
def reducedScalar (g : EventRepresentation) (k : ℕ) (j : Word k) (L m : ℕ)
    (R : Operator (Word L × Copies SourceIndex m)) (p : EventPoint) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, (reducedMetric g k j L m R p)⁻¹ α β *
    reducedRicci g k j L m R p α β

theorem reducedMetric_eq_leaf (V : ParentDirections) (g : EventRepresentation)
    (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) (L m : ℕ)
    (R : Operator (Word L × Copies SourceIndex m)) (p : EventPoint)
    (hw : eventWeight L m R (g.events k j L) {p} ≠ 0)
    (η₀ : Word L) (hη₀ : g.events k j L η₀ = p) :
    reducedMetric g k j L m R p = leafMetric g k j L η₀ := by
  ext α β
  change realSnapshotLinear L m R (g.events k j L) p
    (fun η => leafMetric g k j L η α β) = leafMetric g k j L η₀ α β
  calc
    _ = realSnapshotLinear L m R (g.events k j L) p
        (fun _ => leafMetric g k j L η₀ α β) := by
      apply realSnapshot_congr_on L m R (g.events k j L)
      intro η hη
      rw [hg.common_event_metric k j L η η₀ (hη.trans hη₀.symm)]
    _ = _ := realSnapshot_const L m R (g.events k j L) _ p hw

theorem leafScalar_snapshot (V : ParentDirections) (g : EventRepresentation)
    (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) (L m : ℕ)
    (R : Operator (Word L × Copies SourceIndex m)) (p : EventPoint)
    (hw : eventWeight L m R (g.events k j L) {p} ≠ 0)
    (η₀ : Word L) (hη₀ : g.events k j L η₀ = p) :
    realSnapshotLinear L m R (g.events k j L) p (fun η => leafScalar g k j L η) =
      reducedScalar g k j L m R p := by
  have hmetric := reducedMetric_eq_leaf V g hg k j L m R p hw η₀ hη₀
  unfold reducedScalar
  rw [hmetric]
  calc
    _ = realSnapshotLinear L m R (g.events k j L) p
        (fun η => ∑ a : Fin 4, ∑ b : Fin 4,
          (leafMetric g k j L η₀)⁻¹ a b * leafRicci g k j L η a b) := by
      apply realSnapshot_congr_on L m R (g.events k j L)
      intro η hη
      rw [leafScalar, hg.common_event_metric k j L η η₀ (hη.trans hη₀.symm)]
    _ = _ := by
      rw [realSnapshot_sum]
      apply Finset.sum_congr rfl
      intro a _
      rw [realSnapshot_sum]
      apply Finset.sum_congr rfl
      intro b _
      change realSnapshotLinear L m R (g.events k j L) p
          ((leafMetric g k j L η₀)⁻¹ a b • (fun η => leafRicci g k j L η a b)) = _
      rw [map_smul]
      rfl

/-- MD G027(b). Common event-fiber geometry makes reduction compatible with contraction. -/
theorem reduced_geometry (V : ParentDirections) (g : EventRepresentation)
    (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) (L m : ℕ)
    (R : Operator (Word L × Copies SourceIndex m)) (_hR : R.PosSemidef)
    (p : EventPoint) (hp : 0 < (eventWeight L m R (g.events k j L) {p}).re) :
    IsLorentzMetric (reducedMetric g k j L m R p) ∧
      ∀ α β, (snapshotValue L m R (g.events k j L)
        (fun η => (leafEinstein g k j L η α β : ℂ)) p).re =
        reducedRicci g k j L m R p α β - reducedScalar g k j L m R p / 2 *
          reducedMetric g k j L m R p α β := by
  have hw := positive_weight_nonzero L m R (g.events k j L) p hp
  obtain ⟨η₀,hη₀⟩ := event_exists_of_weight_ne_zero L m R (g.events k j L) p hw
  have hmetric := reducedMetric_eq_leaf V g hg k j L m R p hw η₀ hη₀
  constructor
  · rw [hmetric]
    exact leafMetric_lorentzian g k j L η₀ (hg.nondegenerate k j L η₀)
  · intro α β
    change realSnapshotLinear L m R (g.events k j L) p
      (fun η => leafEinstein g k j L η α β) = _
    calc
      _ = realSnapshotLinear L m R (g.events k j L) p
          ((fun η => leafRicci g k j L η α β) -
            (leafMetric g k j L η₀ α β / 2) • (fun η => leafScalar g k j L η)) := by
        apply realSnapshot_congr_on L m R (g.events k j L)
        intro η hη
        simp only [leafEinstein, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Pi.sub_apply, Pi.smul_apply]
        rw [hg.common_event_metric k j L η η₀ (hη.trans hη₀.symm)]
        ring
      _ = _ := by
        rw [map_sub, map_smul, leafScalar_snapshot V g hg k j L m R p hw η₀ hη₀, hmetric]
        change reducedRicci g k j L m R p α β -
            (leafMetric g k j L η₀ α β / 2) * reducedScalar g k j L m R p = _
        ring
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Matrix BigOperators
/-- MD D044. Adjoint comparison from the continuation frame back to the current frame. -/
def leafToRoot (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :=
  (pathComparison V k j n η)ᴴ
/-- MD D045; D064(a.ii). Full window curvature transported into the current frame's operator coordinates. -/ def representedCurvature (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) (μ ν : Fin 4) : Superoperator WindowIndex :=
  barred (leafToRoot V k j n η) * windowCurvature V (k+n) (appendWord j n η) μ ν *
    barred (pathComparison V k j n η)
/-- MD D045; C036. Full window defect transported into the same current-frame coordinates. -/ def representedDefect (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) (μ ν : Fin 4) : Superoperator WindowIndex :=
  barred (leafToRoot V k j n η) * windowDefect V (k+n) (appendWord j n η) μ ν *
    barred (pathComparison V k j n η)
/- Solution III.2(iii), The represented marginal curvature: transport the full operator before extracting Hilbert-Schmidt components.
   III.2(iv), Canonical restriction to the local record algebra: recordRestriction uniquely preserves its diagonal corners. -/
/-- MD D045. Complex matrix-unit component of the transported curvature superoperator. -/ def marginalComponent (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) (μ ν : Fin 4) (α β : WindowIndex × WindowIndex) : ℂ :=
  pairing (E α.1 α.2) (act (representedCurvature V k j n η μ ν) (E β.1 β.2))

theorem marginalComponent_entry (V : ParentDirections) (k : ℕ) (j : Word k)
    (n : ℕ) (η : Word n) (μ ν : Fin 4) (α β : WindowIndex × WindowIndex) :
    marginalComponent V k j n η μ ν α β = representedCurvature V k j n η μ ν α β :=
  BoundaryV2.superoperator_component _ α.1 α.2 β.1 β.2

/-- The original suffix coordinates agree with the compact concatenation. -/
theorem appendWord_futureLeaf {k : ℕ} (j : Word k) (n : ℕ) (η : Word n) :
    wordSourceEquiv (k+n) (appendWord j n η) =
      BoundaryV2.futureLeaf k n (wordSourceEquiv k j) (wordSourceEquiv n η) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases η with ⟨η,μ⟩
    change (wordSourceEquiv (k+n) (appendWord j n η),μ) = _
    rw [ih]
    rfl

/-- Each factor is the window already recovered by the original induction. -/
theorem pathComparison_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    pathComparison V k j n η = BoundaryV2.sharedRootWindowTransport
      (sourceWindowFamily V hV) k (wordSourceEquiv k j) n (wordSourceEquiv n η) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases η with ⟨η,μ⟩
    change childWindow V (k+n) (appendWord j n η) μ * pathComparison V k j n η = _
    rw [ih]
    change _ = BoundaryV2.derivedChildWindow (sourceWindowFamily V hV) (k+n)
      (BoundaryV2.futureLeaf k n (wordSourceEquiv k j) (wordSourceEquiv n η)) μ * _
    rw [← appendWord_futureLeaf, childWindow_derived]

theorem representedCurvature_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) (μ ν : Fin 4) :
    representedCurvature V k j n η μ ν = BoundaryV2.jRepresentedStationaryLeafCurvature
      (sourceWindowFamily V hV) k n (wordSourceEquiv k j) (wordSourceEquiv n η) μ ν := by
  rw [representedCurvature,leafToRoot,pathComparison_source V hV]
  unfold BoundaryV2.jRepresentedStationaryLeafCurvature BoundaryV2.stationaryLeafCurvature
  rw [← appendWord_futureLeaf,childWindow_derived,childWindow_derived]
  simp only [BoundaryV2.adjointAction,BoundaryV2.barredUnitary_adjoint,
    Matrix.conjTranspose_conjTranspose]
  rfl
end
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

/-- MD D064(a.ii). Restriction to the ordered matrix-unit record algebra. -/
def recordRestriction (S : Superoperator WindowIndex) : Superoperator WindowIndex :=
  ∑ α : WindowIndex × WindowIndex, T α α * S * T α α

theorem recordRestriction_eq_diagonal (S : Superoperator WindowIndex) :
    recordRestriction S = Matrix.diagonal (fun α => S α α) :=
  (BoundaryV2.recordConditionalExpectation_eq_projector_sum S).symm

/-- MD G028(c). The stated record algebra and corner compressions force the restriction. -/
theorem record_restriction_unique (S Y : Superoperator WindowIndex) :
    (Y ∈ Submodule.span ℂ (Set.range (fun α : WindowIndex × WindowIndex =>
      (T α α : Superoperator WindowIndex))) ∧
      ∀ α, T α α * Y * T α α = T α α * S * T α α) ↔ Y = recordRestriction S := by
  let D : Submodule ℂ (Superoperator WindowIndex) := {
    carrier := {X | BoundaryV2.IsRecordDiagonal X}
    zero_mem' := by intro i j _; rfl
    add_mem' := by intro A B hA hB i j h; simp [hA i j h, hB i j h]
    smul_mem' := by intro c A hA i j h; simp [hA i j h] }
  have hspan : Submodule.span ℂ (Set.range (fun α : WindowIndex × WindowIndex =>
      (T α α : Superoperator WindowIndex))) ≤ D := by
    apply Submodule.span_le.mpr
    rintro X ⟨α, rfl⟩ i j hij
    simp only [T, Matrix.single_apply]
    split_ifs with h
    · exact (hij (h.1.symm.trans h.2)).elim
    · rfl
  constructor
  · rintro ⟨hY, hcorner⟩
    rw [recordRestriction_eq_diagonal]
    exact BoundaryV2.recordConditionalExpectation_unique S Y (hspan hY) hcorner
  · rintro rfl
    constructor
    · rw [recordRestriction_eq_diagonal, ← Matrix.sum_single_eq_diagonal]
      apply Submodule.sum_mem
      intro α _
      have hα : (T α α : Superoperator WindowIndex) ∈
          Submodule.span ℂ (Set.range (fun β : WindowIndex × WindowIndex =>
            (T β β : Superoperator WindowIndex))) := Submodule.subset_span ⟨α, rfl⟩
      simpa [T, Matrix.smul_single] using Submodule.smul_mem _ (S α α) hα
    · intro α
      rw [recordRestriction_eq_diagonal]
      exact BoundaryV2.recordConditionalExpectation_preserves_corner S α

/-- The record restriction acts on each matrix unit by its actual diagonal component. -/
theorem recordRestriction_act (S : Superoperator WindowIndex)
    (α : WindowIndex × WindowIndex) :
    act (recordRestriction S) (E α.1 α.2) = S α α • E α.1 α.2 := by
  rw [recordRestriction_eq_diagonal]
  rcases α with ⟨c,d⟩
  ext a b
  rw [act, Matrix.mulVec_diagonal]
  simp only [vec, E, Matrix.single_apply]
  by_cases ha : c = a <;> by_cases hb : d = b <;> simp_all

/-- MD G028(c). The component is taken after the SII shared-root transport. -/
theorem record_curvature (V : ParentDirections) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (μ ν : Fin 4) (α : WindowIndex × WindowIndex) :
    act (recordRestriction (representedCurvature V k j L η μ ν)) (E α.1 α.2) =
      marginalComponent V k j L η μ ν α α • E α.1 α.2 := by
  rw [recordRestriction_act, marginalComponent_entry]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped Matrix BigOperators
def sourceLinkPair (leftU rightU : WindowOperator) : LinkOperator :=
  Matrix.fromBlocks leftU 0 0 rightU

theorem sourceLinkPair_isUnitary {leftU rightU : WindowOperator}
    (hL : IsMatrixUnitary leftU) (hR : IsMatrixUnitary rightU) :
    IsMatrixUnitary (sourceLinkPair leftU rightU) := by
  constructor <;>
    simp [sourceLinkPair, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply,
      hL.1, hL.2, hR.1, hR.2, Matrix.fromBlocks_one]

theorem sourceLinkPair_adjoint_blocks (leftU rightU A X Y B : WindowOperator) :
    adjointAction (sourceLinkPair leftU rightU) (Matrix.fromBlocks A X Yᴴ B) =
      Matrix.fromBlocks (leftU * A * leftUᴴ) (leftU * X * rightUᴴ) (leftU * Y * rightUᴴ)ᴴ
        (rightU * B * rightUᴴ) := by
  simp [adjointAction, sourceLinkPair, Matrix.fromBlocks_conjTranspose,
    Matrix.fromBlocks_multiply, Matrix.conjTranspose_mul, mul_assoc]

def relativeLinkPhase : unitary ℂ →* Matrix.unitaryGroup LinkIndex ℂ where
  toFun u := ⟨sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex u) 1,
    sourceLinkPair_isUnitary (BoundaryV2.scalarUnitaryMatrix WindowIndex u).prop BoundaryV2.isMatrixUnitary_one⟩
  map_one' := by
    apply Subtype.ext
    change sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex 1) 1 = 1
    rw [map_one]
    simp [sourceLinkPair, Matrix.fromBlocks_one]
  map_mul' u v := by
    apply Subtype.ext
    change sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex (u * v)) 1 =
      sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex u) 1 *
        sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex v) 1
    rw [map_mul]
    simp [sourceLinkPair, Matrix.fromBlocks_multiply]

theorem relativeLinkPhase_fixes_identity (u : unitary ℂ) :
    adjointAction (relativeLinkPhase u : LinkOperator) 1 = 1 := by
  simpa [adjointAction] using
    (show IsMatrixUnitary (relativeLinkPhase u : LinkOperator) from
      (relativeLinkPhase u).prop).2

theorem relativeLinkPhase_action
    (u : unitary ℂ) (A X Y B : WindowOperator) :
    adjointAction (relativeLinkPhase u : LinkOperator)
      (Matrix.fromBlocks A X Yᴴ B) =
      Matrix.fromBlocks A ((u : ℂ) • X) (((u : ℂ) • Y)ᴴ) B := by
  change adjointAction (sourceLinkPair ((u : ℂ) • 1) 1)
      (Matrix.fromBlocks A X Yᴴ B) = _
  rw [sourceLinkPair_adjoint_blocks]
  simp [Matrix.conjTranspose_smul, smul_smul]
  change (star (u : ℂ) * (u : ℂ)) • A = A
  rw [Unitary.coe_star_mul_self, one_smul]

/-- The same pair multiplication used in the source relative-phase transport proof. -/
theorem relativeLinkPhase_commutes_pair (u : unitary ℂ) (L R : WindowOperator) :
    Commute (relativeLinkPhase u : LinkOperator) (sourceLinkPair L R) := by
  change sourceLinkPair ((u : ℂ) • 1) 1 * sourceLinkPair L R =
    sourceLinkPair L R * sourceLinkPair ((u : ℂ) • 1) 1
  simp [sourceLinkPair,Matrix.fromBlocks_multiply]

/-- The compact and original linking labels differ only by the fixed window-index equivalence. -/
def linkSourceEquiv : LinkIndex ≃ Fin 4 ⊕ Fin 4 :=
  Equiv.sumCongr BoundaryV2.windowIndexEquiv BoundaryV2.windowIndexEquiv

/-- The copied generic construction is the original relative phase in these labels. -/
theorem relativeLinkPhase_source (u : unitary ℂ) (a b : LinkIndex) :
    (relativeLinkPhase u : LinkOperator) a b =
      (BoundaryV2.stationaryLinkRelativePhase u : BoundaryV2.DefectLinkMatrix)
        (linkSourceEquiv a) (linkSourceEquiv b) := by
  cases a <;> cases b <;>
    simp [relativeLinkPhase,sourceLinkPair,BoundaryV2.stationaryLinkRelativePhase,
      BoundaryV2.defectLinkingUnitary,BoundaryV2.scalarUnitaryMatrix,linkSourceEquiv,
      Matrix.fromBlocks,Matrix.one_apply,BoundaryV2.windowIndexEquiv.injective.eq_iff]

/-- Adjoint action of the source relative phase on the two linking orientations. -/
def relativeLinkAction (u : unitary ℂ) : LinkAction :=
  barred (relativeLinkPhase u : LinkOperator)

theorem relativeLinkAction_unitary (u : unitary ℂ) :
    IsMatrixUnitary (relativeLinkAction u) :=
  barred_unitary (show IsMatrixUnitary (relativeLinkPhase u : LinkOperator) from
    (relativeLinkPhase u).prop)

/-- Specialization of the original paired-transport identity to the actual child window. -/
theorem relativeLinkAction_transition (V : ParentDirections) (k : ℕ) (j : Word k)
    (μ : Fin 4) (u : unitary ℂ) :
    relativeLinkAction u * linkStep V k j μ =
      linkStep V k j μ * relativeLinkAction u := by
  change barred (relativeLinkPhase u : LinkOperator) *
      barred (sourceLinkPair (childWindow V k j μ) (childWindow V k j μ)) = _
  rw [barred_mul,show linkStep V k j μ =
    barred (sourceLinkPair (childWindow V k j μ) (childWindow V k j μ)) from rfl,
    relativeLinkAction,barred_mul,
    (relativeLinkPhase_commutes_pair u _ _).eq]

set_option maxHeartbeats 300000 in
/-- The upper linking orientation has the source relative weight. -/
theorem relativeLinkAction_upper (u : unitary ℂ) (X : WindowOperator) :
    act (relativeLinkAction u) (linkUpper X) = linkUpper ((u : ℂ) • X) := by
  change BoundaryV2.act (BoundaryV2.barredUnitary _) (linkUpper X) = _
  rw [BoundaryV2.barredUnitary_apply]
  simpa only [linkUpper,Matrix.conjTranspose_zero,smul_zero,adjointAction,BoundaryV2.adjointAction] using
    relativeLinkPhase_action u 0 X 0 0

/-- The opposite orientation retains the adjoint source weight. -/
theorem relativeLinkAction_lower_adjoint (u : unitary ℂ) (X : WindowOperator) :
    act (relativeLinkAction u) (linkLower Xᴴ) = linkLower (((u : ℂ) • X)ᴴ) := by
  change BoundaryV2.act (BoundaryV2.barredUnitary _) (linkLower Xᴴ) = _
  rw [BoundaryV2.barredUnitary_apply]
  simpa only [linkLower,smul_zero,adjointAction,BoundaryV2.adjointAction] using relativeLinkPhase_action u 0 0 X 0

/-- The marked matrix uses exactly the normalized relative action of the source. -/
theorem relativeLinkAction_marked (u : unitary ℂ) (s : Fin 4) (X : Matrix32) :
    act (relativeLinkAction u) (linkUpper (markedMatrix s X)) =
      linkUpper (markedMatrix s (action32 (relativeElement u) X)) := by
  have hm : markedMatrix s (action32 (relativeElement u) X) =
      (u : ℂ) • markedMatrix s X := by
    simp [markedMatrix,action32,relativeElement,scalarPhaseUnitary,
      Matrix.smul_mul,Matrix.mul_smul]
  rw [relativeLinkAction_upper,hm]

/-- The relative phase has the same form in every parent coordinate system. -/
theorem relativeLinkAction_incoming (V : WindowOperator) (hV : IsMatrixUnitary V)
    (u : unitary ℂ) : incomingRecordAction V (relativeLinkAction u) = relativeLinkAction u := by
  let B : LinkAction := barred (sourceLinkPair V V)
  have hu : Bᴴ * B = 1 := (linkBasis_unitary V hV).1
  have hc : relativeLinkAction u * B = B * relativeLinkAction u := by
    change barred (relativeLinkPhase u : LinkOperator) * barred (sourceLinkPair V V) =
      barred (sourceLinkPair V V) * barred (relativeLinkPhase u : LinkOperator)
    exact (barred_mul (relativeLinkPhase u : LinkOperator) (sourceLinkPair V V)).trans
      ((congrArg (fun X : LinkOperator => (barred X : LinkAction))
        (relativeLinkPhase_commutes_pair u V V).eq).trans
        (barred_mul (sourceLinkPair V V) (relativeLinkPhase u : LinkOperator)).symm)
  simp only [incomingRecordAction, adjointAction, Matrix.conjTranspose_conjTranspose]
  change Bᴴ * relativeLinkAction u * B = relativeLinkAction u
  calc
    Bᴴ * relativeLinkAction u * B = Bᴴ * (relativeLinkAction u * B) :=
      Matrix.mul_assoc _ _ _
    _ = Bᴴ * (B * relativeLinkAction u) := congrArg (fun T : LinkAction => Bᴴ*T) hc
    _ = (Bᴴ*B) * relativeLinkAction u := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * relativeLinkAction u := congrArg (fun T : LinkAction => T*relativeLinkAction u) hu
    _ = relativeLinkAction u := Matrix.one_mul _

/-- Closed-record implementation of the existing common relative phase. -/
def relativeRecordAction (u : unitary ℂ) : Operator RecordIndex :=
  recordLift (relativeLinkAction u)

theorem relativeRecordAction_unitary (u : unitary ℂ) :
    IsMatrixUnitary (relativeRecordAction u) :=
  recordLift_unitary _ (relativeLinkAction_unitary u)

/-- One constructed closed action records the relative phase for every unitary parent. -/
theorem relativeRecordAction_recording (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (u : unitary ℂ) :
    relativeRecordAction u * linkRecordInclusion (V k j) =
      linkRecordInclusion (V k j) * relativeLinkAction u := by
  rw [relativeRecordAction,recordLift_recording _ (hV k j),relativeLinkAction_incoming _ (hV k j)]
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix BigOperators Kronecker ComplexOrder
section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
-- S.II. The curvature and defect have the same commutator.
/-- MD G013. Exact original curvature–defect factorization in challenge coordinates. -/
theorem curvature_defect (U V : Operator ι) (hU : IsMatrixUnitary U)
    (hV : IsMatrixUnitary V) :
    plaquetteDefect U V = curvature U V * (barred U)ᴴ * (barred V)ᴴ := by
  have hcancel : barred V * barred U * (barred U)ᴴ * (barred V)ᴴ = 1 := by
    have hU' : barred U * (barred U)ᴴ = 1 := (BoundaryV2.barredUnitary_unitary hU).2
    have hV' : barred V * (barred V)ᴴ = 1 := (BoundaryV2.barredUnitary_unitary hV).2
    rw [mul_assoc (barred V) (barred U) (barred U)ᴴ,
      hU', mul_one, hV']
  have hbar : barred (plaquette U V) =
      barred U * barred V * (barred U)ᴴ * (barred V)ᴴ := by
    simpa only [barred, twoSided, BoundaryV2.barredUnitary, BoundaryV2.twoSided,
      plaquette, BoundaryV2.windowPlaquette, BoundaryV2.matrixPlaquette,
      BoundaryV2.actionPlaquetteMatrix] using
      (BoundaryV2.actionPlaquetteMatrix_eq_barred U V).symm
  rw [plaquetteDefect, curvature, sub_mul, sub_mul, hcancel, hbar]
end
end
end PalomarChallenge
namespace PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker ComplexOrder
-- S.III. Tensor coordinates for the trace.
-- Its one-factor step uses the original PartIIIV2 proof directly.
/-- MD D057(b). The complete tensor Pauli kernel has its normalized trace value. -/
theorem kernel_is_pauli_trace (L : ℕ) (s η : Word L) :
    (fourierKernel L s η : ℂ) = ((2 : ℂ)^L)⁻¹ *
      Matrix.trace ((Q L η)ᴴ * Q L s * Q L η * (Q L s)ᴴ) := by
  induction L with
  | zero => simp [fourierKernel, Q, Matrix.trace, Matrix.diag, frame_card]
  | succ L ih =>
    rcases s with ⟨s,σ⟩
    rcases η with ⟨η,μ⟩
    simp only [fourierKernel, Complex.ofReal_mul]
    change (↑(fourierKernel L s η) * ↑(pauliCharacter σ μ)) =
      ((2 : ℂ)^(L+1))⁻¹ * Matrix.trace
        ((Q L η ⊗ₖ pauli μ)ᴴ * (Q L s ⊗ₖ pauli σ) *
          (Q L η ⊗ₖ pauli μ) * (Q L s ⊗ₖ pauli σ)ᴴ)
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
    have hchar : (pauliCharacter σ μ : ℂ) = (2 : ℂ)⁻¹ *
        Matrix.trace ((pauli μ)ᴴ * pauli σ * pauli μ * (pauli σ)ᴴ) :=
      BoundaryV2.pauliFourierCharacter_eq_normalizedTrace σ μ
    rw [ih, hchar, pow_succ, mul_inv_rev]
    ring
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix BigOperators Kronecker ComplexOrder
-- S.III. Diagonal coordinates for the event geometry.
-- Fourier inversion is the already connected original theorem.
/-- MD G021. The original inversion reconstructs each coordinate observable. -/
theorem coordinate_fourier (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (α : Fin 4) :
    coordinateObservable L (g.events k j L) α = ∑ s : Word L,
      (fourierCoefficient L (g.events k j L) α s : ℂ) •
        Matrix.diagonal (fun η => (fourierKernel L s η : ℂ)) := by
  ext η ξ
  by_cases h : η = ξ
  · subst ξ
    simp only [coordinateObservable, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul]
    have hi := congrArg (fun x : EventQuery L => (x η α : ℂ))
      (fourier_trace_representation L (g.events k j L)).1
    simpa only [fourierPosition, Complex.ofReal_sum, Complex.ofReal_mul] using hi.symm
  · simp [coordinateObservable, Matrix.sum_apply, h]

-- S.III. The interval and the snapshot after a frame advance.
-- Apply the original all-observable restriction already bound by next_state_trace_iff.
theorem snapshotValue_next (V : ParentDirections) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n m : ℕ) (μ : Fin 4) (x : EventQuery n)
    (o : Word n → ℂ) (p : EventPoint) :
    snapshotValue n m (jointState V h ell (k+1) (j,μ) n m) x o p =
      Matrix.trace (selectedIncoming V h ell k j n m μ *
        adjointAction (stepComparison V k j n m μ)ᴴ
          (recordLift n m (eventProjection n x {p} * recordObservable n o))) /
      Matrix.trace (selectedIncoming V h ell k j n m μ *
        adjointAction (stepComparison V k j n m μ)ᴴ
          (recordLift n m (eventProjection n x {p}))) := by
  have ht := (next_state_trace_iff V h ell k j n m μ
    (jointState V h ell (k+1) (j,μ) n m)).mpr rfl
  simp only [snapshotValue, eventWeight, eventNumerator, ht]
  congr 2
  simp [recordObservable]

/-- MD C044. The interval uses the same actual receiving-state restriction. -/
theorem interval_snapshot_advance (V : ParentDirections) (_hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n m : ℕ) (μ : Fin 4) (reference p : EventPoint) :
    coordinateObservable n (g.events (k+1) (j,μ) n) =
      advanceEventObservable g k j n μ (coordinateObservable (n+1) (g.events k j (n+1))) ∧
    snapshotValue n m (jointState V h ell (k+1) (j,μ) n m) (g.events (k+1) (j,μ) n)
      (geometricIntervalComponents g (k+1) (j,μ) n reference) p =
      Matrix.trace (selectedIncoming V h ell k j n m μ * adjointAction (stepComparison V k j n m μ)ᴴ
        (recordLift n m (eventProjection n (g.events (k+1) (j,μ) n) {p} *
          recordObservable n (geometricIntervalComponents g (k+1) (j,μ) n reference)))) /
      Matrix.trace (selectedIncoming V h ell k j n m μ * adjointAction (stepComparison V k j n m μ)ᴴ
        (recordLift n m (eventProjection n (g.events (k+1) (j,μ) n) {p}))) := by
  exact ⟨funext (hg.update k j n μ),snapshotValue_next V h ell k j n m μ _ _ p⟩
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix BigOperators ComplexOrder

/-- The original Pauli-coordinate change, composed with the fixed window labels. -/
def markedPauliCoordinates : WindowOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryMatrix :=
  windowBoundaryCoordinates.trans (Unitary.conjStarAlgAut ℂ BoundaryV2.BoundaryMatrix
    ⟨BoundaryV2.windowPauliFrameᴴ,
      BoundaryV2.isMatrixUnitary_adjoint BoundaryV2.windowPauliFrame_unitary⟩)

theorem markedPauliCoordinates_apply (X : WindowOperator) :
    markedPauliCoordinates X =
      BoundaryV2.boundaryInPauliCoordinates (BoundaryV2.windowToBoundary X) := rfl

/-- The approved compression is the original rooted compression in Pauli coordinates. -/
theorem markedPauliCoordinates_compression (s : Fin 4) (hs : s ≠ 0)
    (X : WindowOperator) :
    markedPauliCoordinates (act (twoSided spatialProjection (plusProjection s)) X) =
      BoundaryV2.rootedRank32CornerMap s (markedPauliCoordinates X) := by
  rw [act_twoSided, markedPauliCoordinates_apply, markedPauliCoordinates_apply]
  have hp (a : Fin 4) : (pauliLine a : WindowOperator) = BoundaryV2.pauliLine a := rfl
  simpa only [spatialProjection,plusProjection,map_mul,map_add,map_sub,map_one,hp] using
    (BoundaryV2.rootedRank32CornerMap_windowCompression s hs
      (BoundaryV2.windowToBoundary X)).symm

/-- Restriction of that same coordinate change to the two equal compression ranges. -/
def markedSourceCornerEquiv (s : Fin 4) (hs : s ≠ 0) :
    fullMarkedSpace s ≃ₗ[ℂ] BoundaryV2.rootedRank32Corner s where
  toFun X := ⟨markedPauliCoordinates X,by
    rw [← BoundaryV2.rootedRank32CornerMap_range]
    obtain ⟨Z,hZ⟩ := X.property
    refine ⟨markedPauliCoordinates Z,?_⟩
    exact (markedPauliCoordinates_compression s hs Z).symm.trans
      (congrArg markedPauliCoordinates hZ)⟩
  map_add' X Y := by
    apply Subtype.ext
    exact map_add markedPauliCoordinates (X : WindowOperator) (Y : WindowOperator)
  map_smul' c X := by
    apply Subtype.ext
    exact map_smul markedPauliCoordinates c (X : WindowOperator)
  invFun Y := ⟨markedPauliCoordinates.symm Y,by
    have hy : (Y : BoundaryV2.BoundaryMatrix) ∈
        (BoundaryV2.rootedRank32CornerMap s).range := by
      rw [BoundaryV2.rootedRank32CornerMap_range]
      exact Y.property
    obtain ⟨Z,hZ⟩ := hy
    refine ⟨markedPauliCoordinates.symm Z,?_⟩
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates
      (act (twoSided spatialProjection (plusProjection s)) (markedPauliCoordinates.symm Z)) = _
    rw [markedPauliCoordinates_compression s hs,StarAlgEquiv.apply_symm_apply,hZ]
    exact (markedPauliCoordinates.apply_symm_apply (Y : BoundaryV2.BoundaryMatrix)).symm⟩
  left_inv X := by
    apply Subtype.ext
    exact markedPauliCoordinates.symm_apply_apply X
  right_inv Y := by
    apply Subtype.ext
    exact markedPauliCoordinates.apply_symm_apply Y

/-- Only the original three and two support labels are renamed to Fin 3 and Fin 2. -/
def markedMatrixCoordinates (s : Fin 4) (hs : s ≠ 0) : fullMarkedSpace s ≃ₗ[ℂ] Matrix32 :=
  ((markedSourceCornerEquiv s hs).trans (BoundaryV2.rootedRank32MatrixEquivCorner s).symm).trans
    (Matrix.reindexLinearEquiv ℂ ℂ
      (Fintype.equivFinOfCardEq BoundaryV2.rootedSpatialIndex_card)
      (Fintype.equivFinOfCardEq (BoundaryV2.pauliCharacterPlusSupport_card s hs)))

/-- Pull the original rectangular representation back through its fixed coordinates. -/
def markedCoordinateAction {S : Submodule ℂ WindowOperator} (e : S ≃ₗ[ℂ] Matrix32) :
    Unit32 →* (S ≃ₗ[ℂ] S) where
  toFun G := (e.trans (representation32 G)).trans e.symm
  map_one' := by
    apply LinearEquiv.ext
    intro X
    change e.symm ((representation32 1) (e X)) = X
    rw [map_one]
    exact e.symm_apply_apply X
  map_mul' G H := by
    apply LinearEquiv.ext
    intro X
    change e.symm ((representation32 (G*H)) (e X)) =
      e.symm ((representation32 G) (e (e.symm ((representation32 H) (e X)))))
    rw [map_mul,mul_apply_eq_comp,e.apply_symm_apply]

theorem markedCoordinateAction_kernel {S : Submodule ℂ WindowOperator}
    (e : S ≃ₗ[ℂ] Matrix32) : (markedCoordinateAction e).ker = representation32.ker := by
  ext G
  change markedCoordinateAction e G = 1 ↔ representation32 G = 1
  constructor
  · intro h
    apply LinearEquiv.ext
    intro Y
    obtain ⟨X,rfl⟩ := e.surjective Y
    have hx : e ((markedCoordinateAction e G) X) = e X :=
      congrArg (fun F : S ≃ₗ[ℂ] S => e (F X)) h
    change e (e.symm ((representation32 G) (e X))) = e X at hx
    rw [e.apply_symm_apply] at hx
    exact hx
  · intro h
    apply LinearEquiv.ext
    intro X
    change e.symm ((representation32 G) (e X)) = X
    rw [h]
    exact e.symm_apply_apply X

/-- MD G017. The original representation acts on the complete actual compression. -/
theorem marked_action (V : ParentDirections) (k : ℕ) (j : Word k) (s : Fin 4)
    (hs : s ≠ 0) (complete : MarkedComplete V k j s) :
    ∃ (e : markedCompression (defectSpace V k j) s ≃ₗ[ℂ] Matrix32)
      (ρ : Unit32 →* (markedCompression (defectSpace V k j) s ≃ₗ[ℂ]
        markedCompression (defectSpace V k j) s)),
      ρ.ker = representation32.ker ∧ ∀ G X, e (ρ G X) = action32 G (e X) := by
  change markedCompression (defectSpace V k j) s = fullMarkedSpace s at complete
  rw [complete]
  let e := markedMatrixCoordinates s hs
  refine ⟨e,markedCoordinateAction e,markedCoordinateAction_kernel e,?_⟩
  intro G X
  exact e.apply_symm_apply ((representation32 G) (e X))

/-- Finite row and column relabelling preserves the original rectangular pairing. -/
theorem marked_reindex_pairing {α β γ δ : Type} [Fintype α] [Fintype β]
    [Fintype γ] [Fintype δ] (e : α ≃ γ) (f : β ≃ δ) (X Y : Matrix α β ℂ) :
    Matrix.trace ((Matrix.reindex e f X)ᴴ * Matrix.reindex e f Y) =
      Matrix.trace (Xᴴ * Y) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.reindex_apply]
  calc
    _ = ∑ j : δ, ∑ i : α, star (X i (f.symm j)) * Y i (f.symm j) := by
      apply Finset.sum_congr rfl
      intro j _
      exact e.symm.sum_comp (fun i => star (X i (f.symm j)) * Y i (f.symm j))
    _ = _ := f.symm.sum_comp (fun j => ∑ i : α, star (X i j) * Y i j)

/-- The original unitary Pauli comparison preserves the same pairing. -/
theorem markedPauliCoordinates_pairing (X Y : WindowOperator) :
    Matrix.trace ((markedPauliCoordinates X)ᴴ * markedPauliCoordinates Y) = pairing X Y := by
  let U : Matrix.unitaryGroup (Fin 4) ℂ := ⟨BoundaryV2.windowPauliFrameᴴ,
    BoundaryV2.isMatrixUnitary_adjoint BoundaryV2.windowPauliFrame_unitary⟩
  have h : Matrix.trace ((markedPauliCoordinates X)ᴴ * markedPauliCoordinates Y) =
      Matrix.trace ((BoundaryV2.windowToBoundary X)ᴴ * BoundaryV2.windowToBoundary Y) :=
    BoundaryV2.rectangularAction_hilbertSchmidt U U
      (BoundaryV2.windowToBoundary X) (BoundaryV2.windowToBoundary Y)
  exact h.trans (marked_reindex_pairing BoundaryV2.windowIndexEquiv
    BoundaryV2.windowIndexEquiv X Y)

/-- Zero padding in the original explicit support basis does not change the pairing. -/
theorem markedRootedEmbed_pairing (s : Fin 4)
    (X Y : Matrix BoundaryV2.RootedSpatialIndex (BoundaryV2.PauliPlusIndex s) ℂ) :
    Matrix.trace ((BoundaryV2.rootedRank32Embed s X)ᴴ * BoundaryV2.rootedRank32Embed s Y) =
      Matrix.trace (Xᴴ * Y) := by
  classical
  let term (i j : Fin 4) : ℂ := star (BoundaryV2.rootedRank32Embed s X i j) *
    BoundaryV2.rootedRank32Embed s Y i j
  have hout := Fintype.sum_subtype_add_sum_subtype
    (fun j : Fin 4 => BoundaryV2.pauliFourierCharacter s j = 1)
    (fun j => ∑ i : Fin 4, term i j)
  have hzout : (∑ j : {j : Fin 4 // ¬ BoundaryV2.pauliFourierCharacter s j = 1},
      ∑ i : Fin 4, term i j) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : i ≠ 0 <;>
      simp [term,BoundaryV2.rootedRank32EmbedMatrix,hi,j.property]
  rw [hzout,add_zero] at hout
  change (∑ j : Fin 4, ∑ i : Fin 4, term i j) = _
  rw [← hout]
  change (∑ j : BoundaryV2.PauliPlusIndex s, ∑ i : Fin 4, term i j) =
    ∑ j : BoundaryV2.PauliPlusIndex s, ∑ i : BoundaryV2.RootedSpatialIndex,
      star (X i j) * Y i j
  apply Finset.sum_congr rfl
  intro j _
  have hin := Fintype.sum_subtype_add_sum_subtype (fun i : Fin 4 => i ≠ 0)
    (fun i => term i j)
  have hzin : (∑ i : {i : Fin 4 // ¬ i ≠ 0}, term i j) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [term,BoundaryV2.rootedRank32EmbedMatrix,i.property]
  rw [hzin,add_zero] at hin
  rw [← hin]
  apply Finset.sum_congr rfl
  intro i _
  simp [term,BoundaryV2.rootedRank32EmbedMatrix,i.property,j.property]

theorem markedMatrixCoordinates_pairing (s : Fin 4) (hs : s ≠ 0)
    (X Y : fullMarkedSpace s) :
    pairing X.val Y.val = pairing32 (markedMatrixCoordinates s hs X)
      (markedMatrixCoordinates s hs Y) := by
  let A := (BoundaryV2.rootedRank32MatrixEquivCorner s).symm (markedSourceCornerEquiv s hs X)
  let B := (BoundaryV2.rootedRank32MatrixEquivCorner s).symm (markedSourceCornerEquiv s hs Y)
  have hx : markedPauliCoordinates X = BoundaryV2.rootedRank32Embed s A :=
    (congrArg Subtype.val ((BoundaryV2.rootedRank32MatrixEquivCorner s).apply_symm_apply
      (markedSourceCornerEquiv s hs X))).symm
  have hy : markedPauliCoordinates Y = BoundaryV2.rootedRank32Embed s B :=
    (congrArg Subtype.val ((BoundaryV2.rootedRank32MatrixEquivCorner s).apply_symm_apply
      (markedSourceCornerEquiv s hs Y))).symm
  calc
    _ = Matrix.trace ((markedPauliCoordinates X)ᴴ * markedPauliCoordinates Y) :=
      (markedPauliCoordinates_pairing X Y).symm
    _ = Matrix.trace ((BoundaryV2.rootedRank32Embed s A)ᴴ * BoundaryV2.rootedRank32Embed s B) := by
      rw [hx,hy]
    _ = Matrix.trace (Aᴴ*B) := markedRootedEmbed_pairing s A B
    _ = _ := (marked_reindex_pairing
      (Fintype.equivFinOfCardEq BoundaryV2.rootedSpatialIndex_card)
      (Fintype.equivFinOfCardEq (BoundaryV2.pauliCharacterPlusSupport_card s hs)) A B).symm

/-- MD G017. The original support basis supplies the complete compression and its pairing. -/
theorem marked_matrix_space (V : ParentDirections) (k : ℕ) (j : Word k) (s : Fin 4)
    (hs : s ≠ 0) (complete : MarkedComplete V k j s) :
    ∃ e : markedCompression (defectSpace V k j) s ≃ₗ[ℂ] Matrix32,
      ∀ X Y, pairing X.val Y.val = pairing32 (e X) (e Y) := by
  change markedCompression (defectSpace V k j) s = fullMarkedSpace s at complete
  rw [complete]
  exact ⟨markedMatrixCoordinates s hs,markedMatrixCoordinates_pairing s hs⟩
end
end PalomarChallenge
namespace PalomarChallenge.Part10Draft
open Part8Draft Part9Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix BigOperators ComplexOrder

theorem sectorSample_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (c : TypeAt V k j) (p : ChallengeIV.Face) (a : SourceIndex) :
    sectorSamples V k j c (p.val,a) =
      ChallengeIV.selectedSamples (sourceParent V hV k j) c.val (p,a) := by
  simp only [sectorSamples,p.property,ite_true,sample,ChallengeIV.selectedSamples]
  rfl

/-- The challenge's zero entries for unoriented pairs add no samples or scale. -/
theorem sectorSampleQuadratic_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (c : TypeAt V k j) :
    sampleQuadratic (sectorSamples V k j c) =
      ChallengeIV.quadraticDefectMatrix
        (ChallengeIV.selectedSamples (sourceParent V hV k j) c.val) := by
  classical
  let term (p : Fin 4 × Fin 4) (a : SourceIndex) : WindowOperator :=
    (sectorSamples V k j c (p,a))ᴴ * sectorSamples V k j c (p,a) +
      sectorSamples V k j c (p,a) * (sectorSamples V k j c (p,a))ᴴ
  have split := Fintype.sum_subtype_add_sum_subtype
    (fun p : Fin 4 × Fin 4 => p.1 < p.2) (fun p => ∑ a : SourceIndex, term p a)
  have hz : (∑ p : {p : Fin 4 × Fin 4 // ¬ p.1 < p.2},
      ∑ a : SourceIndex, term p a) = 0 := by
    apply Finset.sum_eq_zero
    intro p _
    apply Finset.sum_eq_zero
    intro a _
    have hz : sectorSamples V k j c (p.val,a) = 0 := ite_eq_right p.property
    simp only [term,hz,Matrix.conjTranspose_zero,Matrix.zero_mul,add_zero]
  rw [hz,add_zero] at split
  unfold sampleQuadratic ChallengeIV.quadraticDefectMatrix
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  change (∑ p : Fin 4 × Fin 4, ∑ a : SourceIndex, term p a) = _
  rw [← split]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro a _
  change (sectorSamples V k j c (p.val,a))ᴴ * sectorSamples V k j c (p.val,a) +
      sectorSamples V k j c (p.val,a) * (sectorSamples V k j c (p.val,a))ᴴ = _
  exact congrArg (fun X : WindowOperator => Xᴴ*X+X*Xᴴ)
    (sectorSample_source V hV k j c p a)

/-- Exact equality with the quadratic used by the original S.V momentum operator. -/
theorem sectorQuadratic_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (c : TypeAt V k j) :
    sectorQuadratic V k j c = ChallengeIV.spatialQuadratic (sourceParent V hV k j) c.val := by
  have he : spatialEmbedding = ChallengeIV.spatialPauliEmbedding := rfl
  rw [sectorQuadratic,sectorSampleQuadratic_source V hV,he]
  rfl

/-- No mass scale or alternative eigenproblem is introduced by the interface. -/
theorem sectorRest_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (c : TypeAt V k j) :
    positiveSqrt (sectorQuadratic V k j c) =
      PartVMomentumSourceMatch.actualRest (sourceParent V hV k j) c.val := by
  rw [sectorQuadratic_source V hV]
  unfold positiveSqrt PartVMomentumSourceMatch.actualRest ChallengeIV.spectralRestMomentum
  rw [dite_eq_left (ChallengeIV.spatialQuadratic_pos _ _).isHermitian]
  rfl

/-- The S.V current is the existing positive-root observable in the same canonical sector. -/
theorem sectorCurrent_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (c : TypeAt V k j) (v : ℝ) :
    PartV6SpectralEventCurrent.currentBlock (sourceParent V hV k j) c.val v =
      (v : ℂ) • (c.valᴴ * leftAction
        (spatialEmbedding * positiveSqrt (sectorQuadratic V k j c) * spatialEmbeddingᴴ) * c.val) := by
  rw [sectorRest_source V hV]
  rfl

/-- The same current has exactly the source's spectral expectation; no density is substituted. -/
theorem sectorCurrent_spectral (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (c : TypeAt V k j) (v : ℝ) (R : SourceOperator) :
    (R * ((v : ℂ) • (c.valᴴ * leftAction
      (spatialEmbedding * positiveSqrt (sectorQuadratic V k j c) * spatialEmbeddingᴴ) * c.val))).trace =
      (v : ℂ) * (PartV6SpectralEventCurrent.sectorSpatial c.val R *
        positiveSqrt (sectorQuadratic V k j c)).trace := by
  rw [← sectorCurrent_source V hV,sectorRest_source V hV]
  exact PartV6SpectralEventCurrent.currentBlock_pairing _ _ _ _

/-- The actual mass-current comparison uses precisely the compact window defect,
including its finite quadratic term. This is not the Einstein contraction. -/
theorem sectorCurrent_order_difference (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (c : TypeAt V k j) (v : ℝ) (μ ν : Fin 4) :
    let O : SourceOperator := (v : ℂ) • (c.valᴴ * leftAction
      (spatialEmbedding * positiveSqrt (sectorQuadratic V k j c) * spatialEmbeddingᴴ) * c.val)
    let A := barred (childWindow V k j μ) * barred (childWindow V k j ν)
    let B := barred (childWindow V k j ν) * barred (childWindow V k j μ)
    let D := windowDefect V k j μ ν
    Aᴴ*O*A-Bᴴ*O*B = Bᴴ*(Dᴴ*O+O*D+Dᴴ*O*D)*B := by
  dsimp only
  rw [← sectorCurrent_source V hV]
  exact PartV6DilationPlaquetteBalance.actual_mass_current_order_difference
    (sourceParent V hV k j) c.val μ ν v

/-- S.V.6(iv)(e): the original response contraction with the compact
sector quadratic and its positive root, on the same window operator space. -/
theorem sectorCurrent_coupling_source (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (c : TypeAt V k j) (v : ℝ)
    (R : SourceOperator) (H : WindowOperator) :
    let O : SourceOperator := (v : ℂ) • (c.valᴴ * leftAction
      (spatialEmbedding * positiveSqrt (sectorQuadratic V k j c) * spatialEmbeddingᴴ) * c.val)
    let K := PartV6WindowCouplingResponse.sourceTensor R O
    (R * (Complex.I •
      (O * PartV6SameWindowResponse.sourceGenerator H -
        PartV6SameWindowResponse.sourceGenerator H * O))).trace =
      (H * (PartV6DerivedCouplingTensors.leftTensor K -
        PartV6DerivedCouplingTensors.rightTensor K)).trace := by
  dsimp only
  rw [← sectorCurrent_source V hV]
  exact PartV6WindowCouplingResponse.source_generator_coupling _ _ _
end
end PalomarChallenge.Part10Draft
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix

/-- The compact conditional coherent state is the original generated projector. -/
theorem Omega_projector (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) :
    Omega V k j n * Omega V k j n = Omega V k j n := by
  rw [Omega_source V hV,Matrix.submatrix_mul_equiv]
  exact congrArg (fun R => R.submatrix (recordSourceEquiv n) (recordSourceEquiv n))
    (PartVGeneratedState.state_projector _ n)

/-- This is the existing Fisher-response normalization for the constructed
conditional corner. It does not identify it with the gravitational kappa. -/
theorem Omega_force_fisher (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (H P : Operator (Word n × WindowIndex)) :
    (Omega V k j n * (Complex.I • (P*H-H*P))).trace =
      (1/2 : ℂ) * PartV6ForceFisherPairing.fisherPair (Omega V k j n) H
        (PartV6ForceFisherPairing.momentumDirection (Omega V k j n) P) := by
  exact PartV6ForceFisherPairing.force_equals_fisher_pair _ _ _
    (Omega_projector V hV k j n)
end
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable

theorem hsLength_Q_sq (k : ℕ) (j : Word k) : (hsLength (Q k j))^2 = (2 : ℝ)^k := by
  have hc : pairing (Q k j) (Q k j) = ((2 : ℝ)^k : ℂ) := by
    simp [pairing, Q_pairing]
  have h : (pairing (Q k j) (Q k j)).re = (2 : ℝ)^k := by
    rw [hc]
    norm_cast
  rw [hsLength, h, Real.sq_sqrt (by positivity)]

theorem normalizedQ_Q_pairing (k : ℕ) (j : Word k) :
    pairing (normalizedQ (Q k j)) (normalizedQ (Q k j)) = 1 := by
  have hsq := hsLength_Q_sq k j
  have hn : hsLength (Q k j) ≠ 0 := by
    intro h
    rw [h] at hsq
    have hp : (0 : ℝ) < 2^k := by positivity
    exact (ne_of_gt hp) (by nlinarith [hsq])
  have hc : (hsLength (Q k j) : ℂ) ≠ 0 := by exact_mod_cast hn
  have hsC : (hsLength (Q k j) : ℂ)^2 = (2 : ℂ)^k := by exact_mod_cast hsq
  simp only [normalizedQ, pairing, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Q_pairing, ite_true,
    Nat.cast_pow, Nat.cast_ofNat]
  simp only [map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← hsC]
  field_simp

/-- MD D062(b.iii). Future operator coordinates and their continuation records. -/
abbrev FutureIndex (k L : ℕ) := (FrameIndex (k+L) × FrameIndex (k+L)) × Word L
/-- MD D062(b.iii). Each record selects its normalized future-frame vector. -/
def futureInclusion (k : ℕ) (j : Word k) (L : ℕ) : Matrix (FutureIndex k L) (Word L) ℂ :=
  fun (a,η) ξ => if η = ξ then vec (normalizedQ (Q (k+L) (appendWord j L η))) a else 0
/-- MD D062(b.iii). Coherent assembly of an arbitrary record matrix. -/
def futureAssembly (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :=
  futureInclusion k j L * R * (futureInclusion k j L)ᴴ

theorem futureInclusion_isometry (k : ℕ) (j : Word k) (L : ℕ) :
    (futureInclusion k j L)ᴴ * futureInclusion k j L = 1 := by
  ext η ξ
  change (∑ a : (FrameIndex (k+L) × FrameIndex (k+L)) × Word L,
    star (if a.2 = η then vec (normalizedQ (Q (k+L) (appendWord j L a.2))) a.1 else 0) *
      (if a.2 = ξ then vec (normalizedQ (Q (k+L) (appendWord j L a.2))) a.1 else 0)) =
      if η = ξ then 1 else 0
  rw [Fintype.sum_prod_type]
  by_cases h : η = ξ
  · subst ξ
    simp only [apply_ite star, star_zero, ite_mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (BoundaryV2.trace_pair _ _).trans (normalizedQ_Q_pairing _ _)
  · simp [h, Ne.symm h]

/-- MD C043(b). Coherent assembly preserves rank, positivity and trace. -/
theorem future_rank (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :
    (futureAssembly k j L R).rank = R.rank ∧
      (R.PosSemidef → (futureAssembly k j L R).PosSemidef) ∧
      Matrix.trace (futureAssembly k j L R) = Matrix.trace R := by
  let F := futureInclusion k j L
  have hF : Fᴴ * F = 1 := futureInclusion_isometry k j L
  have hrecover : Fᴴ * (F * R * Fᴴ) * F = R := by
    calc
      Fᴴ * (F * R * Fᴴ) * F = (Fᴴ * F) * R * (Fᴴ * F) := by
        simp only [Matrix.mul_assoc]
      _ = R := by rw [hF, one_mul, mul_one]
  constructor
  · apply le_antisymm
    · exact (Matrix.rank_mul_le_left (F * R) Fᴴ).trans (Matrix.rank_mul_le_right F R)
    · calc
        R.rank = (Fᴴ * (F * R * Fᴴ) * F).rank := congrArg Matrix.rank hrecover.symm
        _ ≤ (F * R * Fᴴ).rank :=
          (Matrix.rank_mul_le_left (Fᴴ * (F * R * Fᴴ)) F).trans
            (Matrix.rank_mul_le_right Fᴴ (F * R * Fᴴ))
  constructor
  · exact fun hR => hR.mul_mul_conjTranspose_same F
  · change Matrix.trace (F * R * Fᴴ) = Matrix.trace R
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hF, one_mul]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false

private theorem cast_word_succ {n m : ℕ} (h : n = m) (w : Word n) (μ : Fin 4) :
    cast (congrArg Word (congrArg Nat.succ h)) (show Word (n+1) from (w,μ)) =
      (show Word (m+1) from (cast (congrArg Word h) w,μ)) := by
  subst m
  rfl

theorem firstWord_zero (μ : Fin 4) (η : Word 0) : firstWord 0 μ η = ((),μ) := rfl

theorem firstWord_succ (n : ℕ) (μ : Fin 4) (η : Word n) (ν : Fin 4) :
    firstWord (n+1) μ (η,ν) = (firstWord n μ η,ν) := by
  unfold firstWord
  change cast (congrArg Word (congrArg Nat.succ (by omega : 1+n=n+1)))
      (show Word ((1+n)+1) from (appendWord (k:=1) ((),μ) n η,ν)) = _
  exact cast_word_succ (by omega : 1+n=n+1) _ _
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

/-- MD C043(c). Separate the first symbol of a future record. -/
def splitFirst : (n : ℕ) → Word (n+1) → Fin 4 × Word n
  | 0, ((),μ) => (μ,())
  | n+1, (η,ν) => let (μ,ξ) := splitFirst n η; (μ,(ξ,ν))

theorem splitFirst_firstWord (n : ℕ) (μ : Fin 4) (η : Word n) :
    splitFirst n (firstWord n μ η) = (μ,η) := by
  induction n with
  | zero => cases η; rfl
  | succ n ih =>
    rcases η with ⟨η,ν⟩
    rw [firstWord_succ]
    simp only [splitFirst, ih]

theorem firstWord_splitFirst (n : ℕ) (η : Word (n+1)) :
    firstWord n (splitFirst n η).1 (splitFirst n η).2 = η := by
  induction n with
  | zero => rcases η with ⟨u,μ⟩; cases u; rfl
  | succ n ih =>
    rcases η with ⟨η,ν⟩
    simp only [splitFirst]
    rw [firstWord_succ, ih]

/-- MD C043(c). One symbol moves from future to current history at fixed total length. -/
def recordRegroup (k n : ℕ) : Word k × Word (n+1) ≃ Word (k+1) × Word n where
  toFun := fun (j,η) => let (μ,ξ) := splitFirst n η; ((j,μ),ξ)
  invFun := fun ((j,μ),ξ) => (j,firstWord n μ ξ)
  left_inv := by
    rintro ⟨j,η⟩
    simp only
    exact congrArg (fun ζ => (j,ζ)) (firstWord_splitFirst n η)
  right_inv := by
    rintro ⟨⟨j,μ⟩,ξ⟩
    simp only [splitFirst_firstWord]

/-- MD C043(c). Permutation matrix of the same record equivalence. -/
def regroupMatrix (k n : ℕ) : Matrix (Word (k+1) × Word n) (Word k × Word (n+1)) ℂ :=
  fun b a => if recordRegroup k n a = b then 1 else 0

private theorem equivalence_matrix_left {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    let M : Matrix κ ι ℂ := fun b a => if e a = b then 1 else 0
    Mᴴ * M = 1 := by
  classical
  apply Matrix.ext
  intro a b
  change (∑ c : κ, star (if e a = c then (1 : ℂ) else 0) *
    (if e b = c then 1 else 0)) = if a = b then 1 else 0
  rw [Finset.sum_eq_single (e a)]
  · by_cases h : a = b <;> simp [h, e.injective.eq_iff, eq_comm]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

private theorem equivalence_matrix_right {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) :
    let M : Matrix κ ι ℂ := fun b a => if e a = b then 1 else 0
    M * Mᴴ = 1 := by
  classical
  apply Matrix.ext
  intro a b
  change (∑ c : ι, (if e c = a then (1 : ℂ) else 0) *
    star (if e c = b then 1 else 0)) = if a = b then 1 else 0
  rw [Finset.sum_eq_single (e.symm a)]
  · by_cases h : a = b <;> simp [h]
  · intro c _ hc
    have hca : e c ≠ a := by simpa [e.eq_symm_apply] using hc
    simp [hca]
  · simp

/-- MD C043(c). Both regrouped spaces have 4^(k+n+1) records, with a unitary comparison. -/
theorem record_regroup (k n : ℕ) :
    (∀ j μ η, recordRegroup k n (j,firstWord n μ η) = ((j,μ),η)) ∧
      (regroupMatrix k n)ᴴ * regroupMatrix k n = 1 ∧
      regroupMatrix k n * (regroupMatrix k n)ᴴ = 1 ∧
      Fintype.card (Word k × Word (n+1)) = 4^(k+n+1) ∧
      Fintype.card (Word (k+1) × Word n) = 4^(k+n+1) := by
  refine ⟨?_, equivalence_matrix_left (recordRegroup k n),
    equivalence_matrix_right (recordRegroup k n), ?_, ?_⟩
  · intro j μ η
    simp only [recordRegroup, Equiv.coe_fn_mk, splitFirst_firstWord]
    rfl
  · rw [Fintype.card_prod, word_card, word_card, ← pow_add]
    congr 1
  · rw [Fintype.card_prod, word_card, word_card, ← pow_add]
    congr 1
    omega
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker

theorem zeroExtend_injective (ι : Type) [Fintype ι] [DecidableEq ι] :
    Function.Injective (zeroExtend ι) := by
  intro A B h
  ext i j
  have h00 := congrArg (fun M : Operator (ι × Fin 2) => M (i,0) (j,0)) h
  simpa [zeroExtend, BoundaryV2.zeroExtend, E, BoundaryV2.E] using h00

theorem prefixHistory_dimension (k : ℕ) (j : Word k) :
    Module.finrank ℂ (prefixHistory k j) = k+1 := by
  induction k with
  | zero =>
    apply finrank_span_singleton
    exact one_ne_zero (α := Operator Unit)
  | succ k ih =>
    obtain ⟨j,μ⟩ := j
    let P := (1 : Operator (FrameIndex k)) ⊗ₖ E (0 : Fin 2) 0
    let old := (prefixHistory k j).map (zeroExtend (FrameIndex k))
    have kept : ∀ X ∈ old, P * X = X := by
      rintro _ ⟨A,_,rfl⟩
      change ((1 : Operator (FrameIndex k)) ⊗ₖ E (0 : Fin 2) 0) * (A ⊗ₖ E 0 0) = _
      rw [← Matrix.mul_kronecker_mul, one_mul]
      simp [E, zeroExtend, BoundaryV2.zeroExtend, BoundaryV2.E]
    have strict : P * 1 ≠ (1 : Operator (FrameIndex k × Fin 2)) := by
      intro h
      rw [mul_one] at h
      have entry := congrArg (fun M : Operator (FrameIndex k × Fin 2) =>
        M (origin k,1) (origin k,1)) h
      change (1 : Operator (FrameIndex k)) (origin k) (origin k) *
        (E (0 : Fin 2) 0) 1 1 =
        (1 : Operator (FrameIndex k × Fin 2)) (origin k,1) (origin k,1) at entry
      simp [E] at entry
    have step := (BoundaryV2.prefix_history_step (ι := FrameIndex k × Fin 2)
      P 1 _ old kept (Part9Draft.Q_involution (k+1) (j,μ)).2 strict).2
    have same : Module.finrank ℂ old = Module.finrank ℂ (prefixHistory k j) :=
      (Submodule.equivMapOfInjective (zeroExtend (FrameIndex k))
        (zeroExtend_injective _) (prefixHistory k j)).finrank_eq.symm
    exact step.trans (congrArg (fun n : ℕ => n+1) (same.trans (ih j)))

theorem linearAct_rank {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : Superoperator ι) : C.rank = Module.finrank ℂ (linearAct C).range := by
  let b := EuclideanSpace.basisFun (ι × ι) ℂ
  have h := Matrix.rank_eq_finrank_range_toLin C b.toBasis b.toBasis
  change C.rank = Module.finrank ℂ
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι × ι)) C).range at h
  rw [h, coordinate_action_range]
  exact (Submodule.equivMapOfInjective
    (BoundaryV2.liouvilleCoordinates ι).toLinearMap
    (BoundaryV2.liouvilleCoordinates ι).injective (linearAct C).range).finrank_eq.symm

theorem piHistory_rank (k : ℕ) (j : Word k) : (piHistory k j).rank = k+1 := by
  rw [linearAct_rank, piHistory, (opProjection_spec (prefixHistory k j)).2,
    prefixHistory_dimension]

/-- MD C031. History rank and its strictly positive logarithmic increment. -/
theorem history_entropy (k : ℕ) (j : Word k) (μ : Fin 4) :
    historyEntropy k j = Real.log (k+1) ∧
    historyEntropy (k+1) (j,μ) - historyEntropy k j =
      Real.log (((k : ℝ)+2) / ((k : ℝ)+1)) ∧
    0 < historyEntropy (k+1) (j,μ) - historyEntropy k j := by
  have h (n : ℕ) (w : Word n) : historyEntropy n w = Real.log ((n : ℝ)+1) := by
    simp only [historyEntropy, piHistory_rank, Nat.cast_add, Nat.cast_one]
  have h1 : 0 < (k : ℝ)+1 := by positivity
  have h2 : 0 < (k : ℝ)+2 := by positivity
  have hd : historyEntropy (k+1) (j,μ) - historyEntropy k j =
      Real.log (((k : ℝ)+2) / ((k : ℝ)+1)) := by
    rw [h (k+1) (j,μ), h k j, Real.log_div (ne_of_gt h2) (ne_of_gt h1)]
    norm_num [Nat.cast_add, Nat.cast_one, add_assoc]
  refine ⟨h k j, hd, ?_⟩
  rw [hd]
  exact Real.log_pos ((one_lt_div h1).2 (by linarith))
end
end PalomarChallenge
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker InnerProductSpace

def historyGenerator : (K : ℕ) → Word K → Fin (K+1) → Operator (FrameIndex K)
  | 0, j, _ => Q 0 j
  | K+1, (j,μ), n => Fin.lastCases (Q (K+1) (j,μ))
      (fun r => zeroExtend (FrameIndex K) (historyGenerator K j r)) n
def historyFlag (K : ℕ) (j : Word K) (n : ℕ) :
    Submodule ℂ (Operator (FrameIndex K)) :=
  Submodule.span ℂ {X | ∃ r : Fin (K+1), r.val ≤ n ∧ X = historyGenerator K j r}
def piFlag (K : ℕ) (j : Word K) (n : ℕ) := opProjection (historyFlag K j n)
def historyCorner (K : ℕ) (j : Word K) : ℕ → Superoperator (FrameIndex K)
  | 0 => piFlag K j 0
  | n+1 => piFlag K j (n+1) - piFlag K j n

private theorem span_range_lastCases {E : Type*} [AddCommGroup E] [Module ℂ E]
    {n : ℕ} (last : E) (earlier : Fin n → E) :
    Submodule.span ℂ (Set.range (Fin.lastCases last earlier)) =
      Submodule.span ℂ (Set.range earlier) ⊔ ℂ ∙ last := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    refine Fin.lastCases ?_ (fun r => ?_) i
    · simpa using Submodule.mem_sup_right (Submodule.mem_span_singleton_self last)
    · simpa using Submodule.mem_sup_left
        (Submodule.subset_span (Set.mem_range_self r))
  · apply sup_le
    · apply Submodule.span_le.mpr
      rintro x ⟨r,rfl⟩
      exact Submodule.subset_span ⟨r.castSucc,by simp⟩
    · apply Submodule.span_le.mpr
      rintro x (rfl : x = last)
      exact Submodule.subset_span ⟨Fin.last n,by simp⟩

theorem historyGenerator_span (K : ℕ) (j : Word K) :
    Submodule.span ℂ (Set.range (historyGenerator K j)) = prefixHistory K j := by
  induction K with
  | zero =>
      change Submodule.span ℂ (Set.range (fun _ : Fin 1 => Q 0 j)) = ℂ ∙ Q 0 j
      congr 1
      ext X
      simp
  | succ K ih =>
      obtain ⟨j,μ⟩ := j
      let last : Operator (FrameIndex K × Fin 2) :=
        Q (K+1) (show Word (K+1) from (j,μ))
      let earlier := fun r => zeroExtend (FrameIndex K) (historyGenerator K j r)
      change Submodule.span ℂ (Set.range (Fin.lastCases last earlier)) =
        (prefixHistory K j).map (zeroExtend (FrameIndex K)) ⊔ ℂ ∙ last
      rw [span_range_lastCases]
      change Submodule.span ℂ
        (Set.range ((zeroExtend (FrameIndex K)) ∘ historyGenerator K j)) ⊔ _ = _
      rw [Set.range_comp, ← Submodule.map_span, ih j]

theorem historyGenerator_linearIndependent (K : ℕ) (j : Word K) :
    LinearIndependent ℂ (historyGenerator K j) := by
  apply linearIndependent_iff_card_eq_finrank_span.mpr
  change Fintype.card (Fin (K+1)) =
    Module.finrank ℂ (Submodule.span ℂ (Set.range (historyGenerator K j)))
  rw [historyGenerator_span, prefixHistory_dimension]
  simp

def coordinateHistoryGenerator (K : ℕ) (j : Word K) :
    Fin (K+1) → EuclideanSpace ℂ (FrameIndex K × FrameIndex K) :=
  fun n => BoundaryV2.liouvilleCoordinates (FrameIndex K) (historyGenerator K j n)

def historyInnovation (K : ℕ) (j : Word K) :=
  InnerProductSpace.gramSchmidtNormed ℂ (coordinateHistoryGenerator K j)

theorem historyInnovation_orthonormal (K : ℕ) (j : Word K) :
    Orthonormal ℂ (historyInnovation K j) := by
  apply InnerProductSpace.gramSchmidtNormed_orthonormal
  exact (historyGenerator_linearIndependent K j).map'
    (BoundaryV2.liouvilleCoordinates (FrameIndex K)).toLinearMap
    (LinearMap.ker_eq_bot.mpr (BoundaryV2.liouvilleCoordinates (FrameIndex K)).injective)

def flagIndices (K n : ℕ) : Finset (Fin (K+1)) := Finset.univ.filter (fun r => r.val ≤ n)

theorem flagIndices_coe (K n : ℕ) (hn : n ≤ K) :
    (flagIndices K n : Set (Fin (K+1))) = Set.Iic ⟨n,by omega⟩ := by
  ext r
  simp [flagIndices, Fin.le_def]

theorem historyFlag_coordinates (K : ℕ) (j : Word K) (n : ℕ) (hn : n ≤ K) :
    (historyFlag K j n).map
      (BoundaryV2.liouvilleCoordinates (FrameIndex K)).toLinearMap =
    Submodule.span ℂ
      ((flagIndices K n).image (historyInnovation K j) :
        Set (EuclideanSpace ℂ (FrameIndex K × FrameIndex K))) := by
  rw [Finset.coe_image, flagIndices_coe K n hn, historyInnovation,
    InnerProductSpace.span_gramSchmidtNormed,
    InnerProductSpace.span_gramSchmidt_Iic, historyFlag, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨A, ⟨r,hr,rfl⟩, rfl⟩
    exact ⟨r, hr, rfl⟩
  · rintro ⟨r,hr,rfl⟩
    exact ⟨historyGenerator K j r, ⟨r,hr,rfl⟩, rfl⟩

def innovationCorner (K : ℕ) (j : Word K) (r : Fin (K+1)) :
    Superoperator (FrameIndex K) :=
  Matrix.vecMulVec (historyInnovation K j r) (star (historyInnovation K j r))

theorem piFlag_eq_sum (K : ℕ) (j : Word K) (n : ℕ) (hn : n ≤ K) :
    piFlag K j n = ∑ r ∈ flagIndices K n, innovationCorner K j r := by
  let b := OrthonormalBasis.span (historyInnovation_orthonormal K j) (flagIndices K n)
  have h := b.starProjection_eq_sum_rankOne
  have hcoord := opProjection_coordinates (historyFlag K j n)
  simp only [historyFlag_coordinates K j n hn] at hcoord
  have hlin := congrArg ContinuousLinearMap.toLinearMap (hcoord.trans h)
  apply Matrix.toEuclideanLin.injective
  change ((Matrix.toEuclideanCLM (𝕜 := ℂ)
    (n := FrameIndex K × FrameIndex K)) (piFlag K j n)).toLinearMap = _
  rw [piFlag, hlin, map_sum]
  simp only [ContinuousLinearMap.toLinearMap_sum]
  calc
    _ = ∑ r : flagIndices K n, Matrix.toEuclideanLin (innovationCorner K j r) := by
      apply Finset.sum_congr rfl
      intro r _
      apply Matrix.toEuclideanLin.symm.injective
      rw [LinearEquiv.symm_apply_apply]
      simp [innovationCorner, b, InnerProductSpace.symm_toEuclideanLin_rankOne]
    _ = _ := Finset.sum_coe_sort (flagIndices K n)
      (fun r : Fin (K+1) => Matrix.toEuclideanLin (innovationCorner K j r))

theorem historyCorner_eq_innovation (K : ℕ) (j : Word K) (n : ℕ) (hn : n ≤ K) :
    historyCorner K j n = innovationCorner K j ⟨n,by omega⟩ := by
  cases n with
  | zero =>
    rw [historyCorner, piFlag_eq_sum K j 0 (by omega)]
    have hs : flagIndices K 0 = {⟨0,by omega⟩} := by
      ext r
      simp only [flagIndices, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hs, Finset.sum_singleton]
  | succ n =>
    rw [historyCorner, piFlag_eq_sum K j (n+1) hn,
      piFlag_eq_sum K j n (by omega)]
    have hs : flagIndices K (n+1) =
        insert ⟨n+1,by omega⟩ (flagIndices K n) := by
      ext r
      simp only [flagIndices, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : (⟨n+1,by omega⟩ : Fin (K+1)) ∉ flagIndices K n := by
      simp [flagIndices]
    rw [hs, Finset.sum_insert hnot]
    abel

/-- Matrix coordinates of a complete Hilbert-space unitary. -/
def unitaryMatrix {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) : Operator ι :=
  Matrix.toEuclideanLin.symm U.toLinearEquiv.toLinearMap

theorem unitaryMatrix_unitary {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι) :
    IsMatrixUnitary (unitaryMatrix U) := by
  have h := U.toMatrix_mem_unitaryGroup
    (EuclideanSpace.basisFun ι ℂ) (EuclideanSpace.basisFun ι ℂ)
  exact ⟨Unitary.star_mul_self_of_mem h, Unitary.mul_star_self_of_mem h⟩

theorem unitaryMatrix_corner {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι)
    (x : EuclideanSpace ℂ ι) :
    adjointAction (unitaryMatrix U) (Matrix.vecMulVec x (star x)) =
      Matrix.vecMulVec (U x) (star (U x)) := by
  let V := U.toContinuousLinearEquiv.toContinuousLinearMap
  let E := Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)
  have hm : (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)) (unitaryMatrix U) = V := by
    apply ContinuousLinearMap.coe_injective
    exact Matrix.toEuclideanLin.apply_symm_apply _
  have heq : V * InnerProductSpace.rankOne ℂ x x * V.adjoint =
        InnerProductSpace.rankOne ℂ (U x) (U x) := by
      change (V.comp (InnerProductSpace.rankOne ℂ x x)).comp V.adjoint = _
      rw [InnerProductSpace.comp_rankOne, InnerProductSpace.rankOne_comp,
        ContinuousLinearMap.adjoint_adjoint]
      rfl
  have hr (y : EuclideanSpace ℂ ι) :
      Matrix.toEuclideanLin (Matrix.vecMulVec y (star y)) =
        (InnerProductSpace.rankOne ℂ y y).toLinearMap := by
    apply Matrix.toEuclideanLin.symm.injective
    rw [LinearEquiv.symm_apply_apply, InnerProductSpace.symm_toEuclideanLin_rankOne]
  have hr' (y : EuclideanSpace ℂ ι) :
      E (Matrix.vecMulVec y (star y)) = InnerProductSpace.rankOne ℂ y y := by
    apply ContinuousLinearMap.coe_injective
    exact hr y
  have hs : E ((unitaryMatrix U)ᴴ) = V.adjoint := by
    change E (star (unitaryMatrix U)) = star V
    rw [map_star, hm]
  apply E.injective
  change E (unitaryMatrix U * Matrix.vecMulVec x (star x) * (unitaryMatrix U)ᴴ) = _
  simp only [map_mul]
  change E (unitaryMatrix U) * E (Matrix.vecMulVec x (star x)) * E ((unitaryMatrix U)ᴴ) = _
  rw [hm, hs, hr' x]
  exact heq.trans (hr' (U x)).symm

/-- MD G009. Every successive flag difference is a complete-unitary image of
the initial rank-one corner, with the initial comparison equal to identity. -/
theorem history_frames (K : ℕ) (j : Word K) :
    ∃ F : ℕ → Superoperator (FrameIndex K), F 0 = 1 ∧
      ∀ n ≤ K, IsMatrixUnitary (F n) ∧
        adjointAction (F n) (historyCorner K j 0) = historyCorner K j n := by
  let u := historyInnovation K j
  have hu := historyInnovation_orthonormal K j
  have hU (r : Fin (K+1)) : ∃ U :
      EuclideanSpace ℂ (FrameIndex K × FrameIndex K) ≃ₗᵢ[ℂ]
        EuclideanSpace ℂ (FrameIndex K × FrameIndex K), U (u 0) = u r :=
    BoundaryV2.exists_aligned_frame (u 0) (u r) (hu.norm_eq_one 0) (hu.norm_eq_one r)
  let U := fun r => Classical.choose (hU r)
  let F : ℕ → Superoperator (FrameIndex K) := fun n =>
    if hz : n = 0 then 1 else if hn : n ≤ K then
      unitaryMatrix (U ⟨n,by omega⟩) else 1
  refine ⟨F, by simp [F], ?_⟩
  intro n hn
  by_cases hz : n = 0
  · subst n
    simp [F, IsMatrixUnitary, adjointAction]
  · have hF : F n = unitaryMatrix (U ⟨n,by omega⟩) := by simp [F, hz, hn]
    refine ⟨hF ▸ unitaryMatrix_unitary _, ?_⟩
    rw [hF, historyCorner_eq_innovation K j 0 (by omega),
      historyCorner_eq_innovation K j n hn]
    change adjointAction _ (Matrix.vecMulVec (u 0) (star (u 0))) = _
    rw [unitaryMatrix_corner, Classical.choose_spec (hU ⟨n,by omega⟩)]
    rfl
end
end PalomarChallenge
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem matrixUnitary_one : IsMatrixUnitary (1 : Operator ι) :=
  BoundaryV2.isMatrixUnitary_one

theorem matrixUnitary_mul {U V : Operator ι}
    (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) : IsMatrixUnitary (U * V) :=
  BoundaryV2.isMatrixUnitary_mul hU hV

omit [DecidableEq ι] in
theorem act_smul (c : ℂ) (F : Superoperator ι) (X : Operator ι) :
    act (c • F) X = c • act F X := by
  ext a b
  simp [act, Matrix.smul_mulVec]

omit [DecidableEq ι] in
theorem barred_apply (U X : Operator ι) : act (barred U) X = adjointAction U X :=
  BoundaryV2.barredUnitary_apply U X
end
end PalomarChallenge
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

def extendComparison (k : ℕ) (U : Superoperator (FrameIndex k)) :
    Superoperator (FrameIndex (k+1)) :=
  (tensorCoordinates k).symm (U ⊗ₖ (1 : WindowOperator))

def precedingWindow (V : ParentDirections) : (k : ℕ) → Word k → WindowOperator
  | 0, _ => 1
  | k+1, (j,μ) => childWindow V k j μ

def boundaryAlignment (V : ParentDirections) :
    (k : ℕ) → Word k → Superoperator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => liftWindow k (precedingWindow V (k+1) (j,μ))ᴴ

def boundaryEndpoint (V : ParentDirections) :
    (k : ℕ) → Word k → Superoperator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => liftWindow k (childWindow V k j μ) * liftWindow k (windowLeft μ) *
      extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j)

theorem tensorCoordinates_unitary (k : ℕ) {U : Superoperator (FrameIndex (k+1))}
    (hU : IsMatrixUnitary U) : IsMatrixUnitary (tensorCoordinates k U) := by
  constructor
  · simpa only [← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg (tensorCoordinates k) hU.1
  · simpa only [← Matrix.star_eq_conjTranspose, map_star, map_mul, map_one] using
      congrArg (tensorCoordinates k) hU.2

theorem extendComparison_unitary (k : ℕ) {U : Superoperator (FrameIndex k)}
    (hU : IsMatrixUnitary U) : IsMatrixUnitary (extendComparison k U) :=
  tensorCoordinates_symm_unitary k (BoundaryV2.inheritedOperator_unitary hU)

theorem boundaryAlignment_unitary (V : ParentDirections) (hV : UnitaryDirections V) :
    ∀ k j, IsMatrixUnitary (boundaryAlignment V k j) := by
  intro k
  cases k with
  | zero => intro j; exact matrixUnitary_one
  | succ k =>
    rintro ⟨j,μ⟩
    change IsMatrixUnitary (liftWindow k ((childWindow V k j μ)ᴴ))
    exact liftWindow_unitary k (matrixUnitary_adjoint (childWindow_unitary V hV k j μ))

theorem boundaryEndpoint_unitary (V : ParentDirections) (hV : UnitaryDirections V) :
    ∀ k j, IsMatrixUnitary (boundaryEndpoint V k j) := by
  intro k
  induction k with
  | zero => intro j; exact matrixUnitary_one
  | succ k ih =>
    rintro ⟨j,μ⟩
    change IsMatrixUnitary (liftWindow k (childWindow V k j μ) *
      liftWindow k (windowLeft μ) *
      extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j))
    exact matrixUnitary_mul
      (matrixUnitary_mul (liftWindow_unitary k (childWindow_unitary V hV k j μ))
        (liftWindow_unitary k (windowLeft_unitary μ)))
      (extendComparison_unitary k (matrixUnitary_mul
        (boundaryAlignment_unitary V hV k j) (ih j)))

theorem windowLeft_apply (μ : Fin 4) (X : Operator (Fin 2)) :
    act (windowLeft μ) X = pauli μ * X := by
  change act (twoSided (pauli μ) 1) X = _
  rw [act_twoSided, mul_one]

theorem windowLeft_adjoint_apply (μ : Fin 4) (X : Operator (Fin 2)) :
    act (windowLeft μ)ᴴ X = (pauli μ)ᴴ * X := by
  have h : (windowLeft μ)ᴴ = twoSided (pauli μ)ᴴ 1 := by
    change (twoSided (pauli μ) 1)ᴴ = _
    rw [twoSided_adjoint, Matrix.conjTranspose_one]
  rw [h, act_twoSided, mul_one]

theorem childWindow_apply (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :
    act (childWindow V k j μ) = fun X => pauli μ * act (V k j) ((pauli μ)ᴴ * X) := by
  funext X
  rw [childWindow, act_mul, act_mul, windowLeft_apply, windowLeft_adjoint_apply]

/-- MD G012. Unitarity, the Pauli-conjugate formula, and cancellation of the
completed aligned parent for the exact challenge endpoint recursion. -/
theorem recursive_factorization (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    IsMatrixUnitary (boundaryEndpoint V (k+1) (j,μ)) ∧
    IsMatrixUnitary (childWindow V k j μ) ∧
    act (childWindow V k j μ) = (fun X => pauli μ * act (V k j) ((pauli μ)ᴴ * X)) ∧
    boundaryEndpoint V (k+1) (j,μ) *
      (liftWindow k (windowLeft μ) *
        extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j))ᴴ =
      liftWindow k (childWindow V k j μ) := by
  refine ⟨boundaryEndpoint_unitary V hV _ _, childWindow_unitary V hV k j μ,
    childWindow_apply V k j μ, ?_⟩
  let A := liftWindow k (childWindow V k j μ)
  let B := liftWindow k (windowLeft μ) *
    extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j)
  have hB : IsMatrixUnitary B := matrixUnitary_mul
    (liftWindow_unitary k (windowLeft_unitary μ))
    (extendComparison_unitary k (matrixUnitary_mul
      (boundaryAlignment_unitary V hV k j) (boundaryEndpoint_unitary V hV k j)))
  calc
    _ = A * (B * Bᴴ) := by simp only [A,B,boundaryEndpoint,mul_assoc]
    _ = A := by rw [hB.2, mul_one]

def alignedChild (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  boundaryEndpoint V (k+1) (j,μ) *
    (liftWindow k (windowLeft μ) *
      extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j))ᴴ

theorem alignedChild_eq_lift (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    alignedChild V k j μ = liftWindow k (childWindow V k j μ) :=
  (recursive_factorization V hV k j μ).2.2.2
end
end PalomarChallenge
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

def boundarySupport (k : ℕ) (j : Word k) : Superoperator (FrameIndex (k+1)) :=
  ∑ μ : Fin 4, frameCorner (k+1) (j,μ)

theorem word_child_eq (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    (show Word (k+1) from (j,μ)) = (j,ν) ↔ μ = ν := by
  change ((j,μ) : Word k × Fin 4) = (j,ν) ↔ μ = ν
  exact ⟨congrArg Prod.snd, fun h => h ▸ rfl⟩

theorem rawOuter_mul {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B C D : Operator ι) :
    rawOuter A B * rawOuter C D = Matrix.trace (Bᴴ * C) • rawOuter A D :=
  BoundaryV2.outer_mul A B C D

theorem act_rawOuter {ι : Type} [Fintype ι] (A B X : Operator ι) :
    act (rawOuter A B) X = Matrix.trace (Bᴴ * X) • A :=
  BoundaryV2.act_rawOuter A B X

theorem frameCorner_product (k : ℕ) (j v : Word k) :
    frameCorner k j * frameCorner k v = if j = v then frameCorner k j else 0 := by
  simp only [frameCorner, frameElement, Matrix.smul_mul, Matrix.mul_smul,
    rawOuter_mul, Part9Draft.Q_pairing]
  by_cases h : j = v
  · subst v
    simp [smul_smul]
  · simp [h]

theorem frameCorner_selfadjoint (k : ℕ) (j : Word k) :
    (frameCorner k j)ᴴ = frameCorner k j := by
  have h : (rawOuter (Q k j) (Q k j))ᴴ = rawOuter (Q k j) (Q k j) :=
    BoundaryV2.outer_adjoint _ _
  simp [frameCorner, frameElement, Matrix.conjTranspose_smul, h]

theorem frameCorner_act_Q (k : ℕ) (j v : Word k) :
    act (frameCorner k j) (Q k v) = if j = v then Q k j else 0 := by
  rw [frameCorner, frameElement, act_smul, act_rawOuter, Part9Draft.Q_pairing]
  by_cases h : j = v
  · subst v
    simp [smul_smul]
  · simp [h]

theorem frameCorner_action (k : ℕ) (j : Word k) (X : Operator (FrameIndex k)) :
    act (frameCorner k j) X = ((2 : ℂ)^k)⁻¹ • (Matrix.trace ((Q k j)ᴴ * X) • Q k j) := by
  rw [frameCorner, frameElement, act_smul, act_rawOuter]

theorem boundarySupport_projection (k : ℕ) (j : Word k) :
    IsProjection (boundarySupport k j) := by
  have hs (μ : Fin 4) : (frameCorner (k+1) (j,μ))ᴴ = frameCorner (k+1) (j,μ) :=
    frameCorner_selfadjoint (k+1) (j,μ)
  have hp (μ ν : Fin 4) : frameCorner (k+1) (j,μ) * frameCorner (k+1) (j,ν) =
      if μ = ν then frameCorner (k+1) (j,μ) else 0 := by
    have h := frameCorner_product (k+1) (j,μ) (j,ν)
    simp only [word_child_eq k j μ ν] at h
    exact h
  constructor
  · simp only [boundarySupport, Matrix.conjTranspose_sum, hs]
  · unfold boundarySupport
    rw [Matrix.sum_mul]
    simp [Matrix.mul_sum, hp]

theorem boundarySupport_range_children (k : ℕ) (j : Word k) :
    (linearAct (boundarySupport k j)).range =
      Submodule.span ℂ (Set.range (fun μ : Fin 4 => Q (k+1) (j,μ))) := by
  apply le_antisymm
  · rintro _ ⟨X,rfl⟩
    change act (boundarySupport k j) X ∈ _
    rw [boundarySupport, act_sum]
    apply Submodule.sum_mem
    intro μ _
    rw [frameCorner_action (k+1) (j,μ) X]
    exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self μ)))
  · apply Submodule.span_le.mpr
    rintro _ ⟨μ,rfl⟩
    refine ⟨Q (k+1) (j,μ), ?_⟩
    change act (boundarySupport k j) (Q (k+1) (j,μ)) = _
    rw [boundarySupport, act_sum]
    have hfix (ν : Fin 4) : act (frameCorner (k+1) (j,ν)) (Q (k+1) (j,μ)) =
        if ν = μ then Q (k+1) (j,μ) else 0 := by
      have h := frameCorner_act_Q (k+1) (j,ν) (j,μ)
      by_cases hn : ν = μ
      · subst ν
        rw [ite_eq_left rfl]
        exact h.trans (ite_eq_left rfl)
      · rw [ite_eq_right hn]
        exact h.trans (ite_eq_right ((word_child_eq k j ν μ).not.mpr hn))
    simp only [hfix]
    simp

def pauliExtension {ι : Type} (A : Operator ι) :
    Operator (Fin 2) →ₗ[ℂ] Operator (ι × Fin 2) where
  toFun X := A ⊗ₖ X
  map_add' X Y := by ext p q; simp [mul_add]
  map_smul' c X := by ext p q; simp [Matrix.smul_apply, mul_left_comm]

theorem pauliExtension_injective {ι : Type} (A : Operator ι) (hA : A ≠ 0) :
    Function.Injective (pauliExtension A) := by
  have hentry : ∃ a b, A a b ≠ 0 := by
    by_contra h
    apply hA
    ext a b
    by_contra hn
    exact h ⟨a,b,hn⟩
  exact BoundaryV2.supportedWindowOperator_injective hentry

theorem pauli_span : Submodule.span ℂ (Set.range pauli) = ⊤ := by
  have h : LinearIndependent ℂ pauli := BoundaryV2.pauli_linearIndependent
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card h]
  simp [Operator, Module.finrank_matrix]

theorem pauliExtension_range_span {ι : Type} (A : Operator ι) :
    (pauliExtension A).range =
      Submodule.span ℂ (Set.range (fun μ => A ⊗ₖ pauli μ)) := by
  symm
  change Submodule.span ℂ (Set.range ((pauliExtension A) ∘ pauli)) = _
  rw [Set.range_comp, ← Submodule.map_span, pauli_span, Submodule.map_top]

theorem Q_ne_zero (k : ℕ) (j : Word k) : Q k j ≠ 0 := by
  intro h
  have hq := (Part9Draft.Q_involution k j).2
  rw [h, zero_mul] at hq
  have hentry := congrArg (fun A : Operator (FrameIndex k) => A (origin k) (origin k)) hq
  simp at hentry

theorem boundarySupport_range_extension (k : ℕ) (j : Word k) :
    (linearAct (boundarySupport k j)).range = (pauliExtension (Q k j)).range := by
  rw [boundarySupport_range_children, pauliExtension_range_span]
  rfl

theorem boundarySupport_rank (k : ℕ) (j : Word k) : (boundarySupport k j).rank = 4 := by
  have hdim : Module.finrank ℂ (pauliExtension (Q k j)).range = 4 := by
    rw [LinearMap.finrank_range_of_inj (pauliExtension_injective _ (Q_ne_zero k j))]
    simp [Operator, Module.finrank_matrix]
  rw [linearAct_rank, boundarySupport_range_extension]
  exact hdim

theorem boundarySupport_tensor (k : ℕ) (j : Word k) :
    tensorCoordinates k (boundarySupport k j) = frameCorner k j ⊗ₖ (1 : WindowOperator) := by
  apply Matrix.ext
  rintro ⟨p,r⟩ ⟨q,s⟩
  let d : ℂ := (2 : ℂ)^k
  have hd : d ≠ 0 := by simp [d]
  have scale : (2 : ℂ)^(k+1) = 2*d := by simp [d,pow_succ,mul_comm]
  change (∑ μ : Fin 4, ((2 : ℂ)^(k+1))⁻¹ * rawOuter (Q k j ⊗ₖ pauli μ)
    (Q k j ⊗ₖ pauli μ) ((p.1,r.1),(p.2,r.2)) ((q.1,s.1),(q.2,s.2))) =
    (d⁻¹ * rawOuter (Q k j) (Q k j) p q) * (1 : WindowOperator) r s
  rw [scale]
  exact BoundaryV2.parent_line_resolution (Q k j) hd p q r s

/-- MD C033. Projection, rank, tensor factor and range of the actual child support. -/
theorem boundary_window (k : ℕ) (j : Word k) :
    IsProjection (boundarySupport k j) ∧ (boundarySupport k j).rank = 4 ∧
    tensorCoordinates k (boundarySupport k j) = frameCorner k j ⊗ₖ (1 : WindowOperator) ∧
    (linearAct (boundarySupport k j)).range =
      Submodule.span ℂ {Y | ∃ X : Operator (Fin 2), Y = Q k j ⊗ₖ X} := by
  refine ⟨boundarySupport_projection k j, boundarySupport_rank k j,
    boundarySupport_tensor k j, ?_⟩
  have hs : Submodule.span ℂ {Y | ∃ X : Operator (Fin 2), Y = Q k j ⊗ₖ X} =
      (pauliExtension (Q k j)).range := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨X,rfl⟩
      exact ⟨X,rfl⟩
    · rintro _ ⟨X,rfl⟩
      exact Submodule.subset_span ⟨X,rfl⟩
  exact (boundarySupport_range_extension k j).trans hs.symm
end
end PalomarChallenge
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

def amplifyWindowAction (k : ℕ) (F : Superoperator WindowIndex)
    (Y : Operator ((FrameIndex k × FrameIndex k) × WindowIndex)) :=
  fun (p,a) (q,b) => act F (fun c d => Y (p,c) (q,d)) a b

theorem tensorCoordinates_plaquette (k : ℕ) (U V : Superoperator (FrameIndex (k+1))) :
    tensorCoordinates k (plaquette U V) = plaquette (tensorCoordinates k U) (tensorCoordinates k V) := by
  simp only [plaquette, ← Matrix.star_eq_conjTranspose, map_mul, map_star]

theorem tensorCoordinates_alignedChild (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    tensorCoordinates k (alignedChild V k j μ) =
      (1 : Superoperator (FrameIndex k)) ⊗ₖ childWindow V k j μ := by
  rw [alignedChild_eq_lift V hV k j μ]
  exact (tensorCoordinates k).apply_symm_apply _

section Blocks
variable {κ ω : Type} [Fintype κ] [DecidableEq κ] [Fintype ω] [DecidableEq ω]

omit [DecidableEq ω] in
theorem identity_tensor_mul (U V : Operator ω) :
    ((1 : Operator κ) ⊗ₖ U) * ((1 : Operator κ) ⊗ₖ V) =
      (1 : Operator κ) ⊗ₖ (U * V) := by
  rw [← Matrix.mul_kronecker_mul, one_mul]

omit [DecidableEq ω] in
theorem identity_tensor_plaquette (U V : Operator ω) :
    plaquette ((1 : Operator κ) ⊗ₖ U) ((1 : Operator κ) ⊗ₖ V) =
      (1 : Operator κ) ⊗ₖ plaquette U V :=
  BoundaryV2.boundaryPrefix_matrixPlaquette U V

omit [DecidableEq ω] in
theorem barred_identity_tensor_apply (U : Operator ω) (Y : Operator (κ × ω))
    (p q : κ) (a b : ω) :
    act (barred ((1 : Operator κ) ⊗ₖ U)) Y (p,a) (q,b) =
      act (barred U) (fun c d => Y (p,c) (q,d)) a b := by
  rw [barred_apply ((1 : Operator κ) ⊗ₖ U) Y,
    barred_apply U (show Operator ω from fun c d => Y (p,c) (q,d))]
  simp [adjointAction, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_kronecker]
  rfl

theorem act_sub {ι : Type} [Fintype ι] (F G : Superoperator ι) (X : Operator ι) :
    act (F - G) X = act F X - act G X := by
  ext a b
  simp [act, Matrix.sub_mulVec]

omit [DecidableEq ω] in
theorem curvature_identity_tensor_apply (U V : Operator ω) (Y : Operator (κ × ω))
    (p q : κ) (a b : ω) :
    act (curvature ((1 : Operator κ) ⊗ₖ U) ((1 : Operator κ) ⊗ₖ V)) Y (p,a) (q,b) =
      act (curvature U V) (fun c d => Y (p,c) (q,d)) a b := by
  simp only [curvature, barred_mul, identity_tensor_mul, act_sub, Matrix.sub_apply,
    barred_identity_tensor_apply]
  exact (congrArg (fun Z : Operator ω => Z a b)
    (act_sub (barred (U * V)) (barred (V * U))
      (show Operator ω from fun c d => Y (p,c) (q,d)))).symm

theorem defect_identity_tensor_apply (U V : Operator ω) (Y : Operator (κ × ω))
    (p q : κ) (a b : ω) :
    act (plaquetteDefect ((1 : Operator κ) ⊗ₖ U) ((1 : Operator κ) ⊗ₖ V)) Y (p,a) (q,b) =
      act (plaquetteDefect U V) (fun c d => Y (p,c) (q,d)) a b := by
  simp only [plaquetteDefect, identity_tensor_plaquette, act_sub, Matrix.sub_apply,
    barred_identity_tensor_apply, act_one]
  have h := congrArg (fun Z : Operator ω => Z a b)
    (act_sub (barred (plaquette U V)) 1
      (show Operator ω from fun c d => Y (p,c) (q,d)))
  simp only [Matrix.sub_apply] at h
  have ho := congrArg (fun Z : Operator ω => Z a b)
    (act_one (show Operator ω from fun c d => Y (p,c) (q,d)))
  calc
    _ = act (barred (plaquette U V)) (fun c d => Y (p,c) (q,d)) a b -
        act (1 : Superoperator ω) (fun c d => Y (p,c) (q,d)) a b := by
      exact congrArg (fun z => act (barred (plaquette U V))
        (fun c d => Y (p,c) (q,d)) a b - z) ho.symm
    _ = _ := h.symm
end Blocks

/-- MD G014. The exact challenge's factorization for the plaquette and for
the full curvature/defect actions on arbitrary inherited-index blocks. -/
theorem boundary_confinement (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ ν : Fin 4) :
    tensorCoordinates k (plaquette (alignedChild V k j μ) (alignedChild V k j ν)) =
      (1 : Superoperator (FrameIndex k)) ⊗ₖ windowPlaquette V k j μ ν ∧
    (∀ Y, act (curvature (tensorCoordinates k (alignedChild V k j μ))
      (tensorCoordinates k (alignedChild V k j ν))) Y =
      amplifyWindowAction k (windowCurvature V k j μ ν) Y) ∧
    (∀ Y, act (plaquetteDefect (tensorCoordinates k (alignedChild V k j μ))
      (tensorCoordinates k (alignedChild V k j ν))) Y =
      amplifyWindowAction k (windowDefect V k j μ ν) Y) := by
  constructor
  · rw [tensorCoordinates_plaquette, tensorCoordinates_alignedChild V hV k j μ,
      tensorCoordinates_alignedChild V hV k j ν]
    exact identity_tensor_plaquette _ _
  constructor
  · intro Y
    rw [tensorCoordinates_alignedChild V hV k j μ, tensorCoordinates_alignedChild V hV k j ν]
    ext ⟨p,a⟩ ⟨q,b⟩
    exact curvature_identity_tensor_apply _ _ Y p q a b
  · intro Y
    rw [tensorCoordinates_alignedChild V hV k j μ, tensorCoordinates_alignedChild V hV k j ν]
    ext ⟨p,a⟩ ⟨q,b⟩
    exact defect_identity_tensor_apply _ _ Y p q a b
end
end PalomarChallenge
namespace PalomarChallenge.GaugeStatements
open Part8Draft
open scoped Matrix Kronecker
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Carry the two recording columns to a child by the child's own unitary window. -/
def recordingFamily (W : WindowOperator) : (k : ℕ) → Word k → WindowOperator
  | 0, _ => W
  | n+1, (j, μ) =>
    let P := recordingFamily W n j
    P * (windowLeft μ * P * (windowLeft μ)ᴴ)ᴴ

theorem recordingFamily_unitary (W : WindowOperator) (hW : IsMatrixUnitary W) :
    UnitaryDirections (recordingFamily W) := by
  intro k
  induction k with
  | zero => exact fun _ => hW
  | succ k ih =>
    rintro ⟨j,μ⟩
    change IsMatrixUnitary (recordingFamily W k j * (_ * recordingFamily W k j * _)ᴴ)
    apply BoundaryV2.isMatrixUnitary_mul (ih j)
    apply BoundaryV2.isMatrixUnitary_adjoint
    exact BoundaryV2.isMatrixUnitary_mul (BoundaryV2.isMatrixUnitary_mul (windowLeft_unitary μ) (ih j))
      (BoundaryV2.isMatrixUnitary_adjoint (windowLeft_unitary μ))

theorem recordingFamily_product (W : WindowOperator) (hW : IsMatrixUnitary W)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    recordingFamily W (k+1) (j,μ) * childWindow (recordingFamily W) k j μ =
      recordingFamily W k j := by
  change (recordingFamily W k j * (childWindow (recordingFamily W) k j μ)ᴴ) * _ = _
  rw [Matrix.mul_assoc, (childWindow_unitary _ (recordingFamily_unitary W hW) k j μ).1,
    Matrix.mul_one]

private def recordingBasis (W : WindowOperator) : LinkAction :=
  barred (Matrix.fromBlocks W 0 0 W)

private theorem recordingBasis_mul (P U : WindowOperator) :
    recordingBasis P * recordingBasis U = recordingBasis (P * U) := by
  simp only [recordingBasis, barred_mul, Matrix.fromBlocks_multiply,
    Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]

/-- The source coordinate change forced by the fixed closed recording also
intertwines the actual branch advance for these recursively defined parents. -/
theorem recordingFamily_transition (W : WindowOperator) (hW : IsMatrixUnitary W)
    (ρ : Unit32 →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ)
    (k : ℕ) (j : Word k) (μ : Fin 4) (G : Unit32) :
    (frameRecordHom (recordingFamily W (k+1) (j, μ))
      (recordingFamily_unitary W hW (k+1) (j, μ)) ρ G : LinkAction) *
      linkStep (recordingFamily W) k j μ =
    linkStep (recordingFamily W) k j μ *
      (frameRecordHom (recordingFamily W k j)
        (recordingFamily_unitary W hW k j) ρ G : LinkAction) := by
  let C := recordingBasis (recordingFamily W (k+1) (j, μ))
  let D := recordingBasis (childWindow (recordingFamily W) k j μ)
  let B := recordingBasis (recordingFamily W k j)
  have hCD : C * D = B := by
    unfold C D B
    rw [recordingBasis_mul, recordingFamily_product W hW]
  have hD : IsMatrixUnitary D :=
    linkBasis_unitary _ (childWindow_unitary _ (recordingFamily_unitary W hW) k j μ)
  have hDB : D * Bᴴ = Cᴴ := by
    rw [← hCD, Matrix.conjTranspose_mul, ← Matrix.mul_assoc, hD.2, Matrix.one_mul]
  change adjointAction Cᴴ (ρ G : LinkAction) * D = D * adjointAction Bᴴ (ρ G : LinkAction)
  simp only [adjointAction, Matrix.conjTranspose_conjTranspose]
  calc
    _ = Cᴴ * (ρ G : LinkAction) * (C * D) := by rw [Matrix.mul_assoc _ C D]
    _ = (D * Bᴴ) * (ρ G : LinkAction) * B := by rw [hCD, hDB]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem recordingFamily_initial_mark (s : Fin 4) :
    MarkedComplete (recordingFamily (fullParentDirections 0 ())) 0 () s :=
  fullParentDirections_marked 0 () s
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.Part10Draft
noncomputable section
open scoped Matrix

theorem generator_covariance (G : Unit32) (h : Generators32) (X : Matrix32) :
    action32 G (generatorAction32 h X) =
    Complex.I • (((G.1 : Operator (Fin 3)) * (h.1 : Operator (Fin 3)) *
      (G.1 : Operator (Fin 3))ᴴ) * action32 G X -
      action32 G X * ((G.2 : Operator (Fin 2)) * (h.2 : Operator (Fin 2)) *
        (G.2 : Operator (Fin 2))ᴴ)) := by
  let U := (G.1 : Operator (Fin 3))
  let W := (G.2 : Operator (Fin 2))
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self G.1
  have hW : Wᴴ * W = 1 := Unitary.coe_star_mul_self G.2
  change U * (Complex.I • ((h.1 : Operator (Fin 3)) * X - X * (h.2 : Operator (Fin 2)))) * Wᴴ =
    Complex.I • ((U * (h.1 : Operator (Fin 3)) * Uᴴ) * (U * X * Wᴴ) -
      (U * X * Wᴴ) * (W * (h.2 : Operator (Fin 2)) * Wᴴ))
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, ← Matrix.mul_assoc Wᴴ W, hU, hW,
    Matrix.one_mul, Matrix.one_mul]
end
end PalomarChallenge.Part10Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
open scoped Matrix BigOperators
set_option autoImplicit false

/-- The first and third indices of the transport commutator are contracted
in the intrinsic basis at the indicated leaf. -/
def intrinsicRicci (g : EventRepresentation) (k : ℕ) (j : Word k) : EventMatrix :=
  fun b ν => ∑ μ, tangentCurvature g k j μ ν μ b

/-- D063(b). Contracting the event-coordinate Riemann components gives the
covariant change of basis of the intrinsic Ricci matrix. -/
theorem leafRicci_intrinsic (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (h : (eventBasis g k j L η).det ≠ 0) :
    let B := (eventBasis g k j L η)⁻¹
    leafRicci g k j L η = Bᵀ * intrinsicRicci g (k+L) (appendWord j L η) * B := by
  let E := eventBasis g k j L η
  let B := E⁻¹
  let F := tangentCurvature g (k+L) (appendWord j L η)
  have hinv : B * E = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)
  have delta (μ a : Fin 4) : (∑ γ, B μ γ * E γ a) = (1 : EventMatrix) μ a :=
    congrFun (congrFun hinv μ) a
  dsimp only
  ext α β
  change (∑ γ, ∑ μ, ∑ ν, ∑ a, ∑ b, E γ a * F μ ν a b * B b α * B μ γ * B ν β) = _
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, μ]
    rw [Finset.sum_comm]
    enter [2, ν]
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
  have inner (μ ν a b : Fin 4) :
      (∑ γ, E γ a * F μ ν a b * B b α * B μ γ * B ν β) =
        (1 : EventMatrix) μ a * (B b α * F μ ν a b * B ν β) := by
    rw [← delta, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun γ _ => by ring)
  simp_rw [inner]
  conv_lhs =>
    enter [2, μ, 2, ν]
    rw [Finset.sum_comm]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  change _ = ∑ ν, (∑ b, B b α * (∑ μ, F μ ν μ b)) * B ν β
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    rw [Finset.sum_comm]
    enter [2, ν]
    rw [Finset.sum_comm]

/-- The fully contracted scalar can be calculated before changing the leaf basis. -/
theorem leafScalar_intrinsic (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (h : (eventBasis g k j L η).det ≠ 0) :
    leafScalar g k j L η =
      (minkowskiForm⁻¹ * (intrinsicRicci g (k+L) (appendWord j L η))ᵀ).trace := by
  let E := eventBasis g k j L η
  let B := E⁻¹
  let R := intrinsicRicci g (k+L) (appendWord j L η)
  have hE : IsUnit E.det := isUnit_iff_ne_zero.mpr h
  have hb : B⁻¹ = E := Matrix.nonsing_inv_nonsing_inv _ hE
  have inv : B * E = 1 := Matrix.nonsing_inv_mul _ hE
  have invT : Eᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, inv, Matrix.transpose_one]
  have hRic : leafRicci g k j L η = Bᵀ * R * B := leafRicci_intrinsic g k j L η h
  change ((leafMetric g k j L η)⁻¹ * (leafRicci g k j L η)ᵀ).trace = _
  rw [hRic]
  change ((Bᵀ * minkowskiForm * B)⁻¹ * (Bᵀ * R * B)ᵀ).trace = _
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, hb]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  have he : (E * (minkowskiForm⁻¹ * Eᵀ) * (Bᵀ * (Rᵀ * B))) =
      E * ((minkowskiForm⁻¹ * (Eᵀ * Bᵀ)) * Rᵀ * B) := by noncomm_ring
  rw [he, invT, Matrix.mul_one, Matrix.trace_mul_comm E, Matrix.mul_assoc, inv, Matrix.mul_one]

/-- The event Einstein tensor is the covariant change of basis of one matrix
at the leaf, independent of the frame used to express its components. -/
theorem leafEinstein_intrinsic (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (h : (eventBasis g k j L η).det ≠ 0) :
    let B := (eventBasis g k j L η)⁻¹
    let R := intrinsicRicci g (k+L) (appendWord j L η)
    leafEinstein g k j L η =
      Bᵀ * (R - ((minkowskiForm⁻¹ * Rᵀ).trace / 2) • minkowskiForm) * B := by
  dsimp only
  rw [leafEinstein, leafRicci_intrinsic g k j L η h, leafScalar_intrinsic g k j L η h]
  simp only [leafMetric, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
open scoped Matrix
set_option autoImplicit false

/-- Equality in every event basis is equivalent to one intrinsic coefficient
identity per branch. The zero-length continuation recovers the necessary
identity, and covariance then gives every continuation. -/
theorem leaf_source_iff_branch_source (g : EventRepresentation)
    (h : ∀ k j L η, (eventBasis g k j L η).det ≠ 0)
    (source : (k : ℕ) → Word k → EventMatrix) (κ : ℝ) :
    (∀ k j L η, leafEinstein g k j L η =
      κ • (((eventBasis g k j L η)⁻¹)ᵀ *
        source (k+L) (appendWord j L η) * (eventBasis g k j L η)⁻¹)) ↔
    (∀ k j, let R := intrinsicRicci g k j
      R - ((minkowskiForm⁻¹ * Rᵀ).trace / 2) • minkowskiForm = κ • source k j) := by
  constructor
  · intro allLeaves k j
    have eq := allLeaves k j 0 ()
    rw [leafEinstein_intrinsic g k j 0 () (h k j 0 ())] at eq
    let E := eventBasis g k j 0 ()
    let B := E⁻¹
    let R := intrinsicRicci g k j
    let G := R - ((minkowskiForm⁻¹ * Rᵀ).trace / 2) • minkowskiForm
    change Bᵀ * G * B = κ • (Bᵀ * source k j * B) at eq
    rw [← Matrix.smul_mul, ← Matrix.mul_smul] at eq
    have inv : B * E = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (h k j 0 ()))
    have invT : Eᵀ * Bᵀ = 1 := by rw [← Matrix.transpose_mul, inv, Matrix.transpose_one]
    have restore (X : EventMatrix) : Eᵀ * (Bᵀ * X * B) * E = X := by
      calc
        _ = (Eᵀ * Bᵀ) * X * (B * E) := by noncomm_ring
        _ = X := by rw [inv, invT, Matrix.one_mul, Matrix.mul_one]
    exact (restore G).symm.trans ((congrArg (fun X => Eᵀ * X * E) eq).trans (restore _))
  · intro branches k j L η
    rw [leafEinstein_intrinsic g k j L η (h k j L η), branches, Matrix.mul_smul,
      Matrix.smul_mul]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part10Draft
open Part8Draft
noncomputable section
open scoped Matrix BigOperators ComplexOrder InnerProductSpace

private theorem sampleGram_entries {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ]
    (S : Matrix (ι × ι) τ ℂ) (i j : ι) :
    sampleQuadratic (fun q a b => S (a,b) q) i j =
      (∑ b, (S * Sᴴ) (b,j) (b,i)) + ∑ b, (S * Sᴴ) (i,b) (j,b) := by
  simp only [sampleQuadratic, Finset.sum_add_distrib, Matrix.add_apply, Matrix.sum_apply,
    Matrix.mul_apply, Matrix.conjTranspose_apply]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro _ _
    apply Finset.sum_congr rfl
    intro _ _
    exact mul_comm _ _
  · exact Finset.sum_comm

theorem sampleQuadratic_basis_independent {ι τ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] (X : τ → Operator ι) (U : Operator τ) (hU : IsMatrixUnitary U) :
    sampleQuadratic (fun q => ∑ r, U r q • X r) = sampleQuadratic X := by
  let S : Matrix (ι × ι) τ ℂ := fun p q => X q p.1 p.2
  have he : (fun q => ∑ r, U r q • X r) = (fun q a b => (S * U) (a,b) q) := by
    funext q a b
    change (∑ r, U r q • X r) a b = ∑ r, X r a b * U r q
    simp [Matrix.smul_apply, Matrix.sum_apply, mul_comm]
  have hg : (S * U) * (S * U)ᴴ = S * Sᴴ := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc (S * U), Matrix.mul_assoc S U, hU.2,
      Matrix.mul_one]
  rw [he]
  ext i j
  change sampleQuadratic (fun q a b => (S * U) (a,b) q) i j =
    sampleQuadratic (fun q a b => S (a,b) q) i j
  simp only [sampleGram_entries,hg]

def RepresentsDefectQuadratic (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) (A : Operator (Fin 3)) : Prop := ∀ v : Fin 3 → ℂ,
    dotProduct (star v) (A *ᵥ v) = ∑ q : SampleIndex,
      (dotProduct (star (sectorSamples V k j c q *ᵥ (spatialEmbedding *ᵥ v)))
        (sectorSamples V k j c q *ᵥ (spatialEmbedding *ᵥ v)) +
      dotProduct (star ((sectorSamples V k j c q)ᴴ *ᵥ (spatialEmbedding *ᵥ v)))
        ((sectorSamples V k j c q)ᴴ *ᵥ (spatialEmbedding *ᵥ v)))

private theorem dot_pullback {m n : Type} [Fintype m] [Fintype n] (A : Matrix m n ℂ)
    (x : n → ℂ) (y : m → ℂ) :
    dotProduct (star x) (Aᴴ *ᵥ y) = dotProduct (star (A *ᵥ x)) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec]

private theorem compressedQuadratic_eval {ι τ n : Type} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [Fintype n] (D : Matrix ι n ℂ) (X : τ → Operator ι) (v : n → ℂ) :
    dotProduct (star v) ((Dᴴ * sampleQuadratic X * D) *ᵥ v) =
      ∑ q, (dotProduct (star (X q *ᵥ (D *ᵥ v))) (X q *ᵥ (D *ᵥ v)) +
        dotProduct (star ((X q)ᴴ *ᵥ (D *ᵥ v))) ((X q)ᴴ *ᵥ (D *ᵥ v))) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_pullback]
  simp only [sampleQuadratic, Matrix.sum_mulVec, dotProduct_sum, Matrix.add_mulVec,
    dotProduct_add, ← Matrix.mulVec_mulVec]
  apply Finset.sum_congr rfl
  intro q _
  apply congrArg₂ (· + ·)
  · exact dot_pullback (X q) _ _
  · simpa only [Matrix.conjTranspose_conjTranspose] using
      dot_pullback ((X q)ᴴ) (D *ᵥ v) ((X q)ᴴ *ᵥ (D *ᵥ v))

private theorem equal_of_quadratic_form {n : Type} [Fintype n] [DecidableEq n]
    (A B : Operator n) (h : ∀ v, dotProduct (star v) (A *ᵥ v) =
      dotProduct (star v) (B *ᵥ v)) : A = B := by
  apply Matrix.toEuclideanLin.injective
  apply (ext_inner_map _ _).mp
  intro x
  have ht : inner ℂ x (Matrix.toEuclideanLin A x) =
      inner ℂ x (Matrix.toEuclideanLin B x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    rw [dotProduct_comm _ (star _), dotProduct_comm (WithLp.ofLp (Matrix.toEuclideanLin B x)) (star _)]
    exact h (WithLp.ofLp x)
  rw [← inner_conj_symm, ht, inner_conj_symm]

theorem sectorQuadratic_characterization (V : ParentDirections) (k : ℕ) (j : Word k)
    (c : TypeAt V k j) : RepresentsDefectQuadratic V k j c (sectorQuadratic V k j c) ∧
      ∀ A, RepresentsDefectQuadratic V k j c A → A = sectorQuadratic V k j c := by
  have h : RepresentsDefectQuadratic V k j c (sectorQuadratic V k j c) := by
    exact compressedQuadratic_eval spatialEmbedding (sectorSamples V k j c)
  refine ⟨h, ?_⟩
  intro A hA
  exact equal_of_quadratic_form _ _ fun v => (hA v).trans (h v).symm
end
end PalomarChallenge.Part10Draft
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix
open NormedSpace

private def generatorEvolution {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : selfAdjoint (Operator ι)) : Multiplicative ℝ →* Matrix.unitaryGroup ι ℂ where
  toFun r := ⟨exp (r.toAdd • (Complex.I • (H : Operator ι))), by
    let A := r.toAdd • (Complex.I • (H : Operator ι))
    have hs : Aᴴ = -A := by
      have hk := (skewAdjoint.submodule ℝ (Operator ι)).smul_mem r.toAdd
        (H.property.smul_mem_skewAdjoint Complex.conj_I)
      exact hk
    constructor
    · change (exp A)ᴴ * exp A = 1
      rw [← Matrix.exp_conjTranspose, hs, ← Matrix.exp_add_of_commute _ _ (Commute.neg_left (Commute.refl A))]
      simp
    · change exp A * (exp A)ᴴ = 1
      rw [← Matrix.exp_conjTranspose, hs, ← Matrix.exp_add_of_commute _ _ (Commute.neg_right (Commute.refl A))]
      simp⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' r s := by
    apply Subtype.ext
    change exp ((r.toAdd+s.toAdd) • _) = exp _ * exp _
    rw [add_smul]
    exact Matrix.exp_add_of_commute _ _
      (((Commute.refl _).smul_left r.toAdd).smul_right s.toAdd)

variable {L : Type*} [Fintype L] [DecidableEq L]

local instance matrixNormedAddCommGroup : NormedAddCommGroup (Matrix L L ℂ) :=
  Matrix.linftyOpNormedAddCommGroup
local instance matrixAddCommGroup : AddCommGroup (Matrix L L ℂ) :=
  matrixNormedAddCommGroup.toAddCommGroup
local instance matrixMetricSpace : MetricSpace (Matrix L L ℂ) :=
  matrixNormedAddCommGroup.toMetricSpace
local instance matrixPseudoMetricSpace : PseudoMetricSpace (Matrix L L ℂ) :=
  matrixMetricSpace.toPseudoMetricSpace
local instance matrixUniformSpace : UniformSpace (Matrix L L ℂ) :=
  matrixPseudoMetricSpace.toUniformSpace
local instance matrixTopologicalSpace : TopologicalSpace (Matrix L L ℂ) :=
  matrixUniformSpace.toTopologicalSpace
local instance matrixNormedSpace : NormedSpace ℂ (Matrix L L ℂ) :=
  Matrix.linftyOpNormedSpace
local instance matrixRealNormedSpace : NormedSpace ℝ (Matrix L L ℂ) :=
  Matrix.linftyOpNormedSpace
local instance matrixModule : Module ℂ (Matrix L L ℂ) :=
  matrixNormedSpace.toModule
local instance matrixNormedRing : NormedRing (Matrix L L ℂ) :=
  Matrix.linftyOpNormedRing
local instance matrixNormedAlgebra : NormedAlgebra ℂ (Matrix L L ℂ) :=
  Matrix.linftyOpNormedAlgebra
local instance matrixRatNormedAlgebra : NormedAlgebra ℚ (Matrix L L ℂ) :=
  Matrix.linftyOpNormedAlgebra

private theorem generatorEvolution_deriv {ι : Type} [Fintype ι] [DecidableEq ι]
    (H : selfAdjoint (Operator ι)) :
    HasDerivAt (fun t : ℝ => (generatorEvolution H (.ofAdd t) : Operator ι))
      (Complex.I • (H : Operator ι)) 0 := by
  change HasDerivAt (fun t : ℝ => exp (t • (Complex.I • (H : Operator ι)))) _ 0
  simpa using hasDerivAt_exp_smul_const (Complex.I • (H : Operator ι)) (0 : ℝ)

/-- MD G017. The two Hermitian generators exponentiate to a one-parameter
gauge group with the stated derivative on each marked matrix. -/
theorem infinitesimal_realization (h : Generators32) :
    ∃ γ : Multiplicative ℝ →* Unit32, ∀ X : Matrix32, HasDerivAt
      (fun t : ℝ => action32 (γ (Multiplicative.ofAdd t)) X) (generatorAction32 h X) 0 := by
  refine ⟨(generatorEvolution h.1).prod (generatorEvolution h.2), ?_⟩
  intro X
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro n
  have he := ChallengeIV.twoSidedRectangularUnitaryPath_entry_hasDerivAt _ _ _ _ X
    (generatorEvolution_deriv h.1) (generatorEvolution_deriv h.2)
    (by change ((generatorEvolution h.1 1 : _) : Operator (Fin 3)) = 1; simp)
    (by change ((generatorEvolution h.2 1 : _) : Operator (Fin 2)) = 1; simp)
    (fun t => ⟨Unitary.star_mul_self_of_mem (generatorEvolution h.2 (.ofAdd t)).property,
        Unitary.mul_star_self_of_mem (generatorEvolution h.2 (.ofAdd t)).property⟩) i n
  simpa only [generatorAction32, action32, MonoidHom.prod_apply, neg_smul, smul_smul, Complex.I_mul_I, neg_mul, one_smul, neg_neg] using he
end
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators

/-- Contract the actual finite window defects on the tangent image. The two
forward transports restore the order removed in forming the plaquette.
Injectivity makes the recovered components unique on that image. -/
theorem intrinsicRicci_from_windowDefects (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k)
    (b ν : Fin 4) :
    intrinsicRicci g k j b ν = ∑ μ : Fin 4,
      Function.invFun (g.tangent k j)
        (act (windowDefect V k j μ ν) (g.tangent k j
          ((g.transport k j ν * g.transport k j μ) *ᵥ Pi.single b 1))) μ := by
  unfold intrinsicRicci
  apply Finset.sum_congr rfl
  intro μ _
  let U := g.transport k j μ
  let W := g.transport k j ν
  have hiU : U⁻¹ * U = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg.step_invertible k j μ))
  have hiW : W⁻¹ * W = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hg.step_invertible k j ν))
  have hprod : (tangentLoop g k j μ ν - 1) * (W * U) = tangentCurvature g k j μ ν := by
    change (U * W * U⁻¹ * W⁻¹ - 1) * (W * U) = U * W - W * U
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc _ W U,
      Matrix.mul_assoc (U * W * U⁻¹) W⁻¹ W, hiW, Matrix.mul_one,
      Matrix.mul_assoc (U * W) U⁻¹ U, hiU, Matrix.mul_one]
  rw [(geometric_common_action V hV g hg k j μ ν _).2,
    Matrix.mulVec_mulVec, hprod, Function.leftInverse_invFun (hg.tangent_injective k j),
    Matrix.mulVec_single_one]
  rfl
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
open scoped Matrix BigOperators ComplexOrder

/-- G028(c). A component identity on every continuation passes to its diagonal
record, every region's unnormalized trace and every event's snapshot. -/
theorem event_component_pushforward (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m))
    (x : EventQuery L) (G T : Word L → EventMatrix) (κ : ℝ)
    (h : ∀ η, G η = κ • T η) (α β : Fin 4) :
    recordObservable L (fun η => (G η α β : ℂ)) =
        (κ : ℂ) • recordObservable L (fun η => (T η α β : ℂ)) ∧
    (∀ M : Set EventPoint, eventNumerator L m R x (fun η => (G η α β : ℂ)) M =
        (κ : ℂ) * eventNumerator L m R x (fun η => (T η α β : ℂ)) M) ∧
    ∀ p : EventPoint, snapshotValue L m R x (fun η => (G η α β : ℂ)) p =
        (κ : ℂ) * snapshotValue L m R x (fun η => (T η α β : ℂ)) p := by
  have hcomponent (η : Word L) : (G η α β : ℂ) = (κ : ℂ) * (T η α β : ℂ) := by
    rw [h η, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hregion (M : Set EventPoint) :
      eventNumerator L m R x (fun η => (G η α β : ℂ)) M =
        (κ : ℂ) * eventNumerator L m R x (fun η => (T η α β : ℂ)) M := by
    classical
    simp only [snapshot_reduction, hcomponent, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro η _
    split_ifs <;> simp [mul_assoc]
  refine ⟨?_, hregion, ?_⟩
  · ext η ξ
    by_cases he : η = ξ <;> simp [recordObservable, he, hcomponent]
  · intro p
    rw [snapshotValue, snapshotValue, hregion, mul_div_assoc]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem stepComparison_unitary (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) :
    IsMatrixUnitary (stepComparison V k j L m μ) := by
  let B := barred (childWindow V k j μ)
  have hB := barred_unitary (childWindow_unitary V hV k j μ)
  have hc : ∀ n, IsMatrixUnitary (copyMap B n) := by
    intro n
    induction n with
    | zero => constructor <;> simp [copyMap]
    | succ n ih =>
      change IsMatrixUnitary (B ⊗ₖ copyMap B n)
      constructor <;> simp only [Matrix.conjTranspose_kronecker,
        ← Matrix.mul_kronecker_mul, show Bᴴ * B = 1 from hB.1,
        show B * Bᴴ = 1 from hB.2, ih.1, ih.2, Matrix.one_kronecker_one]
  change IsMatrixUnitary ((1 : Operator (Word L)) ⊗ₖ copyMap B m)
  constructor <;> simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, (hc m).1, (hc m).2,
    Matrix.one_kronecker_one]

/-- S.V.6(iii)(g)–(h). Select a region in the receiving event coordinates
and pull that projector back through the actual child comparison. The
selected joint density is transported with its full trace weight. Taking
the region to be the singleton origin gives the hop-zero statement. -/
theorem receiving_event_density (V : ParentDirections) (hV : UnitaryDirections V)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4)
    (g : EventRepresentation) (M : Set EventPoint) :
    let U := stepComparison V k j L m μ
    let P := recordLift L m (eventProjection L (g.events (k+1) (j,μ) L) M)
    let Pbefore := adjointAction Uᴴ P
    let Rbefore := Pbefore * selectedIncoming V h ell k j L m μ * Pbefore
    let Rafter := P * jointState V h ell (k+1) (j,μ) L m * P
    Rafter = adjointAction U Rbefore ∧ Rafter.trace = Rbefore.trace := by
  let U : Matrix.unitaryGroup (Word L × Copies SourceIndex m) ℂ :=
    ⟨_, Unitary.mem_iff.mpr (stepComparison_unitary V hV k j L m μ)⟩
  let P := recordLift L m (eventProjection L (g.events (k+1) (j,μ) L) M)
  let R := selectedIncoming V h ell k j L m μ
  dsimp only
  rw [jointState_next]
  exact ⟨PartV6ConditionalEventBalance.selected_update U P R,
    PartV6ConditionalEventBalance.selected_trace U P R⟩
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part10Draft
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- The two columns selected by the temporal Pauli label and the specified spatial label. -/
theorem markedRight_gram (s : Fin 4) (hs : s ≠ 0) : (markedRight s)ᴴ * markedRight s = 1 := by
  let f : Fin 2 → Fin 4 := fun i => if i=0 then 0 else s
  have hf : Function.Injective f := by
    intro i j hh
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have he : markedRight s = pauliCoordinatesᴴ.submatrix id f := by
    ext a i
    simp [markedRight, normalizedPauli, pauliCoordinates, f, Matrix.conjTranspose_apply]
  have hu : pauliCoordinates * pauliCoordinatesᴴ = 1 := by
    rw [pauliCoordinates_source,Matrix.conjTranspose_submatrix,
      ← Matrix.submatrix_mul _ _ _ BoundaryV2.windowIndexEquiv _ BoundaryV2.windowIndexEquiv.bijective,
      Matrix.conjTranspose_conjTranspose,BoundaryV2.windowPauliFrame_unitary.1]
    rfl
  rw [he,Matrix.conjTranspose_submatrix,
    ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
    Matrix.conjTranspose_conjTranspose,hu]
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.one_apply,hf.eq_iff]

abbrev MarkedLinkIndex := Fin 3 ⊕ Fin 2

/-- Include the spatial and marked supports in the two link orientations. -/
def markedLinkColumn (s : Fin 4) : Matrix LinkIndex MarkedLinkIndex ℂ :=
  Matrix.fromBlocks spatialEmbedding 0 0 (markedRight s)

theorem markedLinkColumn_gram (s : Fin 4) (hs : s ≠ 0) :
    (markedLinkColumn s)ᴴ * markedLinkColumn s = 1 := by
  simp [markedLinkColumn,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
    spatialEmbedding_spec.1,markedRight_gram s hs,Matrix.fromBlocks_one]

def markedLinkPair (G : Unit32) : Operator MarkedLinkIndex :=
  Matrix.fromBlocks G.1.val 0 0 G.2.val

theorem markedLinkPair_one : markedLinkPair 1 = 1 := by
  change Matrix.fromBlocks 1 0 0 1 = _
  exact Matrix.fromBlocks_one

theorem markedLinkPair_mul (G H : Unit32) :
    markedLinkPair (G*H) = markedLinkPair G * markedLinkPair H := by
  simp [markedLinkPair,Matrix.fromBlocks_multiply]

theorem markedLinkPair_unitary (G : Unit32) : IsMatrixUnitary (markedLinkPair G) := by
  have hl : IsMatrixUnitary G.1.val := ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩
  have hr : IsMatrixUnitary G.2.val := ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩
  constructor <;>
    simp [markedLinkPair,Matrix.fromBlocks_conjTranspose,Matrix.fromBlocks_multiply,
      hl.1,hl.2,hr.1,hr.2,Matrix.fromBlocks_one]

/-- The original conjugation action on the full algebra of the received 3- and 2-dimensional
supports. Its extension fixes the Hilbert–Schmidt orthogonal complement of that algebra. -/
def markedLinkRepresentation (s : Fin 4) (hs : s ≠ 0) :
    Unit32 →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ where
  toFun G := ⟨RecordLift.lift (PartVSourceInclusion.operatorLift (markedLinkColumn s))
    (barred (markedLinkPair G)), RecordLift.lift_unitary _
      (PartVSourceInclusion.operatorLift_gram _ (markedLinkColumn_gram s hs)) _
      (barred_unitary (markedLinkPair_unitary G))⟩
  map_one' := by
    apply Subtype.ext
    change RecordLift.lift _ (barred (markedLinkPair 1)) = 1
    rw [markedLinkPair_one, ← operatorLift_barred, PartVSourceInclusion.operatorLift_one,RecordLift.lift_one]
  map_mul' G H := by
    apply Subtype.ext
    change RecordLift.lift _ (barred (markedLinkPair (G*H))) = _ * _
    rw [markedLinkPair_mul, ← barred_mul]
    exact (RecordLift.lift_mul _ (PartVSourceInclusion.operatorLift_gram _
      (markedLinkColumn_gram s hs)) _ _).symm

theorem markedLinkRepresentation_on_carrier (s : Fin 4) (hs : s ≠ 0)
    (G : Unit32) (X : Operator MarkedLinkIndex) :
    let C := markedLinkColumn s
    let B := markedLinkPair G
    act (markedLinkRepresentation s hs G).val (C*X*Cᴴ) =
      C * (B*X*Bᴴ) * Cᴴ := by
  let C := markedLinkColumn s
  let B := markedLinkPair G
  let E := PartVSourceInclusion.operatorLift C
  have hc := RecordLift.lift_column E (PartVSourceInclusion.operatorLift_gram C
    (markedLinkColumn_gram s hs)) (barred B)
  have hh := congrArg (fun F : Matrix (LinkIndex × LinkIndex) (MarkedLinkIndex × MarkedLinkIndex) ℂ =>
    F *ᵥ vec X) hc
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec] at hh
  change RecordLift.lift E (barred B) *ᵥ (PartVSourceInclusion.operatorLift C *ᵥ BoundaryV2.vec X) =
    PartVSourceInclusion.operatorLift C *ᵥ (barred B *ᵥ BoundaryV2.vec X) at hh
  rw [← operatorLift_barred B,PartVSourceInclusion.operatorLift_action,
    PartVSourceInclusion.operatorLift_action,PartVSourceInclusion.operatorLift_action] at hh
  rw [operatorLift_barred B] at hh
  ext a b
  exact congrFun hh (a,b)

/-- On the marked upper orientation this is the exact 3-by-2 action in G030. -/
theorem markedLinkRepresentation_matrix_action (s : Fin 4) (hs : s ≠ 0)
    (G : Unit32) (X : Matrix32) :
    act (markedLinkRepresentation s hs G).val (linkUpper (markedMatrix s X)) =
      linkUpper (markedMatrix s (action32 G X)) := by
  simpa [markedLinkColumn,markedLinkPair,markedMatrix,linkUpper,action32,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_conjTranspose] using
    markedLinkRepresentation_on_carrier s hs G (Matrix.fromBlocks 0 X 0 0)

/-- The same action gives the conjugate on the adjoint orientation. -/
theorem markedLinkRepresentation_matrix_adjoint (s : Fin 4) (hs : s ≠ 0)
    (G : Unit32) (X : Matrix32) :
    act (markedLinkRepresentation s hs G).val (linkLower (markedMatrix s X)ᴴ) =
      linkLower (markedMatrix s (action32 G X))ᴴ := by
  simpa [markedLinkColumn,markedLinkPair,markedMatrix,linkLower,action32,Matrix.conjTranspose_mul,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_conjTranspose,Matrix.mul_assoc] using
    markedLinkRepresentation_on_carrier s hs G (Matrix.fromBlocks 0 0 Xᴴ 0)

/-- The common phase of the two original unitary factors is the entire kernel
of the action after extending it to the whole link space. -/
theorem markedLinkRepresentation_kernel (s : Fin 4) (hs : s ≠ 0) (G : Unit32) :
    markedLinkRepresentation s hs G = 1 ↔ ∃ u : unitary ℂ,
      G.1.val = (u : ℂ) • 1 ∧ G.2.val = (u : ℂ) • 1 := by
  let E := PartVSourceInclusion.operatorLift (markedLinkColumn s)
  have hE : Eᴴ*E=1 := PartVSourceInclusion.operatorLift_gram _ (markedLinkColumn_gram s hs)
  constructor
  · intro h
    have he : RecordLift.lift E (barred (markedLinkPair G)) = RecordLift.lift E 1 :=
      (congrArg Subtype.val h).trans (RecordLift.lift_one E).symm
    have hbar := RecordLift.represented_injective E hE (add_right_cancel he)
    obtain ⟨z,hz,hunit⟩ :=
      (BoundaryV2.barredUnitary_eq_one_iff_scalar_phase (markedLinkPair_unitary G)).mp hbar
    refine ⟨⟨z,Unitary.mem_iff_star_mul_self.mpr hunit⟩,?_,?_⟩
    · ext i j
      simpa [markedLinkPair,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply] using
        congrFun (congrFun hz (Sum.inl i)) (Sum.inl j)
    · ext i j
      simpa [markedLinkPair,Matrix.scalar_apply,Matrix.diagonal_apply,Matrix.one_apply] using
        congrFun (congrFun hz (Sum.inr i)) (Sum.inr j)
  · rintro ⟨u,hL,hR⟩
    have hscalar : markedLinkPair G = Matrix.scalar _ (u : ℂ) := by
      ext (i|i) (j|j) <;> simp [markedLinkPair,hL,hR,Matrix.scalar_apply,
        Matrix.diagonal_apply,Matrix.one_apply]
    apply Subtype.ext
    change RecordLift.lift E (barred (markedLinkPair G)) = 1
    rw [hscalar]
    exact (congrArg (RecordLift.lift E) (BoundaryV2.barredUnitary_scalar (ι := MarkedLinkIndex)
      (u : ℂ) (Unitary.coe_star_mul_self u))).trans (RecordLift.lift_one E)

/-- The common closed-record action then has precisely the kernel in G030. -/
theorem markedClosedRecord_kernel (s : Fin 4) (hs : s ≠ 0) (G : Unit32) :
    closedRecordHom (markedLinkRepresentation s hs) G = 1 ↔ ∃ u : unitary ℂ,
      G.1.val = (u : ℂ) • 1 ∧ G.2.val = (u : ℂ) • 1 :=
  (closedRecordHom_kernel _ _).trans (markedLinkRepresentation_kernel s hs G)

private theorem markedLinkRepresentation_formula (s : Fin 4) (hs : s ≠ 0) (G : Unit32) :
    let C := markedLinkColumn s
    (markedLinkRepresentation s hs G).val =
      barred (C * markedLinkPair G * Cᴴ) + (1 - barred (C * Cᴴ)) := by
  let C := markedLinkColumn s
  change PartVSourceInclusion.operatorLift C * barred (markedLinkPair G) *
      (PartVSourceInclusion.operatorLift C)ᴴ +
      (1-PartVSourceInclusion.operatorLift C * (PartVSourceInclusion.operatorLift C)ᴴ) = _
  rw [← PartVSourceInclusion.operatorLift_star, ← operatorLift_barred (markedLinkPair G),
    ← PartVSourceInclusion.operatorLift_mul, ← PartVSourceInclusion.operatorLift_mul,
    ← PartVSourceInclusion.operatorLift_mul, operatorLift_barred, operatorLift_barred]

/-- Adjunction commutes with the action even on an arbitrary linking operator. -/
theorem markedLinkRepresentation_adjunction (s : Fin 4) (hs : s ≠ 0) (G : Unit32)
    (X : LinkOperator) :
    act (markedLinkRepresentation s hs G).val Xᴴ =
      (act (markedLinkRepresentation s hs G).val X)ᴴ := by
  have hadd (A B : LinkAction) (Y : LinkOperator) : act (A+B) Y = act A Y + act B Y := by
    ext i j
    simp [act,Matrix.add_mulVec]
  have hsub (A B : LinkAction) (Y : LinkOperator) : act (A-B) Y = act A Y - act B Y := by
    ext i j
    simp [act,Matrix.sub_mulVec]
  have hbar (P Y : LinkOperator) : act (barred P) Y = P*Y*Pᴴ :=
    BoundaryV2.barredUnitary_apply P Y
  rw [markedLinkRepresentation_formula]
  simp only [hadd,hsub,hbar,act_one,Matrix.conjTranspose_add,Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- The phase has weight +1 on the marked upper carrier. -/
theorem markedLinkRepresentation_upper_phase (s : Fin 4) (hs : s ≠ 0) (u : unitary ℂ)
    (X : Matrix32) :
    act (markedLinkRepresentation s hs (relativeElement u)).val (linkUpper (markedMatrix s X)) =
      linkUpper ((u : ℂ) • markedMatrix s X) := by
  rw [markedLinkRepresentation_matrix_action]
  simp [markedMatrix,action32,relativeElement,scalarPhaseUnitary,Matrix.smul_mul,Matrix.mul_smul]

/-- In the adjoint orientation it has weight −1. -/
theorem markedLinkRepresentation_lower_phase (s : Fin 4) (hs : s ≠ 0) (u : unitary ℂ)
    (X : Matrix32) :
    act (markedLinkRepresentation s hs (relativeElement u)).val (linkLower (markedMatrix s X)ᴴ) =
      linkLower (((u⁻¹ : unitary ℂ) : ℂ) • (markedMatrix s X)ᴴ) := by
  rw [markedLinkRepresentation_matrix_adjoint]
  simp [markedMatrix,action32,relativeElement,scalarPhaseUnitary,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.conjTranspose_smul,← Unitary.star_eq_inv]

private theorem incomingRecordAction_cancel (P : WindowOperator) (hP : IsMatrixUnitary P)
    (A : LinkAction) : incomingRecordAction P (incomingRecordAction Pᴴ A) = A := by
  let B : LinkAction := barred (Matrix.fromBlocks P 0 0 P)
  have hu : IsMatrixUnitary B := linkBasis_unitary P hP
  have hstar : barred (Matrix.fromBlocks Pᴴ 0 0 Pᴴ) = Bᴴ := by
    rw [show B = barred (Matrix.fromBlocks P 0 0 P) from rfl, barred_adjoint]
    simp [Matrix.fromBlocks_conjTranspose]
  change Bᴴ * ((barred (Matrix.fromBlocks Pᴴ 0 0 Pᴴ))ᴴ * A *
    ((barred (Matrix.fromBlocks Pᴴ 0 0 Pᴴ))ᴴ)ᴴ) * (Bᴴ)ᴴ = A
  rw [hstar,Matrix.conjTranspose_conjTranspose]
  rw [← Matrix.mul_assoc Bᴴ (B*A) Bᴴ, ← Matrix.mul_assoc Bᴴ B A, hu.1, Matrix.one_mul,
    Matrix.mul_assoc A Bᴴ B, hu.1, Matrix.mul_one]

private theorem incomingRecordAction_unit (P : WindowOperator) (hP : IsMatrixUnitary P) :
    incomingRecordAction P 1 = 1 := by
  simpa only [incomingRecordAction,adjointAction,Matrix.mul_one,Matrix.conjTranspose_conjTranspose]
    using (linkBasis_unitary P hP).1

/-- Coordinates of a marked action at a chosen receiving parent in the common record. -/
def markedRecordingSource (s : Fin 4) (hs : s ≠ 0) (P : WindowOperator)
    (hP : IsMatrixUnitary P) : Unit32 →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ :=
  frameRecordHom Pᴴ (BoundaryV2.isMatrixUnitary_adjoint hP) (markedLinkRepresentation s hs)

theorem markedRecordingSource_at_parent (s : Fin 4) (hs : s ≠ 0) (P : WindowOperator)
    (hP : IsMatrixUnitary P) (G : Unit32) :
    frameRecordHom P hP (markedRecordingSource s hs P hP) G = markedLinkRepresentation s hs G := by
  apply Subtype.ext
  exact incomingRecordAction_cancel P hP _

/-- Changing the chosen receiving frame preserves the scalar kernel of the single closed action. -/
theorem markedRecordingSource_closed_kernel (s : Fin 4) (hs : s ≠ 0) (P : WindowOperator)
    (hP : IsMatrixUnitary P) (G : Unit32) :
    closedRecordHom (markedRecordingSource s hs P hP) G = 1 ↔ ∃ u : unitary ℂ,
      G.1.val = (u : ℂ) • 1 ∧ G.2.val = (u : ℂ) • 1 := by
  rw [closedRecordHom_kernel, ← markedLinkRepresentation_kernel s hs G]
  constructor
  · intro h
    apply Subtype.ext
    have hh := incomingRecordAction_cancel P hP (markedLinkRepresentation s hs G).val
    change incomingRecordAction P (markedRecordingSource s hs P hP G).val = _ at hh
    rw [h,Submonoid.coe_one,incomingRecordAction_unit P hP] at hh
    exact hh.symm
  · intro h
    apply Subtype.ext
    change incomingRecordAction Pᴴ (markedLinkRepresentation s hs G).val = 1
    rw [h,Submonoid.coe_one,incomingRecordAction_unit _ (BoundaryV2.isMatrixUnitary_adjoint hP)]

/-- The same closed operator records all the parent actions; at the named
receiving parent its action on the exact marked block is the G017 action. -/
theorem marked_recording_at_occurrence (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (s : Fin 4) (hs : s ≠ 0) :
    let ρ := markedRecordingSource s hs (V k j) (hV k j)
    (∀ h (l : Word h) (G : Unit32),
      (closedRecordHom ρ G).val * linkRecordInclusion (V h l) =
      linkRecordInclusion (V h l) * (frameRecordHom (V h l) (hV h l) ρ G).val) ∧
    (∀ (G : Unit32) (X : Matrix32),
      act (frameRecordHom (V k j) (hV k j) ρ G).val (linkUpper (markedMatrix s X)) =
        linkUpper (markedMatrix s (action32 G X))) := by
  refine ⟨fun h l G => common_recording _ V hV h l G,?_⟩
  intro G X
  rw [markedRecordingSource_at_parent]
  exact markedLinkRepresentation_matrix_action s hs G X
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.Part9Draft
open Part8Draft
open scoped BigOperators Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In the current coordinates the first displacement is a coordinate vector.
Subsequent displacements are expressed back in that frame by the inverse
of the selected real transport. -/
def rootedEventPosition (T : (k : ℕ) → Word k → Fin 4 → EventMatrix) :
    (n k : ℕ) → Word k → EventQuery n
  | 0, _, _, _ => 0
  | n+1, k, j, η =>
    let (μ, ξ) := splitFirst n η
    Pi.single μ 1 + (T k j μ)⁻¹ *ᵥ rootedEventPosition T n (k+1) (j,μ) ξ

private theorem rootedEventPosition_first (T : (k : ℕ) → Word k → Fin 4 → EventMatrix)
    (k : ℕ) (j : Word k) (n : ℕ) (μ : Fin 4) (η : Word n) :
    rootedEventPosition T (n+1) k j (firstWord n μ η) =
      Pi.single μ 1 + (T k j μ)⁻¹ *ᵥ rootedEventPosition T n (k+1) (j,μ) η := by
  simp only [rootedEventPosition, splitFirst_firstWord]

private theorem rootedEventPosition_one (T : (k : ℕ) → Word k → Fin 4 → EventMatrix)
    (k : ℕ) (j : Word k) (μ : Fin 4) :
    rootedEventPosition T 1 k j ((), μ) = Pi.single μ 1 := by
  change Pi.single μ 1 + (T k j μ)⁻¹ *ᵥ 0 = _
  simp

def rootedRepresentation (T : (k : ℕ) → Word k → Fin 4 → EventMatrix)
    (ι : (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator) : EventRepresentation :=
  ⟨fun k j n => rootedEventPosition T n k j, ι, T⟩

theorem rooted_basis_origin (T : (k : ℕ) → Word k → Fin 4 → EventMatrix)
    (ι : (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator) (k : ℕ) (j : Word k) :
    eventBasis (rootedRepresentation T ι) k j 0 () = 1 := by
  ext α μ
  change rootedEventPosition T 1 k j ((),μ) α - 0 = _
  rw [rootedEventPosition_one]
  simp [Pi.single_apply, Matrix.one_apply]

theorem rooted_basis_first (T : (k : ℕ) → Word k → Fin 4 → EventMatrix)
    (ι : (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator) (k : ℕ) (j : Word k)
    (n : ℕ) (μ : Fin 4) (η : Word n) :
    eventBasis (rootedRepresentation T ι) k j (n+1) (firstWord n μ η) =
      (T k j μ)⁻¹ * eventBasis (rootedRepresentation T ι) (k+1) (j,μ) n η := by
  ext α ν
  change rootedEventPosition T (n+2) k j (firstWord n μ η,ν) α -
    rootedEventPosition T (n+1) k j (firstWord n μ η) α = _
  rw [← firstWord_succ, rootedEventPosition_first, rootedEventPosition_first]
  simp only [Pi.add_apply, add_sub_add_left_eq_sub, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, eventBasis, rootedRepresentation, mul_sub, Finset.sum_sub_distrib]

/-- Invertible transports give four independent displacement columns at every
continuation, by transport of the receiving frame's own four columns. -/
theorem rooted_basis_invertible (T : (k : ℕ) → Word k → Fin 4 → EventMatrix)
    (hT : ∀ k j μ, (T k j μ).det ≠ 0)
    (ι : (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator)
    (n k : ℕ) (j : Word k) (η : Word n) :
    (eventBasis (rootedRepresentation T ι) k j n η).det ≠ 0 := by
  induction n generalizing k with
  | zero => cases η; simp [rooted_basis_origin]
  | succ n ih =>
    rw [← firstWord_splitFirst n η, rooted_basis_first, Matrix.det_mul, Matrix.det_nonsing_inv]
    rw [Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero (hT _ _ _)) (ih _ _ _)

theorem rooted_coordinate_advance (T : (k : ℕ) → Word k → Fin 4 → EventMatrix)
    (hT : ∀ k j μ, (T k j μ).det ≠ 0)
    (ι : (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator) (k : ℕ) (j : Word k)
    (n : ℕ) (μ α : Fin 4) :
    let g := rootedRepresentation T ι
    coordinateObservable n (g.events (k+1) (j,μ) n) α =
      advanceEventObservable g k j n μ
        (fun β => coordinateObservable (n+1) (g.events k j (n+1)) β) α := by
  dsimp only
  ext η ξ
  by_cases he : η = ξ
  · subst ξ
    have ht := congrFun (show T k j μ *ᵥ ((T k j μ)⁻¹ *ᵥ rootedEventPosition T n (k+1) (j,μ) η) =
      rootedEventPosition T n (k+1) (j,μ) η by
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hT k j μ)),
          Matrix.one_mulVec]) α
    simp only [advanceEventObservable, coordinateObservable, rootedRepresentation,
      Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply,
      Matrix.submatrix_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      rootedEventPosition_first, rootedEventPosition_one, Pi.add_apply,
      Complex.ofReal_add, add_sub_cancel_left]
    exact_mod_cast ht.symm
  · have hf : firstWord n μ η ≠ firstWord n μ ξ := fun h =>
      he (by simpa only [splitFirst_firstWord, Prod.mk.injEq, true_and] using congrArg (splitFirst n) h)
    simp [advanceEventObservable, coordinateObservable,
      Matrix.diagonal_apply_ne _ hf, he]

/-- In rooted Pauli coordinates a Lorentz change of frame preserves the
Minkowski form on every continuation, including coincident event positions. -/
theorem rooted_metric (T : (k : ℕ) → Word k → Fin 4 → EventMatrix)
    (hT : ∀ k j μ, (T k j μ).det ≠ 0)
    (hM : ∀ k j μ, (T k j μ)ᵀ * minkowskiForm * T k j μ = minkowskiForm)
    (ι : (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator)
    (n k : ℕ) (j : Word k) (η : Word n) :
    leafMetric (rootedRepresentation T ι) k j n η = minkowskiForm := by
  induction n generalizing k with
  | zero => cases η; simp [leafMetric, rooted_basis_origin]
  | succ n ih =>
    set μ := (splitFirst n η).1
    set ξ := (splitFirst n η).2
    have he : firstWord n μ ξ = η := firstWord_splitFirst n η
    rw [← he, leafMetric, rooted_basis_first, Matrix.mul_inv_rev,
      Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hT k j μ)),
      Matrix.transpose_mul]
    let B := (eventBasis (rootedRepresentation T ι) (k+1) (j,μ) n ξ)⁻¹
    change ((T k j μ)ᵀ * Bᵀ) * minkowskiForm * (B * T k j μ) = _
    calc
      _ = (T k j μ)ᵀ * (Bᵀ * minkowskiForm * B) * T k j μ := by
        simp only [Matrix.mul_assoc]
      _ = minkowskiForm := by rw [show Bᵀ * minkowskiForm * B = minkowskiForm from ih _ _ _, hM]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Matrix BigOperators

private abbrev FourArray := Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ
private def sumComponents (F : FourArray) := ∑ i, ∑ j, ∑ k, ∑ l, F i j k l
private theorem sumComponents_pair (F : FourArray) :
    sumComponents (fun a b c d => F c d a b) = sumComponents F := by
  unfold sumComponents
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  conv_lhs =>
    enter [2, a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem sumComponents_cycle (F : FourArray) :
    sumComponents (fun i j k l => F i k l j) = sumComponents F := by
  unfold sumComponents
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_comm]

private def pullComponents (B : EventMatrix) (R : FourArray) (a b c d : Fin 4) :=
  sumComponents fun i j k l => (B i a * B j b * B k c * B l d) * R i j k l

private theorem pull_cycle (B : EventMatrix) (R : FourArray) (a b c d : Fin 4) :
    pullComponents B R a c d b =
      pullComponents B (fun i j k l => R i k l j) a b c d := by
  unfold pullComponents
  rw [← sumComponents_cycle (fun i j k l => (B i a * B j c * B k d * B l b) * R i j k l)]
  congr 1
  funext i j k l
  ring

private theorem pull_symmetries (B : EventMatrix) (R : FourArray) (h : RiemannSymmetries R) :
    RiemannSymmetries (pullComponents B R) := by
  obtain ⟨h12,h34,hpair,hcyc⟩ := h
  constructor
  · intro a b c d
    unfold pullComponents sumComponents
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro j _
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _
    rw [h12 i j k l]; ring
  constructor
  · intro a b c d
    unfold pullComponents sumComponents
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    apply Finset.sum_congr rfl; intro k _
    rw [h34 i j k l]; ring
  constructor
  · intro a b c d
    unfold pullComponents
    rw [← sumComponents_pair (fun i j k l => (B i a * B j b * B k c * B l d) * R i j k l)]
    congr 1
    funext i j k l
    rw [hpair]; ring
  · intro a b c d
    rw [pull_cycle B R a b c d, pull_cycle B R a c d b,
      pull_cycle B (fun i j k l => R i k l j) a b c d]
    unfold pullComponents sumComponents
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero; intro i _
    apply Finset.sum_eq_zero; intro j _
    apply Finset.sum_eq_zero; intro k _
    apply Finset.sum_eq_zero; intro l _
    simp only [← mul_add, hcyc, mul_zero]

/-- Lowered curvature on the four ordered directions at the represented frame. -/
def intrinsicLoweredRiemann (g : EventRepresentation) (k : ℕ) (j : Word k)
    (a b μ ν : Fin 4) : ℝ := minkowskiForm a a * tangentCurvature g k j μ ν a b

private theorem lowered_change_of_basis (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (hne : (eventBasis g k j L η).det ≠ 0) (α β γ δ : Fin 4) :
    loweredRiemann g k j L η α β γ δ = pullComponents (eventBasis g k j L η)⁻¹
      (intrinsicLoweredRiemann g (k+L) (appendWord j L η)) α β γ δ := by
  let E := eventBasis g k j L η
  let B := E⁻¹
  let D := leafMetric g k j L η
  let R := tangentCurvature g (k+L) (appendWord j L η)
  have cancel : D * E = Bᵀ * minkowskiForm := by
    change (Bᵀ * minkowskiForm * B) * E = _
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul E (isUnit_iff_ne_zero.mpr hne), Matrix.mul_one]
  have entry (a : Fin 4) : (∑ u, D α u * E u a) = B a α * minkowskiForm a a := by
    have hc := congrArg (fun X : EventMatrix => X α a) cancel
    calc
      _ = (D * E) α a := rfl
      _ = (Bᵀ * minkowskiForm) α a := hc
      _ = _ := by simp [minkowskiForm, Matrix.mul_diagonal]
  change (∑ u, D α u * (∑ μ, ∑ ν, ∑ a, ∑ b,
    E u a * R μ ν a b * B b β * B μ γ * B ν δ)) = _
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2, μ]
    rw [Finset.sum_comm]
    enter [2, ν]
    rw [Finset.sum_comm]
    enter [2, a]
    rw [Finset.sum_comm]
  unfold pullComponents
  rw [← sumComponents_pair (fun a b μ ν =>
    (B a α * B b β * B μ γ * B ν δ) *
    intrinsicLoweredRiemann g (k+L) (appendWord j L η) a b μ ν)]
  unfold sumComponents
  apply Finset.sum_congr rfl; intro μ _
  apply Finset.sum_congr rfl; intro ν _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  have hf : ∀ u, D α u * (E u a * R μ ν a b * B b β * B μ γ * B ν δ) =
    (D α u * E u a) * (R μ ν a b * B b β * B μ γ * B ν δ) := by intro u; ring
  simp only [hf, ← Finset.sum_mul, entry, intrinsicLoweredRiemann, R]
  ring

theorem leaf_riemann_symmetries_of_intrinsic (g : EventRepresentation) (k : ℕ) (j : Word k)
    (L : ℕ) (η : Word L) (hne : (eventBasis g k j L η).det ≠ 0)
    (hs : RiemannSymmetries (intrinsicLoweredRiemann g (k+L) (appendWord j L η))) :
    RiemannSymmetries (loweredRiemann g k j L η) := by
  have h := funext fun a => funext fun b => funext fun c => funext fun d =>
    lowered_change_of_basis g k j L η hne a b c d
  rw [h]
  exact pull_symmetries _ _ hs
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false

/-- For a fixed parent, the two actual orderings of two successive steps
give the same window plaquette as the commutator at that parent. -/
theorem constant_parent_successive_loop (P : WindowOperator) (k : ℕ) (j : Word k)
    (μ ν : Fin 4) :
    successiveWindowLoop (fun _ _ => P) k j μ ν = windowPlaquette (fun _ _ => P) k j μ ν := by
  simp only [successiveWindowLoop, pathComparison, childWindow, windowPlaquette,
    plaquette, Matrix.mul_one, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- The loop equation follows from the four single-step actions and their
invertibility for the same parent; no loop hypothesis is required. -/
theorem constant_parent_loop_action (P : WindowOperator) (hP : IsMatrixUnitary P)
    (g : EventRepresentation) (k : ℕ) (j : Word k)
    (step : ∀ μ v, act (barred (childWindow (fun _ _ => P) k j μ)) (g.tangent k j v) =
      g.tangent k j (g.transport k j μ *ᵥ v))
    (inv : ∀ μ, (g.transport k j μ).det ≠ 0) (μ ν : Fin 4) (v : EventPoint) :
    act (barred (successiveWindowLoop (fun _ _ => P) k j μ ν)) (g.tangent k j v) =
      g.tangent k j (tangentLoop g k j μ ν *ᵥ v) := by
  have undo (a : Fin 4) (x : EventPoint) :
      act (barred (childWindow (fun _ _ => P) k j a))ᴴ (g.tangent k j x) =
        g.tangent k j ((g.transport k j a)⁻¹ *ᵥ x) := by
    have hu := barred_unitary (childWindow_unitary (fun _ _ => P) (fun _ _ => hP) k j a)
    have h := congrArg (act (barred (childWindow (fun _ _ => P) k j a))ᴴ)
      (step a ((g.transport k j a)⁻¹ *ᵥ x))
    rw [← act_mul, hu.1, act_one, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (inv a)), Matrix.one_mulVec] at h
    exact h.symm
  simp only [constant_parent_successive_loop, windowPlaquette, barred_plaquette,
    act_mul, undo, step, tangentLoop, ← Matrix.mulVec_mulVec]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part10Draft
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def upperSmall : MarkedLinkIndex × MarkedLinkIndex → ℂ
  | (.inl _,.inr _) => 1 | _ => 0

def lowerSmall : MarkedLinkIndex × MarkedLinkIndex → ℂ
  | (.inr _,.inl _) => 1 | _ => 0

private theorem phaseCarrier (u : unitary ℂ) :
    barred (markedLinkPair (relativeElement u)) =
      1 + ((u : ℂ)-1) • Matrix.diagonal upperSmall +
        (star (u : ℂ)-1) • Matrix.diagonal lowerSmall := by
  ext ⟨i,j⟩ ⟨a,b⟩
  have hnorm := Unitary.coe_mul_star_self u
  cases i <;> cases j <;> cases a <;> cases b <;>
    simp [barred,twoSided,markedLinkPair,relativeElement,scalarPhaseUnitary,
      Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,upperSmall,lowerSmall,
      Matrix.one_apply,Matrix.diagonal_apply,Prod.mk.injEq] <;>
    split_ifs <;> simp_all

def markedCharge (s : Fin 4) : LinkAction := RecordLift.represented
  (PartVSourceInclusion.operatorLift (markedLinkColumn s))
  (Matrix.diagonal upperSmall - Matrix.diagonal lowerSmall)

private theorem add_sub_cancel_smalls {A : Type} [AddCommGroup A] (x a b : A) [One A] :
    (x+a+b)+(1-x) = 1+a+b := by abel

theorem markedRelative_formula (s : Fin 4) (hs : s ≠ 0) (u : unitary ℂ) :
    let E := PartVSourceInclusion.operatorLift (markedLinkColumn s)
    (markedLinkRepresentation s hs (relativeElement u)).val =
      1 + ((u:ℂ)-1) • RecordLift.represented E (Matrix.diagonal upperSmall) +
          (star (u:ℂ)-1) • RecordLift.represented E (Matrix.diagonal lowerSmall) := by
  intro E
  change RecordLift.lift E (barred (markedLinkPair (relativeElement u))) = _
  rw [phaseCarrier]
  simp only [RecordLift.lift,RecordLift.represented,RecordLift.complement,
    Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  exact add_sub_cancel_smalls _ _ _

theorem markedCharge_hermitian (s : Fin 4) : (markedCharge s).IsHermitian := by
  let E := PartVSourceInclusion.operatorLift (markedLinkColumn s)
  change (E * (Matrix.diagonal upperSmall - Matrix.diagonal lowerSmall) * Eᴴ)ᴴ = _
  have hupper : (Matrix.diagonal upperSmall)ᴴ = Matrix.diagonal upperSmall := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext ⟨i,j⟩
    cases i <;> cases j <;> simp [upperSmall]
  have hlower : (Matrix.diagonal lowerSmall)ᴴ = Matrix.diagonal lowerSmall := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext ⟨i,j⟩
    cases i <;> cases j <;> simp [lowerSmall]
  change (E * (Matrix.diagonal upperSmall - Matrix.diagonal lowerSmall) * Eᴴ)ᴴ =
    E * (Matrix.diagonal upperSmall - Matrix.diagonal lowerSmall) * Eᴴ
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_sub,Matrix.conjTranspose_conjTranspose,
    hupper,hlower,Matrix.mul_assoc]

theorem markedCharge_generator (s : Fin 4) (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => (markedLinkRepresentation s hs (relativeElement (phase t))).val)
      (Complex.I • markedCharge s) 0 := by
  let E := PartVSourceInclusion.operatorLift (markedLinkColumn s)
  let A := RecordLift.represented E (Matrix.diagonal upperSmall)
  let B := RecordLift.represented E (Matrix.diagonal lowerSmall)
  have hphase : HasDerivAt (fun t : ℝ => (phase t : ℂ)) Complex.I 0 := by
    have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    simpa [phase] using (hr.mul_const Complex.I).cexp
  have hstar : HasDerivAt (fun t : ℝ => star (phase t : ℂ)) (-Complex.I) 0 := by
    have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    simpa [phase, Complex.star_def, ← Complex.exp_conj] using (hr.mul_const (-Complex.I)).cexp
  have hform (t : ℝ) : (markedLinkRepresentation s hs (relativeElement (phase t))).val =
      1 + ((phase t:ℂ)-1) • A + (star (phase t:ℂ)-1) • B := markedRelative_formula _ _ _
  simp_rw [hform]
  have heq : markedCharge s = A-B := by simp only [markedCharge,A,B,E,RecordLift.represented,Matrix.mul_sub,Matrix.sub_mul]
  rw [heq,smul_sub]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  change HasDerivAt (fun t : ℝ => (1:LinkAction) i j +
    ((phase t:ℂ)-1) * A i j + (star (phase t:ℂ)-1) * B i j)
    (Complex.I * A i j - Complex.I * B i j) 0
  simpa only [Pi.add_def, zero_add, neg_mul, sub_eq_add_neg] using!
    ((hasDerivAt_const (0:ℝ) ((1:LinkAction) i j)).add
    ((hphase.sub_const 1).mul_const (A i j))).add ((hstar.sub_const 1).mul_const (B i j))
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.Part9Draft
open Part8Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false

/-- A constant parent realizes every grade of the challenge geometry when its four
window actions represent the specified Lorentz transports, and their intrinsic
curvature has the algebraic Riemann symmetries. The continuation coordinates,
joint metric on a fiber and successive-step loop are constructed from these inputs. -/
theorem geometry_of_single_parent (P : WindowOperator) (hP : IsMatrixUnitary P)
    (T : Fin 4 → EventMatrix) (F : EventPoint →ₗ[ℝ] WindowOperator)
    (hF : Function.Injective F) (ht : F ![1,0,0,0] = pauliLine 0)
    (hi : ∀ μ, (T μ).det ≠ 0)
    (hM : ∀ μ, (T μ)ᵀ * minkowskiForm * T μ = minkowskiForm)
    (hs : ∀ μ v, act (barred (childWindow (fun _ _ => P) 0 () μ)) (F v) = F (T μ *ᵥ v))
    (hr : RiemannSymmetries (fun α β μ ν => ∑ a, minkowskiForm α a *
      (T μ * T ν - T ν * T μ) a β)) :
    RealizesGeometry (fun _ _ => P) (rootedRepresentation (fun _ _ => T) (fun _ _ => F)) := by
  let g := rootedRepresentation (fun _ _ => T) (fun _ _ => F)
  have hB : ∀ k j n η, (eventBasis g k j n η).det ≠ 0 := fun k j n η =>
    rooted_basis_invertible _ (fun _ _ => hi) _ n k j η
  refine ⟨fun _ _ => rfl, ?_, hB, fun _ _ => hF, fun _ _ => ht,
    fun _ _ => hs, fun _ _ => hi, fun _ _ => hM, ?_, ?_, ?_⟩
  · intro k j n μ α
    exact rooted_coordinate_advance _ (fun _ _ => hi) _ k j n μ α
  · intro k j μ ν v
    exact constant_parent_loop_action P hP g k j hs hi μ ν v
  · intro k j n η ξ _
    exact (rooted_metric _ (fun _ _ => hi) (fun _ _ => hM) _ n k j η).trans
      (rooted_metric _ (fun _ _ => hi) (fun _ _ => hM) _ n k j ξ).symm
  · intro k j n η
    apply leaf_riemann_symmetries_of_intrinsic g k j n η (hB k j n η)
    convert hr using 1
    funext α β μ ν
    simp [intrinsicLoweredRiemann, tangentCurvature, minkowskiForm,
      Matrix.diagonal_apply, ite_mul, g, rootedRepresentation]
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft.SwapGeometry
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

def rationalPhase : unitary ℂ :=
  ⟨(3 + 4 * Complex.I) / 5, by
    constructor <;> apply Complex.ext <;>
      norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]⟩

private def rationalSwapPauli : BoundaryV2.BoundaryMatrix :=
  !![1,0,0,0; 0,0,1,0; 0,(rationalPhase : ℂ),0,0; 0,0,0,1]

def swapChild (μ : Fin 4) : BoundaryV2.BoundaryMatrix :=
  BoundaryV2.stationaryPauliFourWindow (BoundaryV2.spatialSwapParent rationalPhase) μ

private theorem swapChild_formula (μ : Fin 4) : swapChild μ =
    BoundaryV2.adjointAction (BoundaryV2.leftPauliInPauliBasis μ) rationalSwapPauli := by
  rw [← BoundaryV2.boundaryWindowBranch_inPauliBasis]
  change BoundaryV2.adjointAction BoundaryV2.windowPauliFrameᴴ
    (BoundaryV2.adjointAction (BoundaryV2.boundaryWindowBranch μ)
      (BoundaryV2.adjointAction BoundaryV2.windowPauliFrame rationalSwapPauli)) = _
  rw [BoundaryV2.adjointAction_comp, BoundaryV2.adjointAction_comp]
  simp only [BoundaryV2.boundaryInPauliCoordinates, BoundaryV2.adjointAction,
    Matrix.conjTranspose_conjTranspose]

private def twoChildren (q : Fin 2) : BoundaryV2.BoundaryMatrix :=
  ![!![0,0,0,-Complex.I; 0,1,0,0; 0,0,1,0; Complex.I * (rationalPhase : ℂ),0,0,0],
    !![0,0,0,Complex.I * (rationalPhase : ℂ); 0,1,0,0; 0,0,1,0; -Complex.I,0,0,0]] q

private theorem twoChildren_eq (q : Fin 2) : swapChild (![1,2] q) = twoChildren q := by
  rw [swapChild_formula]
  ext a b
  fin_cases q <;> fin_cases a <;> fin_cases b <;>
    norm_num [twoChildren, BoundaryV2.adjointAction, BoundaryV2.leftPauliInPauliBasis,
      rationalSwapPauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
  ring

def tangentX : BoundaryV2.BoundaryMatrix := !![0,0,0,1; 0,0,0,0; 0,0,0,0; 1,0,0,0]
def tangentY : BoundaryV2.BoundaryMatrix :=
  !![0,0,0,-Complex.I; 0,0,0,0; 0,0,0,0; Complex.I,0,0,0]

def transport : Fin 4 → EventMatrix := ![1,
  !![5/3,0,0,-4/3; 0,-3/5,-4/5,0; 0,-4/5,3/5,0; 4/3,0,0,-5/3],
  !![5/3,0,0,-4/3; 0,-3/5,4/5,0; 0,4/5,3/5,0; 4/3,0,0,-5/3], 1]

theorem transport_lorentz (μ : Fin 4) :
    (transport μ)ᵀ * minkowskiForm * transport μ = minkowskiForm := by
  ext a b
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    norm_num [transport, minkowskiForm, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply]

def tangentPauli (a : Fin 4) : BoundaryV2.BoundaryMatrix :=
  ![Matrix.diagonal ![1,0,0,0], tangentX, tangentY, Matrix.diagonal ![-5/4,0,0,3/4]] a

private def fourChildren : Fin 4 → BoundaryV2.BoundaryMatrix :=
  ![rationalSwapPauli,twoChildren 0,twoChildren 1,
    !![1,0,0,0; 0,0,-(rationalPhase : ℂ),0; 0,-1,0,0; 0,0,0,1]]

private theorem swapChild_all (μ : Fin 4) : swapChild μ = fourChildren μ := by
  fin_cases μ
  · rw [swapChild_formula]
    simp [BoundaryV2.leftPauliInPauliBasis,BoundaryV2.adjointAction,fourChildren]
  · exact twoChildren_eq 0
  · exact twoChildren_eq 1
  · rw [swapChild_formula]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [fourChildren, BoundaryV2.adjointAction, BoundaryV2.leftPauliInPauliBasis,
        rationalSwapPauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
    ring_nf
    norm_num [Complex.I_sq]

/-- Verification on every vector of the four-element real basis, with the
same Pauli child and the same real transport for each coordinate. -/
theorem swap_transport_basis (μ a : Fin 4) :
    BoundaryV2.adjointAction (swapChild μ) (tangentPauli a) =
    ∑ b : Fin 4, (transport μ b a : ℂ) • tangentPauli b := by
  rw [swapChild_all]
  have hs3 : (starRingEnd ℂ) 3 = 3 := by change star (3 : ℂ) = 3; simp
  have hs4 : (starRingEnd ℂ) 4 = 4 := by change star (4 : ℂ) = 4; simp
  have hs5 : (starRingEnd ℂ) 5 = 5 := by change star (5 : ℂ) = 5; simp
  ext i j
  fin_cases μ <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [fourChildren,twoChildren,tangentPauli,tangentX,tangentY,transport,
      rationalSwapPauli,rationalPhase, BoundaryV2.adjointAction, Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.diagonal_apply,Fin.sum_univ_four,
      Matrix.vecMul, dotProduct, Complex.star_def, hs3, hs4, hs5] <;>
    apply Complex.ext <;>
    norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.div_ofNat_re,Complex.div_ofNat_im]
end
end PalomarChallenge.Part9Draft.SwapGeometry
namespace PalomarChallenge.Part9Draft.SwapGeometry
open Part8Draft GaugeStatements
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def parent : ParentDirections := fun _ _ =>
  windowBoundaryCoordinates.symm (BoundaryV2.spatialSwapParent rationalPhase)

theorem parent_unitary : UnitaryDirections parent := by
  intro k j
  constructor
  · apply windowBoundaryCoordinates.injective
    change windowBoundaryCoordinates ((parent k j)ᴴ * parent k j) = windowBoundaryCoordinates 1
    simpa only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, map_one,
      parent, StarAlgEquiv.apply_symm_apply] using (BoundaryV2.spatialSwapParent_unitary rationalPhase).1
  · apply windowBoundaryCoordinates.injective
    change windowBoundaryCoordinates (parent k j * (parent k j)ᴴ) = windowBoundaryCoordinates 1
    simpa only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, map_one,
      parent, StarAlgEquiv.apply_symm_apply] using (BoundaryV2.spatialSwapParent_unitary rationalPhase).2

def tangentInPauli : EventPoint →ₗ[ℝ] BoundaryV2.BoundaryMatrix where
  toFun x := ∑ a, (x a : ℝ) • tangentPauli a
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

def tangent : EventPoint →ₗ[ℝ] WindowOperator :=
  (markedPauliCoordinates.symm.toAlgEquiv.toLinearMap.restrictScalars ℝ).comp tangentInPauli

private theorem tangentInPauli_injective : Function.Injective tangentInPauli := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h00 := congrArg (fun X : BoundaryV2.BoundaryMatrix => (X 0 0).re) hx
  have h33 := congrArg (fun X : BoundaryV2.BoundaryMatrix => (X 3 3).re) hx
  have h03r := congrArg (fun X : BoundaryV2.BoundaryMatrix => (X 0 3).re) hx
  have h03i := congrArg (fun X : BoundaryV2.BoundaryMatrix => (X 0 3).im) hx
  simp only [tangentInPauli, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im,
    add_zero, Complex.add_re, Complex.add_im] at h00 h33 h03r h03i
  change x 0 * 1 + x 1 * 0 + x 2 * 0 + x 3 * (-(5:ℂ)/4).re = 0 at h00
  change x 0 * 0 + x 1 * 0 + x 2 * 0 + x 3 * ((3:ℂ)/4).re = 0 at h33
  change x 0 * 0 + x 1 * 1 + x 2 * (-Complex.I).re + x 3 * 0 = 0 at h03r
  change x 0 * 0 + x 1 * 0 + x 2 * (-Complex.I).im + x 3 * 0 = 0 at h03i
  norm_num at h00 h33 h03r h03i
  funext i
  fin_cases i
  · change x 0 = 0
    rw [h33] at h00
    simpa using h00
  · exact h03r
  · exact h03i
  · exact h33

theorem tangent_injective : Function.Injective tangent :=
  markedPauliCoordinates.symm.injective.comp tangentInPauli_injective

theorem temporal_line : tangent ![1,0,0,0] = pauliLine 0 := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (markedPauliCoordinates.symm _) = _
  rw [StarAlgEquiv.apply_symm_apply]
  change tangentInPauli ![1,0,0,0] = BoundaryV2.boundaryInPauliCoordinates (BoundaryV2.windowToBoundary (pauliLine 0))
  rw [show (pauliLine 0 : WindowOperator) = BoundaryV2.pauliLine 0 from rfl,
    BoundaryV2.boundaryInPauliCoordinates_temporal]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tangentInPauli, tangentPauli, Fin.sum_univ_four,
    BoundaryV2.rootedTemporalProjector]

private theorem child_pauli (k : ℕ) (j : Word k) (μ : Fin 4) :
    markedPauliCoordinates (childWindow parent k j μ) = swapChild μ := by
  change BoundaryV2.boundaryInPauliCoordinates (windowBoundaryCoordinates (childWindow parent k j μ)) = _
  rw [childWindow_boundary, parent, StarAlgEquiv.apply_symm_apply]
  rfl

private theorem tangentInPauli_step (μ : Fin 4) (v : EventPoint) :
    BoundaryV2.adjointAction (swapChild μ) (tangentInPauli v) =
      tangentInPauli (transport μ *ᵥ v) := by
  change (swapChild μ * (∑ a, (v a : ℝ) • tangentPauli a)) * (swapChild μ)ᴴ = _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  change (∑ a, (v a : ℝ) • BoundaryV2.adjointAction (swapChild μ) (tangentPauli a)) = _
  simp only [swap_transport_basis, Finset.smul_sum]
  rw [Finset.sum_comm]
  change _ = ∑ b, ((transport μ *ᵥ v) b : ℝ) • tangentPauli b
  apply Finset.sum_congr rfl
  intro b _
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, Matrix.mulVec, dotProduct]
  change _ = ((∑ i, transport μ b i * v i : ℝ) : ℂ) • tangentPauli b
  rw [Complex.ofReal_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

theorem step_action (k : ℕ) (j : Word k) (μ : Fin 4) (v : EventPoint) :
    act (barred (childWindow parent k j μ)) (tangent v) = tangent (transport μ *ᵥ v) := by
  apply markedPauliCoordinates.injective
  rw [barred_apply]
  change markedPauliCoordinates ((childWindow parent k j μ) * tangent v * (childWindow parent k j μ)ᴴ) =
    markedPauliCoordinates (markedPauliCoordinates.symm _)
  simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, child_pauli,
    tangent, LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply,
    StarAlgEquiv.coe_toAlgEquiv, StarAlgEquiv.apply_symm_apply]
  exact tangentInPauli_step μ v

def area (a b : Fin 4) : ℝ :=
  (if a = 1 then 1 else 0) * (if b = 2 then 1 else 0) -
  (if a = 2 then 1 else 0) * (if b = 1 then 1 else 0)

private theorem commutator_components (μ ν a b : Fin 4) :
    (transport μ * transport ν - transport ν * transport μ) a b =
      (-48/25 : ℝ) * area a b * area μ ν := by
  fin_cases μ <;> fin_cases ν <;> fin_cases a <;> fin_cases b <;>
    norm_num [transport, area, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]

theorem curvature_nonzero :
    (transport 1 * transport 2 - transport 2 * transport 1) *ᵥ Pi.single 1 (1 : ℝ) ≠ 0 := by
  intro h
  have he := congrFun h 2
  rw [Matrix.mulVec_single_one] at he
  change (transport 1 * transport 2 - transport 2 * transport 1) 2 1 = 0 at he
  rw [commutator_components] at he
  norm_num [area] at he

theorem lowering (a b μ ν : Fin 4) :
    ∑ z, minkowskiForm a z * (transport μ * transport ν - transport ν * transport μ) z b =
      (48/25 : ℝ) * area a b * area μ ν := by
  simp only [commutator_components]
  fin_cases a <;> fin_cases b <;>
    norm_num [area, minkowskiForm, Matrix.diagonal_apply, Fin.sum_univ_four]

theorem intrinsic_riemann : RiemannSymmetries
    (fun a b μ ν => ∑ z, minkowskiForm a z *
      (transport μ * transport ν - transport ν * transport μ) z b) := by
  simp only [lowering, RiemannSymmetries, area]
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b c d <;> ring
end
end PalomarChallenge.Part9Draft.SwapGeometry
namespace PalomarChallenge.Part9Draft.SwapGeometry
open Part8Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false

/-- Pauli event coordinates accumulated from the represented branch transports. -/
def geometry : EventRepresentation :=
  rootedRepresentation (fun _ _ => transport) (fun _ _ => tangent)

private theorem transport_invertible (μ : Fin 4) : (transport μ).det ≠ 0 := by
  intro hz
  have hm := congrArg Matrix.det (transport_lorentz μ)
  rw [Matrix.det_mul, hz, mul_zero] at hm
  norm_num [minkowskiForm, Matrix.det_diagonal, Fin.prod_univ_four] at hm

/-- Every geometry field of the challenge, on one history family
and at every finite horizon. -/
theorem realizes_geometry : RealizesGeometry parent geometry :=
  geometry_of_single_parent _ (parent_unitary 0 ()) _ _ tangent_injective temporal_line
    transport_invertible transport_lorentz (step_action 0 ()) intrinsic_riemann

/-- In this realization the two spatial orders have different actions. -/
theorem realized_curvature_nonzero : ∃ k j μ ν, μ < ν ∧ ∃ v : EventPoint,
    tangentCurvature geometry k j μ ν *ᵥ v ≠ 0 :=
  ⟨0, (), 1, 2, by decide, Pi.single 1 1, curvature_nonzero⟩
end
end PalomarChallenge.Part9Draft.SwapGeometry
namespace PalomarChallenge
open Part8Draft Part9Draft Part10Draft
noncomputable section
open scoped Matrix

/-- G029. On the same supports and actual windows the coordinate and
curvature realization has nonzero curvature, the joint state gives the
path snapshot, and the defects have their canonical sector resolution. -/
theorem nonflat_window_realization (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
      (V : ParentDirections) (g : EventRepresentation),
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space)) ∧
      UnitaryDirections V ∧ AmbientWindowRealization I S V ∧
      RealizesGeometry V g ∧ PathSnapshotContract V g ∧
      (∃ k j μ ν, μ < ν ∧ ∃ v, tangentCurvature g k j μ ν *ᵥ v ≠ 0) ∧
      (∀ k j μ ν, (linearAct (windowDefect V k j μ ν)).range =
        (linearAct (windowCurvature V k j μ ν)).range) ∧
      CanonicalDefectDecomposition V := by
  exact ⟨realizedSupports I, realizedAdvances I, SwapGeometry.parent, SwapGeometry.geometry,
    realizedSupports_zero I, realizedSupports_next I, realizedSupports_frame_coordinates I,
    SwapGeometry.parent_unitary, ambient_window_realization I _ SwapGeometry.parent_unitary,
    SwapGeometry.realizes_geometry, path_snapshot_contract _ SwapGeometry.parent_unitary _,
    SwapGeometry.realized_curvature_nonzero, window_defect_curvature_same_range _ SwapGeometry.parent_unitary,
    canonical_defect_decomposition _⟩
end
end PalomarChallenge
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable
/-- MD G009. Chosen complete unitary comparisons carrying the initial corner to the history corners. -/
def historyFrame (K : ℕ) (j : Word K) : ℕ → Superoperator (FrameIndex K) :=
  Classical.choose (history_frames K j)
/-- MD D020. Comparison from one complete history frame to the next. -/ def branchFlow (K : ℕ) (j : Word K) (n : ℕ) :=
  historyFrame K j (n+1) * (historyFrame K j n)ᴴ
/-- MD D020. Ordered product of branch comparisons through the selected stage. -/ def cumulativeFlow (K : ℕ) (j : Word K) : ℕ → Superoperator (FrameIndex K)
  | 0 => 1
  | n+1 => branchFlow K j n * cumulativeFlow K j n
/-- MD D020. The complete cumulative comparison at the endpoint of the recorded history. -/ def historyEndpoint (K : ℕ) (j : Word K) := cumulativeFlow K j K
/-- MD D021. Conjugation action of the branch comparison on algebra elements. -/
def branchAdjointFlow (K : ℕ) (j : Word K) (n : ℕ) :=
  adjointAction (branchFlow K j n)
/-- MD D040. Lifted child-window operator restricted to its parent boundary support. -/ def windowFlow (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  boundarySupport k j * liftWindow k (childWindow V k j μ) * boundarySupport k j
/-- MD D040. Conjugation by the supported window flow. -/ def windowAdjointFlow (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  adjointAction (windowFlow V k j μ)
/-- MD C038. Projection belonging to S and acting as identity on both sides of every element of S. -/
def IsSupportIdentity (S : Submodule ℂ WindowOperator) (P : WindowOperator) : Prop :=
  P ∈ S ∧ IsProjection P ∧ ∀ A ∈ S, P * A = A ∧ A * P = A
namespace Part9Draft
open Part8Draft
/-- MD D062(b.iii). Prefix record normalized by its trace, with the state interpretation at positive trace. -/ def futureRecord (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :=
  (Matrix.trace (prefixMatrix V k j L))⁻¹ • prefixMatrix V k j L
/-- MD D062(b.iii). Future-frame representation of the trace-normalized prefix record. -/ def futureState (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :=
  futureAssembly k j L (futureRecord V k j L)
/-- MD D063(c). Diagonal record of one represented temporal-direction component. -/
def temporalRecord (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (α : Fin 4) :=
  recordObservable L (fun η => (eventBasis g k j L η α 0 : ℂ))
/-- MD D063(c). Diagonal record of one event-coordinate component of the closed transport loop. -/ def holonomyRecord (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (μ ν α β : Fin 4) := recordObservable L (fun η =>
  ((eventBasis g k j L η * tangentLoop g (k+L) (appendWord j L η) μ ν *
    (eventBasis g k j L η)⁻¹) α β : ℂ))
end Part9Draft
end
end PalomarChallenge

namespace SpatialDefectSource
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft PalomarChallenge.GaugeStatements
open PalomarChallenge.Part9Draft.SwapGeometry
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

def planes : Fin 3 → Fin 4 × Fin 4 × Fin 4 :=
  ![(1,2,3),(1,3,2),(2,3,1)]

def defectAmplitude (D : Fin 4 → Fin 4 → Superoperator WindowIndex)
    (μ ν c : Fin 4) : ℂ :=
  markedPauliCoordinates (act (D μ ν)
    (markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit 0 c))) 0 c

/-- Imbalance of the two Gram magnitudes of the temporal-to-normal
transition, summed over the three spatial faces of the Pauli window. -/
def orientedDefectSource (D : Fin 4 → Fin 4 → Superoperator WindowIndex) : EventMatrix :=
  Matrix.diagonal fun a => ∑ i : Fin 3,
    let (μ,ν,c) := planes i
    ‖defectAmplitude D μ ν c‖ * ((if a = c then 1 else 0) - (if a = 0 then 1 else 0))

private theorem face_amplitude (k : ℕ) (j : Word k) (n : Fin 6) (c : Fin 4) :
    let f := (BoundaryV2.orientedPlaquetteEquiv n).val
    defectAmplitude (windowDefect parent k j) f.1 f.2 c =
      (BoundaryV2.adjointAction
        (BoundaryV2.spatialSwapPlaquetteInPauli rationalPhase n)
        (BoundaryV2.boundaryMatrixUnit 0 c) - BoundaryV2.boundaryMatrixUnit 0 c) 0 c := by
  dsimp only
  unfold defectAmplitude windowDefect plaquetteDefect
  rw [act_sub, act_one, barred_apply]
  have hc (μ : Fin 4) : markedPauliCoordinates (childWindow parent k j μ) = swapChild μ := by
    change BoundaryV2.boundaryInPauliCoordinates (windowBoundaryCoordinates (childWindow parent k j μ)) = _
    rw [childWindow_boundary, parent, StarAlgEquiv.apply_symm_apply]
    rfl
  have hw : markedPauliCoordinates (plaquette
    (childWindow parent k j (BoundaryV2.orientedPlaquetteEquiv n).val.1)
    (childWindow parent k j (BoundaryV2.orientedPlaquetteEquiv n).val.2)) =
    BoundaryV2.spatialSwapPlaquetteInPauli rationalPhase n := by
    simp only [plaquette,map_mul,← Matrix.star_eq_conjTranspose,map_star,hc]
    exact BoundaryV2.spatialSwapParent_plaquette _ _
  simp only [adjointAction, map_sub, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hw,
    StarAlgEquiv.apply_symm_apply, BoundaryV2.adjointAction]

private theorem norm_diagonal_phase :
    ‖((star (rationalPhase : ℂ))^2) * star ((rationalPhase : ℂ)^2) - 1‖ =
      (48/25 : ℝ) := by
  rw [Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) (by norm_num)]
  norm_num [rationalPhase, Complex.normSq_apply, Complex.star_def,
    pow_two, Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

theorem plane_amplitudes (k : ℕ) (j : Word k) (i : Fin 3) :
    let (μ,ν,c) := planes i
    ‖defectAmplitude (windowDefect parent k j) μ ν c‖ = if i=0 then 48/25 else 0 := by
  fin_cases i
  · change ‖defectAmplitude (windowDefect parent k j) 1 2 3‖ = _
    rw [show defectAmplitude (windowDefect parent k j) 1 2 3 = _ from face_amplitude k j 3 3]
    simpa [BoundaryV2.spatialSwapPlaquetteInPauli, BoundaryV2.adjointAction, BoundaryV2.boundaryMatrixUnit,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.single_apply] using norm_diagonal_phase
  · change ‖defectAmplitude (windowDefect parent k j) 1 3 2‖ = _
    rw [show defectAmplitude (windowDefect parent k j) 1 3 2 = _ from face_amplitude k j 4 2]
    norm_num [BoundaryV2.spatialSwapPlaquetteInPauli, BoundaryV2.adjointAction]
  · change ‖defectAmplitude (windowDefect parent k j) 2 3 1‖ = _
    rw [show defectAmplitude (windowDefect parent k j) 2 3 1 = _ from face_amplitude k j 5 1]
    norm_num [BoundaryV2.spatialSwapPlaquetteInPauli, BoundaryV2.adjointAction]

theorem source_value (k : ℕ) (j : Word k) :
    orientedDefectSource (windowDefect parent k j) = Matrix.diagonal ![-48/25,0,0,48/25] := by
  have h12 := plane_amplitudes k j 0
  have h13 := plane_amplitudes k j 1
  have h23 := plane_amplitudes k j 2
  change ‖defectAmplitude (windowDefect parent k j) 1 2 3‖ = (48/25 : ℝ) at h12
  change ‖defectAmplitude (windowDefect parent k j) 1 3 2‖ = 0 at h13
  change ‖defectAmplitude (windowDefect parent k j) 2 3 1‖ = 0 at h23
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [orientedDefectSource, Fin.sum_univ_three, planes,
    Matrix.diagonal_apply,h12,h13,h23]

/-- The magnitude in the nonzero face is the positive root of the S.IV
spectral level of the temporal-to-z carrier of this same parent. -/
theorem positive_root_at_zero (k : ℕ) (j : Word k) :
    ‖defectAmplitude (windowDefect parent k j) 1 2 3‖ =
      Real.sqrt (BoundaryV2.swapPhaseCellWeight rationalPhase (0,3)) := by
  have h12 := plane_amplitudes k j 0
  change ‖defectAmplitude (windowDefect parent k j) 1 2 3‖ = (48/25 : ℝ) at h12
  rw [h12,eq_comm, BoundaryV2.swapPhaseCellWeight_cases]
  change √(BoundaryV2.swapPhaseWeightWithin rationalPhase) = 48/25
  rw [BoundaryV2.swapPhaseWeightWithin,Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _) (by norm_num)]
  norm_num [rationalPhase,SubmonoidClass.coe_pow,Complex.normSq_apply,pow_two,
    Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im]

private theorem metric_inverse : minkowskiForm⁻¹ = minkowskiForm := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [minkowskiForm,Matrix.mul_apply,Fin.sum_univ_four,Matrix.diagonal_apply,Matrix.one_apply]

private theorem intrinsicRicci_value (g : EventRepresentation) (k : ℕ) (j : Word k)
    (h : g.transport k j = transport) :
    intrinsicRicci g k j = Matrix.diagonal ![0,-48/25,-48/25,0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [intrinsicRicci,tangentCurvature,h,transport,Matrix.mul_apply,Fin.sum_univ_four,
      Matrix.diagonal_apply,Matrix.one_apply]

private theorem intrinsic_value (g : EventRepresentation) (k : ℕ) (j : Word k)
    (h : g.transport k j = transport) :
    let R := intrinsicRicci g k j
    R - ((minkowskiForm⁻¹ * Rᵀ).trace / 2) • minkowskiForm = Matrix.diagonal ![-48/25,0,0,48/25] := by
  dsimp only
  rw [intrinsicRicci_value g k j h, metric_inverse]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [minkowskiForm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal_apply,Matrix.transpose_apply,Matrix.smul_apply]

/-- At all continuations of this parent the signed defect amplitudes and
the geometric contraction coincide, with their unit normalizations. -/
theorem all_leaves (g : EventRepresentation)
    (ht : ∀ k j, g.transport k j = transport)
    (he : ∀ k j L η, (eventBasis g k j L η).det ≠ 0) : ∀ k j L η,
    leafEinstein g k j L η = (1:ℝ) • (((eventBasis g k j L η)⁻¹)ᵀ *
      orientedDefectSource (windowDefect parent (k+L) (appendWord j L η)) *
      (eventBasis g k j L η)⁻¹) := by
  apply (leaf_source_iff_branch_source g he
    (fun k j => orientedDefectSource (windowDefect parent k j)) 1).2
  intro k j
  simp only [one_smul,source_value]
  exact intrinsic_value g k j (ht k j)

theorem unique_scale (g : EventRepresentation)
    (ht : ∀ k j, g.transport k j = transport)
    (he : ∀ k j L η, (eventBasis g k j L η).det ≠ 0) (κ : ℝ)
    (hκ : ∀ k j L η, leafEinstein g k j L η = κ • (((eventBasis g k j L η)⁻¹)ᵀ *
      orientedDefectSource (windowDefect parent (k+L) (appendWord j L η)) *
      (eventBasis g k j L η)⁻¹)) : κ = 1 := by
  have h := (leaf_source_iff_branch_source g he
    (fun k j => orientedDefectSource (windowDefect parent k j)) κ).1 hκ 0 ()
  dsimp only at h
  rw [source_value 0 (),intrinsic_value g 0 () (ht 0 ())] at h
  have h0 := congrArg (fun A : EventMatrix => A 0 0) h
  norm_num [Matrix.smul_apply] at h0
  linarith
end
end SpatialDefectSource
namespace PalomarChallenge.Part9Draft
open Part8Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false

/-- MD G028. Compute the signed source from the three spatial Pauli faces. -/
abbrev sourceCoefficients (D : Fin 4 → Fin 4 → Superoperator WindowIndex) : EventMatrix :=
  SpatialDefectSource.orientedDefectSource D
/-- Compare the measured spatial-face amplitude to the positive root of the
original S.IV sector level, using the normalized Pauli matrix units. -/
abbrev sourceNormalization : ℝ :=
  ‖SpatialDefectSource.defectAmplitude (windowDefect SwapGeometry.parent 0 ()) 1 2 3‖ /
    Real.sqrt (BoundaryV2.swapPhaseCellWeight SwapGeometry.rationalPhase (0,3))

private theorem sourceNormalization_eq_one : sourceNormalization = 1 := by
  have h := SpatialDefectSource.plane_amplitudes 0 () 0
  change ‖SpatialDefectSource.defectAmplitude (windowDefect SwapGeometry.parent 0 ()) 1 2 3‖ =
    (48/25 : ℝ) at h
  rw [sourceNormalization, ← SpatialDefectSource.positive_root_at_zero 0 (), h]
  norm_num
/-- MD N005. Independent source coefficients of the actual defect family in its intrinsic Pauli basis. -/
def intrinsicSource (V : ParentDirections) (k : ℕ) (j : Word k) : EventMatrix :=
  sourceCoefficients (windowDefect V k j)
/-- MD D064(a). Intrinsic source matrix transformed covariantly into the event-coordinate basis. -/ def leafSource (V : ParentDirections) (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :=
  ((eventBasis g k j L η)⁻¹)ᵀ *
    intrinsicSource V (k+L) (appendWord j L η) *
    (eventBasis g k j L η)⁻¹
/-- MD D064(a). Diagonal record of one represented source component. -/ def sourceRecord (V : ParentDirections) (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (α β : Fin 4) :=
  recordObservable L (fun η => (leafSource V g k j L η α β : ℂ))
/-- MD D064(a). Diagonal record of one represented Einstein component. -/ def einsteinRecord (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (α β : Fin 4) :=
  recordObservable L (fun η => (leafEinstein g k j L η α β : ℂ))
/-- MD G028(b). Nonzero derived normalization and the Einstein–source identity at every represented frame. -/ def FieldIdentity (V : ParentDirections) (g : EventRepresentation) : Prop :=
  sourceNormalization ≠ 0 ∧ ∀ k j L η,
    leafEinstein g k j L η = sourceNormalization • leafSource V g k j L η
theorem field_pushforward (V : ParentDirections) (g : EventRepresentation) (hfield : FieldIdentity V g) (k : ℕ) (j : Word k) (L m : ℕ) (R : Operator (Word /- MD G028(c). -/
  L × Copies SourceIndex m)) (α β : Fin 4) : einsteinRecord g k j L α β = (sourceNormalization : ℂ) • sourceRecord V g k j L α β ∧ (∀ M : Set EventPoint,
  eventNumerator L m R (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) M = (sourceNormalization : ℂ) * eventNumerator L m R (g.events k j L) (fun η
  => (leafSource V g k j L η α β : ℂ)) M) ∧ ∀ p : EventPoint, snapshotValue L m R (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) p =
  (sourceNormalization : ℂ) * snapshotValue L m R (g.events k j L) (fun η => (leafSource V g k j L η α β : ℂ)) p := by
  exact event_component_pushforward L m R (g.events k j L) (leafEinstein g k j L)
    (leafSource V g k j L) sourceNormalization (hfield.2 k j L) α β
/-- MD G028(d); G029. One family realizes support advances, window flows and event geometry with unique curvature and source coefficients. -/ def RealizesStartingRules (I : Type) [Infinite I] (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g :
  EventRepresentation) : Prop :=
      (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space)) ∧
      UnitaryDirections V ∧ AmbientWindowRealization I S V ∧
      RealizesGeometry V g ∧ FieldIdentity V g ∧ PathSnapshotContract V g ∧
      (∀ a κ : ℝ, (∀ k j L η, leafRicci g k j L η - (a * leafScalar g k j L η) • leafMetric g k j L η =
        κ • leafSource V g k j L η) ↔ a = 1/2 ∧ κ = 1) ∧
      (∃ k j μ ν, μ < ν ∧ ∃ v : EventPoint,
        tangentCurvature g k j μ ν *ᵥ v ≠ 0) ∧
      (∀ k j μ ν,
        (linearAct (windowDefect V k j μ ν)).range =
          (linearAct (windowCurvature V k j μ ν)).range)

/-- The independently evaluated source and the geometric contraction agree
with the unique normalization on the built spatial-swap frame family. -/
theorem swap_field_identity : FieldIdentity SwapGeometry.parent SwapGeometry.geometry := by
  unfold FieldIdentity
  rw [sourceNormalization_eq_one]
  exact ⟨one_ne_zero, SpatialDefectSource.all_leaves _ (fun _ _ => rfl)
    SwapGeometry.realizes_geometry.nondegenerate⟩

theorem swap_normalization_unique (κ : ℝ) (hκ : ∀ k j L η,
    leafEinstein SwapGeometry.geometry k j L η =
      κ • leafSource SwapGeometry.parent SwapGeometry.geometry k j L η) : κ = sourceNormalization := by
  rw [sourceNormalization_eq_one]
  exact SpatialDefectSource.unique_scale _ (fun _ _ => rfl) SwapGeometry.realizes_geometry.nondegenerate κ hκ

/-- G028(d). One spatial entry in the initial event basis fixes the Ricci
trace coefficient. The independent defect source then fixes the scale. -/
theorem swap_field_coefficients (a κ : ℝ) :
    (∀ k j L η, leafRicci SwapGeometry.geometry k j L η -
      (a * leafScalar SwapGeometry.geometry k j L η) • leafMetric SwapGeometry.geometry k j L η =
      κ • leafSource SwapGeometry.parent SwapGeometry.geometry k j L η) ↔ a = 1/2 ∧ κ = 1 := by
  constructor
  · intro h
    have ha : a = 1/2 := by
      have he := SwapGeometry.realizes_geometry.nondegenerate 0 () 0 ()
      have hb : eventBasis SwapGeometry.geometry 0 () 0 () = 1 := rooted_basis_origin _ _ _ _
      have eq := h 0 () 0 ()
      rw [leafRicci_intrinsic _ 0 () 0 () he, leafScalar_intrinsic _ 0 () 0 () he] at eq
      unfold leafMetric leafSource intrinsicSource sourceCoefficients at eq
      have hr (k : ℕ) (j : Word k) :=
        SpatialDefectSource.intrinsicRicci_value SwapGeometry.geometry k j rfl
      rw [SpatialDefectSource.source_value, hb, SpatialDefectSource.metric_inverse, hr] at eq
      simp only [inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at eq
      have h11 := congrArg (fun M : EventMatrix => M 1 1) eq
      norm_num [minkowskiForm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.diagonal_apply, Matrix.transpose_apply, Matrix.smul_apply] at h11
      linarith
    refine ⟨ha, (swap_normalization_unique κ ?_).trans sourceNormalization_eq_one⟩
    intro k j L η
    simpa only [leafEinstein, ha, one_div, inv_mul_eq_div] using h k j L η
  · rintro ⟨rfl, rfl⟩ k j L η
    simpa only [leafEinstein, sourceNormalization_eq_one, one_div, inv_mul_eq_div] using
      swap_field_identity.2 k j L η
end
end PalomarChallenge.Part9Draft
namespace SpatialDefectSource
open PalomarChallenge Part8Draft Part9Draft SwapGeometry
open PartV6DerivedCouplingTensors
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false

/-- The S.IV temporal-to-z line observed with its positive rest-level weight. -/
def carrierRestRecord : BoundaryV2.Operator (Fin 4 × Fin 4) :=
  Matrix.single (0,3) (0,3) (Real.sqrt (BoundaryV2.swapPhaseCellWeight rationalPhase (0,3)) : ℂ)

private theorem rest_marginals (k : ℕ) (j : Word k) :
    (orientedDefectSource (windowDefect parent k j)).map Complex.ofReal =
      rightTensor carrierRestRecord - leftTensor carrierRestRecord := by
  have hlevel := (positive_root_at_zero k j).symm
  have hxy := plane_amplitudes k j 0
  change ‖defectAmplitude (windowDefect parent k j) 1 2 3‖ = (48/25 : ℝ) at hxy
  rw [hxy] at hlevel
  rw [source_value]
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [rightTensor, leftTensor, carrierRestRecord,
    Fin.sum_univ_four, Matrix.diagonal_apply, Matrix.single_apply, hlevel]

/-- Every probe of the signed source equals the negative expectation of the
S.V represented adjoint generator in the S.IV rest-weighted temporal-to-z line. -/
theorem spectral_generator_pairing (k : ℕ) (j : Word k) (H : BoundaryV2.Operator (Fin 4)) :
    (H * (orientedDefectSource (windowDefect parent k j)).map Complex.ofReal).trace =
      -((rectangularGenerator H H * carrierRestRecord).trace) := by
  rw [rest_marginals, Matrix.mul_sub, Matrix.trace_sub, rectangular_trace]
  abel
end
end SpatialDefectSource

namespace CommutingWindowFaces
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCarrier ParentDerivedGeneral ParentDerivedFullCommutant
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private theorem commute_adj {ι : Type} [Fintype ι] [DecidableEq ι]
    (T U : Operator ι) (hu : IsMatrixUnitary U) (h : Commute T U) : Commute T Uᴴ := by
  change T * Uᴴ = Uᴴ * T
  calc
    _ = (Uᴴ * U) * (T * Uᴴ) := by rw [hu.1, one_mul]
    _ = Uᴴ * (U * T) * Uᴴ := by simp only [mul_assoc]
    _ = _ := by rw [← h.eq, mul_assoc, mul_assoc T, hu.2, mul_one]

theorem faceD_central (V : U4) (hh : ∀ p q, Commute (W V p) (W V q)) (p : Face) :
    faceD V p ∈ centre V := by
  have wu := w_unitary V
  have bwu := barredUnitary_unitary (wu p)
  have hgram (q : Face) : Commute (W V p) (faceLeftGram V q) := by
    have hg : faceLeftGram V q = (8:ℂ) • (1:M) - (W V q)ᴴ.trace • W V q -
        (W V q).trace • (W V q)ᴴ := gram_formula V _ _
    rw [hg]
    exact (((Commute.one_right _).smul_right _).sub_right ((hh p q).smul_right _)).sub_right
      ((commute_adj _ _ (wu q) (hh p q)).smul_right _)
  have hgen (q : Face) (i : Fin 3) : Commute (barredUnitary (W V p)) (generator V q i) := by
    fin_cases i
    · change twoSided (W V p) (W V p)ᴴ * twoSided (faceLeftGram V q) 1 =
        twoSided (faceLeftGram V q) 1 * twoSided (W V p) (W V p)ᴴ
      simp only [twoSided_mul, one_mul, mul_one, (hgram q).eq]
    · change twoSided (W V p) (W V p)ᴴ * twoSided 1 (faceLeftGram V q) =
        twoSided 1 (faceLeftGram V q) * twoSided (W V p) (W V p)ᴴ
      simp only [twoSided_mul, one_mul, mul_one, (commute_adj _ _ (wu p) (hgram q).symm).eq]
    · change barredUnitary (W V p) * barredUnitary (W V q) =
        barredUnitary (W V q) * barredUnitary (W V p)
      rw [barredUnitary_mul,barredUnitary_mul,(hh p q).eq]
  apply (exact_centre V _).mpr
  refine ⟨faceD_mem V p,?_⟩
  intro Y hy
  change Commute (barredUnitary (W V p) - 1) Y
  apply Commute.sub_left _ (Commute.one_left _)
  apply (commutant V _).mp _ Y hy
  apply (finite_test V _).mpr
  intro Z hz
  obtain ⟨q,i,b,rfl⟩ := (letter_iff V Z).mp hz
  cases b with
  | false => exact hgen q i
  | true =>
    have he := congrArg Matrix.conjTranspose (commute_adj _ _ bwu (hgen q i).symm).eq
    change barredUnitary (W V p) * (generator V q i)ᴴ = (generator V q i)ᴴ * barredUnitary (W V p)
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using he
end
end CommutingWindowFaces
namespace PalomarChallenge.Part8Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open ParentDerivedGeneral ParentDerivedFullCommutant ParentDerivedFullRank

/-- If the six defects are central in the type algebra, every operator
fixed on all six faces has zero component in every active central sector. -/
theorem typeSupport_kills_common_fixed (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (X : WindowOperator)
    (hc : ∀ p, faceD (sourceParent V hV k j) p ∈ centre (sourceParent V hV k j))
    (hx : ∀ p, act (faceD (sourceParent V hV k j) p) X = 0) :
    act (typeSupport V k j) X = 0 := by
  let W := sourceParent V hV k j
  rw [typeSupport_source V hV,ParentDerivedActiveResolution.activeSupport,act_sum]
  apply Finset.sum_eq_zero
  intro P hP
  obtain ⟨hp, p, hne⟩ := (ParentDerivedActiveResolution.mem_active W P).mp hP
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp (central_scalar hp (hc p))
  have hcom := (exact_centre W _).mp (hc p) |>.2 P hp.1.mem
  have hzn : z ≠ 0 := by
    intro h
    apply hne
    rw [← hcom.eq, ← hz, h, zero_smul]
  have hzX := congrArg (fun F : SourceOperator => act F X) hz
  change BoundaryV2.act (z • P) X = BoundaryV2.act (faceD W p * P) X at hzX
  rw [BoundaryV2.act_smul_superoperator, hcom.eq, ChallengeIV.act_composition] at hzX
  change z • act P X = act P (act (faceD W p) X) at hzX
  rw [hx p, show act P (0 : WindowOperator) = 0 from (linearAct P).map_zero] at hzX
  exact (smul_eq_zero.mp hzX).resolve_left hzn
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem marked_diagonal (r : Fin 3) :
    markedMatrix r.succ (Matrix.single r 1 1) = pauliLine r.succ := by
  ext a b
  have sq : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)
  simp [markedMatrix, Matrix.mul_apply, Matrix.single_apply, spatialEmbedding, markedRight,
    normalizedPauli, pauliLine, rawOuter, Matrix.vecMulVec, vec, Matrix.conjTranspose_apply, Matrix.smul_apply]
  field_simp
  linear_combination -((pauli r.succ a.1 a.2) * (starRingEnd ℂ) (pauli r.succ b.1 b.2)) * sq
end
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.Part9Draft.SwapGeometry
open Part8Draft Part10Draft GaugeStatements
open ParentDerivedGeneral ParentDerivedFullCarrier
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem pauli_face (k : ℕ) (j : Word k) (p : ChallengeIV.Face) :
    markedPauliCoordinates (W (sourceParent parent parent_unitary k j) p) =
    BoundaryV2.stationaryPauliParentPlaquette (BoundaryV2.spatialSwapParent rationalPhase)
      (BoundaryV2.orientedPlaquetteEquiv.symm p) := by
  let φ := markedPauliCoordinates
  have hu (a : Fin 4) : φ (childWindow parent k j a) = swapChild a := by
    change BoundaryV2.boundaryInPauliCoordinates (windowBoundaryCoordinates (childWindow parent k j a)) = _
    rw [childWindow_boundary, parent, StarAlgEquiv.apply_symm_apply]
    rfl
  change φ (childWindow parent k j p.val.1 * childWindow parent k j p.val.2 *
    (childWindow parent k j p.val.1)ᴴ * (childWindow parent k j p.val.2)ᴴ) = _
  simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, hu,
    BoundaryV2.stationaryPauliParentPlaquette, Equiv.apply_symm_apply]
  rfl

theorem all_faces_commute (k : ℕ) (j : Word k) (p q : ChallengeIV.Face) :
    Commute (W (sourceParent parent parent_unitary k j) p)
      (W (sourceParent parent parent_unitary k j) q) := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (W (sourceParent parent parent_unitary k j) p *
    W (sourceParent parent parent_unitary k j) q) =
    markedPauliCoordinates (W (sourceParent parent parent_unitary k j) q * W (sourceParent parent parent_unitary k j) p)
  simp only [map_mul, pauli_face]
  rw [BoundaryV2.spatialSwapPlaquette_isDiagonal rationalPhase (BoundaryV2.orientedPlaquetteEquiv.symm p),
    BoundaryV2.spatialSwapPlaquette_isDiagonal rationalPhase (BoundaryV2.orientedPlaquetteEquiv.symm q),
    Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

theorem face_fixes_pauli (k : ℕ) (j : Word k) (p : ChallengeIV.Face) (s : Fin 4) :
    act (faceD (sourceParent parent parent_unitary k j) p) (pauliLine s) = 0 := by
  let U := W (sourceParent parent parent_unitary k j) p
  have hP : markedPauliCoordinates (pauliLine s) = BoundaryV2.boundaryMatrixUnit s s :=
    BoundaryV2.boundaryInPauliCoordinates_pauliLine s
  have hc : Commute U (pauliLine s) := by
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (U * pauliLine s) = markedPauliCoordinates (pauliLine s * U)
    simp only [map_mul, hP, U, pauli_face]
    rw [BoundaryV2.spatialSwapPlaquette_isDiagonal rationalPhase (BoundaryV2.orientedPlaquetteEquiv.symm p)]
    have hdiag : BoundaryV2.boundaryMatrixUnit s s = Matrix.diagonal (Pi.single s (1 : ℂ)) := by
      ext a b
      by_cases ha : a = s <;> by_cases hb : b = s <;> by_cases hab : a = b <;>
        simp_all [BoundaryV2.boundaryMatrixUnit, Matrix.single_apply] <;> exact Ne.symm (by assumption)
    rw [hdiag, Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  change act (barred U - 1) (pauliLine s) = 0
  rw [act_subtract, act_one, barred_apply, adjointAction, hc.eq,
    Matrix.mul_assoc, (w_unitary (sourceParent parent parent_unitary k j) p).2, Matrix.mul_one, sub_self]
end
end PalomarChallenge.Part9Draft.SwapGeometry

/-! The nonflat spatial-swap family realizes the complete marked compression.
The ternary products in the defect bimodule include matrix units that do
not occur in the linear span of the individual defect images. -/
namespace PalomarChallenge.Part9Draft.SwapGeometry
open Part8Draft GaugeStatements
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

/-- In Pauli coordinates the two nontrivial faces separate every pair of lines. -/
private theorem separating_face (a b : Fin 4) (hab : a ≠ b) :
    ∃ (n : Fin 6) (w : Fin 4 → ℂ),
      BoundaryV2.spatialSwapPlaquetteInPauli rationalPhase n = Matrix.diagonal w ∧
      w a * star (w b) - 1 ≠ 0 := by
  have h2 : BoundaryV2.spatialSwapPlaquetteInPauli rationalPhase 2 =
      Matrix.diagonal ![1, star (rationalPhase : ℂ) ^ 2, (rationalPhase : ℂ) ^ 2, 1] := rfl
  have h3 : BoundaryV2.spatialSwapPlaquetteInPauli rationalPhase 3 =
      Matrix.diagonal ![star (rationalPhase : ℂ) ^ 2, 1, 1, (rationalPhase : ℂ) ^ 2] := rfl
  fin_cases a <;> fin_cases b <;> first
    | exact False.elim (hab rfl)
    | refine ⟨3, _, h3, ?_⟩
      apply ne_of_apply_ne Complex.re
      norm_num [rationalPhase, Complex.star_def, pow_two, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
      done
    | refine ⟨2, _, h2, ?_⟩
      apply ne_of_apply_ne Complex.re
      norm_num [rationalPhase, Complex.star_def, pow_two, Complex.mul_re, Complex.mul_im,
        Complex.add_re, Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]

private theorem face_in_pauli (k : ℕ) (j : Word k) (n : Fin 6) (X : BoundaryV2.BoundaryMatrix) :
    let f := (BoundaryV2.orientedPlaquetteEquiv n).val
    markedPauliCoordinates (act (windowDefect parent k j f.1 f.2)
      (markedPauliCoordinates.symm X)) =
      BoundaryV2.adjointAction (BoundaryV2.spatialSwapPlaquetteInPauli rationalPhase n) X - X := by
  dsimp only
  unfold windowDefect plaquetteDefect
  rw [act_sub, act_one, barred_apply]
  have hc (μ : Fin 4) : markedPauliCoordinates (childWindow parent k j μ) = swapChild μ := by
    change BoundaryV2.boundaryInPauliCoordinates (windowBoundaryCoordinates (childWindow parent k j μ)) = _
    rw [childWindow_boundary, parent, StarAlgEquiv.apply_symm_apply]
    rfl
  have hw : markedPauliCoordinates (plaquette
    (childWindow parent k j (BoundaryV2.orientedPlaquetteEquiv n).val.1)
    (childWindow parent k j (BoundaryV2.orientedPlaquetteEquiv n).val.2)) =
    BoundaryV2.spatialSwapPlaquetteInPauli rationalPhase n := by
    simp only [plaquette, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hc]
    exact BoundaryV2.spatialSwapParent_plaquette _ _
  simp only [adjointAction, map_sub, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hw,
    StarAlgEquiv.apply_symm_apply, BoundaryV2.adjointAction]

private theorem recover_unit (D : Superoperator WindowIndex) (X : BoundaryV2.BoundaryMatrix)
    (c : ℂ) (hc : c ≠ 0)
    (he : markedPauliCoordinates (act D (markedPauliCoordinates.symm X)) = c • X) :
    ∃ Y : WindowOperator, act D Y = markedPauliCoordinates.symm X := by
  refine ⟨c⁻¹ • markedPauliCoordinates.symm X, ?_⟩
  have hmul (U : WindowOperator) : act D (c⁻¹ • U) = c⁻¹ • act D U :=
    (linearAct D).map_smul _ _
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (act D (c⁻¹ • markedPauliCoordinates.symm X)) =
    markedPauliCoordinates (markedPauliCoordinates.symm X)
  have hφ (U : WindowOperator) : markedPauliCoordinates (c⁻¹ • U) =
      c⁻¹ • markedPauliCoordinates U := markedPauliCoordinates.toAlgEquiv.toLinearMap.map_smul _ _
  rw [hmul, hφ, he, StarAlgEquiv.apply_symm_apply, inv_smul_smul₀ hc]

/-- Every off-diagonal Pauli matrix unit is already in one actual defect image. -/
theorem swap_offdiagonal_image (k : ℕ) (j : Word k) (a b : Fin 4) (hab : a ≠ b) :
    ∃ (μ ν : Fin 4), μ < ν ∧ ∃ X : WindowOperator,
      act (windowDefect parent k j μ ν) X =
        markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit a b) := by
  obtain ⟨n,w,hw,hne⟩ := separating_face a b hab
  let f := BoundaryV2.orientedPlaquetteEquiv n
  let X := BoundaryV2.boundaryMatrixUnit a b
  let c := w a * star (w b) - 1
  have h : markedPauliCoordinates (act (windowDefect parent k j f.val.1 f.val.2)
      (markedPauliCoordinates.symm X)) = c • X := by
    rw [face_in_pauli k j n X, hw, BoundaryV2.adjointAction_diagonal_boundaryMatrixUnit]
    simp only [c, X, sub_smul, one_smul]
  exact ⟨f.val.1, f.val.2, f.property,
    recover_unit (windowDefect parent k j f.val.1 f.val.2) X c hne h⟩

theorem swap_active_offdiagonal (k : ℕ) (j : Word k) (a b : Fin 4) (hab : a ≠ b) :
    act (typeSupport parent k j) (markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit a b)) =
      markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit a b) := by
  obtain ⟨μ,ν,hμν,X,hX⟩ := swap_offdiagonal_image k j a b hab
  rw [← hX]
  exact (derived_type_resolution parent parent_unitary k j).2.2.2.2 μ ν hμν X

theorem swap_kills_diagonal (k : ℕ) (j : Word k) (s : Fin 4) :
    act (typeSupport parent k j) (pauliLine s) = 0 := by
  apply typeSupport_kills_common_fixed parent parent_unitary k j (pauliLine s)
  · exact CommutingWindowFaces.faceD_central _ (all_faces_commute k j)
  · exact fun p => face_fixes_pauli k j p s

/-- The swap family at the same phase as the source and geometry generates
all matrix units in the ternary hull, at every history. -/
theorem swap_defectSpace (k : ℕ) (j : Word k) :
    defectSpace parent k j = ⊤ := by
  let φ := markedPauliCoordinates
  let D := (defectSpace parent k j).map φ.toAlgEquiv.toLinearEquiv.toLinearMap
  have hoff (a b : Fin 4) (hab : a ≠ b) : BoundaryV2.boundaryMatrixUnit a b ∈ D := by
    obtain ⟨μ,ν,_,X,hX⟩ := swap_offdiagonal_image k j a b hab
    refine ⟨act (windowDefect parent k j μ ν) X,
      windowDefect_image_mem parent parent_unitary k j μ ν X, ?_⟩
    change markedPauliCoordinates (act (windowDefect parent k j μ ν) X) = _
    rw [hX, StarAlgEquiv.apply_symm_apply]
  have hclosed : BoundaryV2.IsTernaryClosed D := by
    rintro X Y Z ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
    refine ⟨x*yᴴ*z, defectSpace_closed parent parent_unitary k j x hx y hy z hz, ?_⟩
    change φ (x*yᴴ*z) = φ x * (φ y)ᴴ * φ z
    simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star]
  have hall : D = ⊤ := (BoundaryV2.ternaryHull_eq_self hclosed).symm.trans
    (BoundaryV2.ternaryHull_eq_top_of_offDiagonalMatrixUnits D hoff)
  apply top_unique
  intro X _
  have hm : φ X ∈ D := by rw [hall]; exact Submodule.mem_top
  obtain ⟨Y,hY,hYX⟩ := hm
  have heq : Y = X := φ.injective hYX
  exact heq ▸ hY

theorem swap_marked_complete (k : ℕ) (j : Word k) (s : Fin 4) :
    MarkedComplete parent k j s := by
  change (defectSpace parent k j).map
    (linearAct (twoSided spatialProjection (plusProjection s))) = _
  rw [swap_defectSpace, Submodule.map_top]
  rfl
end
end PalomarChallenge.Part9Draft.SwapGeometry

/-! The same occurrence in the two history descriptions of S.IV.5(ii).
The comparison is fixed by the paths before a group element is chosen. -/
namespace PalomarChallenge.GaugeStatements.Matched
open Part8Draft Part9Draft Part10Draft
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- Both orientations use the same change of Pauli coordinates. -/
def basis (U : WindowOperator) : LinkAction := barred (Matrix.fromBlocks U 0 0 U)

theorem basis_mul (U W : WindowOperator) : basis (U*W) = basis U * basis W := by
  rw [basis,basis,basis,PalomarChallenge.barred_mul]
  simp [Matrix.fromBlocks_multiply]

def route (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) : LinkAction :=
  basis (pathComparison V k j n η)

theorem route_unitary (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :
    IsMatrixUnitary (route V k j n η) := by
  unfold route
  rw [pathComparison_source V hV]
  exact linkBasis_unitary _ (BoundaryV2.sharedRootWindowTransport_unitary _ _ _ _ _)

/-- S.III's shared-root first-step theorem, on the two linking orientations. -/
theorem first_step (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) (n : ℕ) (η : Word n) :
    route V k j (1+n) (appendWord (k:=1) ((),μ) n η) =
    route V (k+1) (j,μ) n η * linkStep V k j μ := by
  unfold route
  erw [pathComparison_source V hV k j, pathComparison_source V hV (k+1) (j,μ) n η,
    appendWord_futureLeaf (k:=1) ((),μ) n η]
  change basis (BoundaryV2.sharedRootWindowTransport (sourceWindowFamily V hV) k
    (wordSourceEquiv k j) (1+n) (BoundaryV2.futureLeaf 1 n ((),μ) (wordSourceEquiv n η))) = _
  erw [BoundaryV2.sharedRootWindowTransport_first_step, basis_mul, childWindow_derived]
  rfl

def inCoordinates (F A : LinkAction) := Fᴴ * A * F

/-- A single operation on the specified occurrence, expressed on each
side of the step. This also applies to its sector projectors. -/
theorem same_occurrence (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) (n : ℕ) (η : Word n) (S : LinkAction) :
    inCoordinates (route V (k+1) (j,μ) n η) S * linkStep V k j μ =
    linkStep V k j μ * inCoordinates (route V k j (1+n) (appendWord (k:=1) ((),μ) n η)) S := by
  have hU : IsMatrixUnitary (linkStep V k j μ) :=
    linkBasis_unitary _ (childWindow_unitary V hV k j μ)
  rw [first_step V hV]
  simp only [inCoordinates, Matrix.conjTranspose_mul, ← mul_assoc, hU.2, one_mul]

/-- Inclusion of a leaf operator written in the coordinates of its prefix. -/
def inclusion (P : WindowOperator) (F : LinkAction) := linkRecordInclusion P * F

theorem overlap (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (μ : Fin 4) (n : ℕ) (η : Word n)
    (P : WindowOperator) (hP : IsMatrixUnitary P) :
    (inclusion P (route V (k+1) (j,μ) n η))ᴴ *
      inclusion P (route V k j (1+n) (appendWord (k:=1) ((),μ) n η)) =
      linkStep V k j μ := by
  rw [first_step V hV]
  simp only [inclusion, Matrix.conjTranspose_mul, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (linkRecordInclusion P)ᴴ,linkRecordInclusion_gram P hP,Matrix.mul_one,
    (route_unitary V hV (k+1) (j,μ) n η).1,one_mul]

theorem include_action (P : WindowOperator) (F : LinkAction) (hF : IsMatrixUnitary F)
    (S : LinkAction) (C : Operator RecordIndex)
    (h : C * linkRecordInclusion P = linkRecordInclusion P * S) :
    C * inclusion P F = inclusion P F * inCoordinates F S := by
  simp only [inclusion, inCoordinates, ← Matrix.mul_assoc, h]
  rw [Matrix.mul_assoc _ F Fᴴ, hF.2, Matrix.mul_one]

/-- This equivalence detects the additional stationary-symmetry test on
the actual sector. A change of coordinates cannot remove it. -/
theorem same_test {F : LinkAction} (hF : IsMatrixUnitary F) (S P : LinkAction) :
    Commute (inCoordinates F S) (inCoordinates F P) ↔ Commute S P := by
  have mul (A B : LinkAction) :
      inCoordinates F A * inCoordinates F B = inCoordinates F (A * B) := by
    simp only [inCoordinates, ← Matrix.mul_assoc]
    rw [Matrix.mul_assoc _ F Fᴴ,hF.2,Matrix.mul_one]
  have undo (A : LinkAction) : F * inCoordinates F A * Fᴴ = A := by
    simp only [inCoordinates, ← Matrix.mul_assoc,hF.2,one_mul]
    rw [Matrix.mul_assoc,hF.2,Matrix.mul_one]
  change _ * _ = _ * _ ↔ _ * _ = _ * _
  rw [mul,mul]
  exact ⟨fun h => (undo _).symm.trans ((congrArg (fun A => F*A*Fᴴ) h).trans (undo _)),
    congrArg _⟩
end
end PalomarChallenge.GaugeStatements.Matched

/-! The relative circle on the two orientations of the defect bimodule.
No extension of this circle to a representation of the product group is assumed. -/
namespace PalomarChallenge.GaugeStatements
open Part8Draft
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def orientationEntry (b : Bool) : LinkIndex × LinkIndex → ℂ
  | (.inl _,.inr _) => if b then 1 else 0
  | (.inr _,.inl _) => if b then 0 else 1
  | _ => 0

private theorem orientationDiagonal (b : Bool) :
    linkOrientation b = Matrix.diagonal (orientationEntry b) := by
  ext ⟨i,j⟩ ⟨x,y⟩
  cases b <;> cases i <;> cases j <;> cases x <;> cases y <;>
    simp [linkOrientation,orientationEntry,twoSided,Matrix.kroneckerMap_apply,Matrix.one_apply,
      Matrix.diagonal_apply,Prod.mk.injEq] <;> split_ifs <;> simp_all

theorem linkOrientation_linkedType (b : Bool) (A : SourceOperator) :
    Commute (linkOrientation b) (linkedType A) := by
  rw [orientationDiagonal]
  apply Matrix.ext
  rintro ⟨i,j⟩ ⟨p,q⟩
  cases i <;> cases j <;> cases p <;> cases q <;>
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, orientationEntry, linkedType,
      linkedTypeApply,act,vec,Matrix.mulVec,dotProduct,E,Matrix.single_apply,
      Matrix.submatrix_apply, Matrix.fromBlocks, mul_comm]

private theorem linkOrientation_hermitian (b : Bool) :
    (linkOrientation b)ᴴ = linkOrientation b := by
  cases b <;> simp [linkOrientation,twoSided_adjoint,Matrix.fromBlocks_conjTranspose]

private theorem orientations_commute (b c : Bool) :
    Commute (linkOrientation b) (linkOrientation c) := by
  rw [orientationDiagonal, orientationDiagonal]
  unfold Commute SemiconjBy
  rw [Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
  exact congrArg Matrix.diagonal (funext (fun i => mul_comm _ _))

/-- Every neutral-algebra operator preserves each orientation. -/
theorem linkOrientation_commute_algebra (V : ParentDirections) (k : ℕ) (j : Word k)
    (b : Bool) {A : LinkAction} (hA : A ∈ neutralAlgebra V k j) :
    Commute (linkOrientation b) A := by
  have inc : neutralAlgebra V k j ≤ StarSubalgebra.centralizer ℂ {linkOrientation b} := by
    apply StarAlgebra.adjoin_le
    intro X hX
    have hx : Commute (linkOrientation b) X := by
      rcases hX with ⟨B,_,rfl⟩ | h
      · exact linkOrientation_linkedType b B
      rcases h with rfl | h
      · exact orientations_commute b true
      obtain rfl : X = linkOrientation false := h
      exact orientations_commute b false
    change X ∈ StarSubalgebra.centralizer ℂ {linkOrientation b}
    rw [StarSubalgebra.mem_centralizer_iff]
    intro Y hY
    obtain rfl : Y = linkOrientation b := hY
    exact ⟨hx.eq, by rw [Matrix.star_eq_conjTranspose, linkOrientation_hermitian]; exact hx.eq⟩
  have ha := inc hA
  rw [StarSubalgebra.mem_centralizer_iff] at ha
  exact (ha _ (by simp)).1

/-- The relative phase acts with opposite weights on the two linking orientations. -/
theorem relativeLinkAction_formula (u : unitary ℂ) :
    relativeLinkAction u =
      1 + ((u:ℂ)-1) • linkOrientation true + (star (u:ℂ)-1) • linkOrientation false := by
  rw [orientationDiagonal,orientationDiagonal]
  ext ⟨i,j⟩ ⟨a,b⟩
  have hnorm := Unitary.coe_mul_star_self u
  cases i <;> cases j <;> cases a <;> cases b <;>
    simp [relativeLinkAction,barred,twoSided,relativeLinkPhase,sourceLinkPair,
      BoundaryV2.scalarUnitaryMatrix, Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,
      orientationEntry, Matrix.one_apply,Matrix.diagonal_apply,Prod.mk.injEq] <;>
    split_ifs <;> simp_all

private theorem relativeLinkAction_commute_of_orientations (u : unitary ℂ) (N : LinkAction)
    (h : ∀ b, Commute (linkOrientation b) N) : Commute (relativeLinkAction u) N := by
  rw [relativeLinkAction_formula]
  exact ((Commute.one_left N).add_left ((h true).smul_left _)).add_left ((h false).smul_left _)

/-- The linked action forms a unitary representation of the relative circle. -/
def relativeLinkHom : unitary ℂ →* Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ where
  toFun u := ⟨relativeLinkAction u, relativeLinkAction_unitary u⟩
  map_one' := by
    apply Subtype.ext
    change relativeLinkAction 1 = 1
    simp [relativeLinkAction_formula]
  map_mul' u v := by
    apply Subtype.ext
    change relativeLinkAction (u*v) = relativeLinkAction u * relativeLinkAction v
    simp only [relativeLinkAction, map_mul, Submonoid.coe_mul, barred_mul]

theorem relativeLinkAction_linkedType (u : unitary ℂ) (A : SourceOperator) :
    Commute (relativeLinkAction u) (linkedType A) :=
  relativeLinkAction_commute_of_orientations u _ (fun b => linkOrientation_linkedType b A)

theorem relativeLinkAction_neutral (V : ParentDirections) (k : ℕ) (j : Word k) (u : unitary ℂ) :
    IsNeutral V k j (relativeLinkAction u) :=
  ⟨relativeLinkAction_unitary u, fun A hA => relativeLinkAction_commute_of_orientations u A
    (fun b => linkOrientation_commute_algebra V k j b hA)⟩

theorem relativeLinkAction_neutral_center (V : ParentDirections) (k : ℕ) (j : Word k)
    (u : unitary ℂ) (N : LinkAction) (hN : IsNeutral V k j N) :
    Commute (relativeLinkAction u) N := by
  apply relativeLinkAction_commute_of_orientations
  intro b
  apply Commute.symm
  apply hN.2
  cases b <;> apply StarAlgebra.subset_adjoin ℂ _ <;> simp

/-- Canonical Hermitian infinitesimal generator in the two orientations. -/
def relativeLinkCharge : LinkAction := linkOrientation true - linkOrientation false

theorem relativeLinkCharge_hermitian : relativeLinkCharge.IsHermitian := by
  change relativeLinkChargeᴴ = relativeLinkCharge
  simp only [relativeLinkCharge, Matrix.conjTranspose_sub, linkOrientation_hermitian]

theorem relativeLinkCharge_linkedType (A : SourceOperator) :
    Commute relativeLinkCharge (linkedType A) :=
  (linkOrientation_linkedType true A).sub_left (linkOrientation_linkedType false A)

theorem relativeLinkCharge_generator :
    HasDerivAt (fun t : ℝ => relativeLinkAction (phase t)) (Complex.I • relativeLinkCharge) 0 := by
  have hphase : HasDerivAt (fun t : ℝ => (phase t : ℂ)) Complex.I 0 := by
    have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    simpa [phase] using (hr.mul_const Complex.I).cexp
  have hstar : HasDerivAt (fun t : ℝ => star (phase t : ℂ)) (-Complex.I) 0 := by
    have hr : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 0 := Complex.ofRealCLM.hasDerivAt
    simpa [phase, Complex.star_def, ← Complex.exp_conj] using (hr.mul_const (-Complex.I)).cexp
  simp_rw [relativeLinkAction_formula]
  rw [relativeLinkCharge,smul_sub]
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  let A := linkOrientation true
  let B := linkOrientation false
  change HasDerivAt (fun t : ℝ => (1:LinkAction) i j +
    ((phase t:ℂ)-1) * A i j + (star (phase t:ℂ)-1) * B i j)
    (Complex.I * A i j - Complex.I * B i j) 0
  simpa only [Pi.add_def, zero_add, neg_mul, sub_eq_add_neg] using!
    ((hasDerivAt_const (0:ℝ) ((1:LinkAction) i j)).add
    ((hphase.sub_const 1).mul_const (A i j))).add ((hstar.sub_const 1).mul_const (B i j))

theorem relativeLinkCharge_adjoint (X : LinkOperator) :
    act relativeLinkCharge Xᴴ = -(act relativeLinkCharge X)ᴴ := by
  simp [relativeLinkCharge, act_sub, linkOrientation, act_twoSided, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.fromBlocks_conjTranspose, Matrix.mul_assoc]

theorem relativeLinkCharge_conjugate_charge (X : LinkOperator) (y : ℝ)
    (h : act relativeLinkCharge X = (y : ℂ) • X) :
    act relativeLinkCharge Xᴴ = (-y : ℂ) • Xᴴ := by
  rw [relativeLinkCharge_adjoint, h, Matrix.conjTranspose_smul]
  simp
end
end PalomarChallenge.GaugeStatements

/-! G030. The actions in S.IV.2(v), S.IV.4(i) and S.IV.5(ii).
The group of a complete marked compression and the relative circle on the
retained sectors have different domains. Agreement is tested on both
marked orientations. The raw sector test is kept explicit. -/
namespace PalomarChallenge.GaugeStatements.Matched
open Part8Draft Part9Draft Part10Draft
open scoped Matrix InnerProductSpace
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

abbrev LinkedGroup := Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ
abbrev RecordGroup := Matrix.unitaryGroup RecordIndex ℂ

def circleRecord : unitary ℂ →* RecordGroup where
  toFun u := ⟨relativeRecordAction u, relativeRecordAction_unitary u⟩
  map_one' := by
    apply Subtype.ext
    have h : relativeLinkAction 1 = 1 := congrArg Subtype.val relativeLinkHom.map_one
    change recordLift (relativeLinkAction 1) = 1
    rw [h,recordLift_one]
  map_mul' u v := by
    apply Subtype.ext
    have h : relativeLinkAction (u*v) = relativeLinkAction u * relativeLinkAction v :=
      congrArg Subtype.val (relativeLinkHom.map_mul u v)
    change recordLift (relativeLinkAction (u*v)) = recordLift _ * recordLift _
    rw [h,recordLift_mul]

/-- One and the same record embedding realizes all the unitary actions
below in the completion ensemble without changing the initial compression. -/
def AllRecordUnitaries (I : Type) (S : ℕ → FiniteSupport I) : Prop := ∀ k,
  ∃ e : EuclideanSpace ℂ RecordIndex →ₗᵢ[ℂ] HSColumns I,
    (∀ x, compression (S k).space (e x) = 0) ∧ ∀ G : RecordGroup,
    ∃ (W : EuclideanSpace ℂ RecordIndex ≃ₗᵢ[ℂ] EuclideanSpace ℂ RecordIndex)
      (U : HSColumns I ≃ₗᵢ[ℂ] HSColumns I),
      (∀ x i, W x i = ((G : Operator RecordIndex) *ᵥ fun b => x b) i) ∧
      U ∈ completionEnsemble (S k).space (LinearIsometryEquiv.refl ℂ _) ∧
      ∀ x, U (e x) = e (W x)

theorem ambient (I : Type) [Infinite I] : AllRecordUnitaries I (realizedSupports I) := by
  intro k
  have positive : 0 < Module.finrank ℂ (realizedSupports I k).space := by
    rw [realizedSupports_rank]
    positivity
  obtain ⟨y,hy,hyS⟩ := exists_unit_orthogonal I (realizedSupports I k).space positive
  let e := (outerRight y hy).comp (finiteCoordinateEmbedding I RecordIndex)
  have he (x : EuclideanSpace ℂ RecordIndex) : e x ∈ (supportedColumns (realizedSupports I k).space)ᗮ :=
    outerRight_orthogonal _ y hyS _
  refine ⟨e,?_,?_⟩
  · intro x
    exact ((supportedColumns (realizedSupports I k).space).starProjection_apply_eq_zero_iff).mpr (he x)
  · intro G
    have hG : IsMatrixUnitary (G : Operator RecordIndex) :=
      ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩
    let W := matrixUnitaryIsometry (G : Operator RecordIndex) hG
    obtain ⟨U,hU,hmove⟩ := ambient_comparison_extension I (realizedSupports I k).space e he W
    exact ⟨W,U,matrixUnitaryIsometry_apply _ hG,hU,hmove⟩

/-- Ordered records before and after the first symbol of one continuation
has joined the history. The comparison is computed from the two inclusions. -/
def MatchedRecords (V : ParentDirections) (C : Operator RecordIndex) (A : LinkAction) : Prop :=
  ∀ k (j : Word k) (μ : Fin 4) n (η : Word n),
    let ℓ := appendWord (k:=k+1) (j,μ) n η
    let P := V (k+1+n) ℓ
    let F := route V k j (1+n) (appendWord (k:=1) ((),μ) n η)
    let H := route V (k+1) (j,μ) n η
    let T := linkStep V k j μ
    (inclusion P H)ᴴ * inclusion P F = T ∧
    C * inclusion P F = inclusion P F * inCoordinates F A ∧
    C * inclusion P H = inclusion P H * inCoordinates H A ∧
    inCoordinates H A * T = T * inCoordinates F A ∧
    ∀ c : TypeAt V (k+1+n) ℓ,
      inCoordinates H (linkedType c.val) * T = T * inCoordinates F (linkedType c.val) ∧
      (Commute (inCoordinates H A) (inCoordinates H (linkedType c.val)) ↔
       Commute (inCoordinates F A) (inCoordinates F (linkedType c.val)))

theorem records (V : ParentDirections) (hV : UnitaryDirections V)
    (C : Operator RecordIndex) (A : LinkAction)
    (h : ∀ k j, C * linkRecordInclusion (V k j) = linkRecordInclusion (V k j) * A) :
    MatchedRecords V C A := by
  intro k j μ n η ℓ P F H T
  refine ⟨overlap V hV k j μ n η _ (hV _ _),
    include_action P F (route_unitary V hV _ _ _ _) A C (h _ _),
    include_action P H (route_unitary V hV _ _ _ _) A C (h _ _),
    same_occurrence V hV k j μ n η A, ?_⟩
  intro c
  refine ⟨same_occurrence V hV k j μ n η _, ?_⟩
  exact (same_test (route_unitary V hV (k+1) (j,μ) n η) A _).trans
    (same_test (route_unitary V hV k j (1+n) (appendWord (k:=1) ((),μ) n η)) A _).symm

/-- S.IV.2(iv–v). The complete marked compression is taken in the
ternary bimodule. Stationarity on selected responses is tested separately. -/
structure MarkedComparison (V : ParentDirections) (s : Fin 4) where
  spatial : s ≠ 0
  complete : ∀ k j, MarkedComplete V k j s
  closed : Unit32 →* RecordGroup
  action : Unit32 →* LinkedGroup
  recording : ∀ k j G, (closed G).val * linkRecordInclusion (V k j) =
    linkRecordInclusion (V k j) * (action G).val
  transition : ∀ G, MatchedRecords V (closed G).val (action G).val
  matrix_action : ∀ G X,
    act (action G).val (linkUpper (markedMatrix s X)) =
      linkUpper (markedMatrix s (action32 G X))
  matrix_adjoint : ∀ G X,
    act (action G).val (linkLower (markedMatrix s X)ᴴ) =
      linkLower (markedMatrix s (action32 G X))ᴴ
  scalar_kernel : ∀ G, closed G = 1 ↔ ∃ u : unitary ℂ,
    G.1.val = (u : ℂ) • 1 ∧ G.2.val = (u : ℂ) • 1
  adjunction : ∀ G X, act (action G).val Xᴴ = (act (action G).val X)ᴴ

/-- S.IV.4(i). The same central circle acts on all retained types, with
its normalization checked on the marked matrices and their adjoints. -/
structure RetainedComparison {V : ParentDirections} {s : Fin 4}
    (M : MarkedComparison V s) where
  closed : unitary ℂ →* RecordGroup
  action : unitary ℂ →* LinkedGroup
  charge : LinkAction
  inclusion : ∀ k j, (linkRecordInclusion (V k j))ᴴ * linkRecordInclusion (V k j) = 1
  forward_record : ∀ k j, linkRecordInclusion (V k j) * linkInsertion true =
    recordRightBridge (V k j) * sourceInclusion (V k j)
  reverse_record : ∀ k j, linkRecordInclusion (V k j) * linkInsertion false =
    recordLeftBridge (V k j) * sourceInclusion (V k j)
  recording : ∀ k j u, (closed u).val * linkRecordInclusion (V k j) =
    linkRecordInclusion (V k j) * (action u).val
  transition : ∀ k j μ u, (action u).val * linkStep V k j μ =
    linkStep V k j μ * (action u).val
  histories : ∀ u, MatchedRecords V (closed u).val (action u).val
  retained : ∀ k j u, Commute (action u).val (linkedType (typeSupport V k j))
  normalize_upper : ∀ u X, act (action u).val (linkUpper (markedMatrix s X)) =
    act (M.action (relativeElement u)).val (linkUpper (markedMatrix s X))
  normalize_lower : ∀ u X, act (action u).val (linkLower (markedMatrix s X)ᴴ) =
    act (M.action (relativeElement u)).val (linkLower (markedMatrix s X)ᴴ)
  forward : ∀ u X, act (action u).val (linkUpper X) = linkUpper ((u : ℂ) • X)
  reverse : ∀ u X, act (action u).val (linkLower Xᴴ) = linkLower (((u : ℂ) • X)ᴴ)
  neutral : ∀ k j u, IsNeutral V k j (action u).val
  neutral_center : ∀ k j u N, IsNeutral V k j N → Commute (action u).val N
  generator : HasDerivAt (fun t : ℝ => (action (phase t)).val) (Complex.I • charge) 0
  hermitian : charge.IsHermitian
  sectors : ∀ k j (c : TypeAt V k j), Commute charge (linkedType c.val)
  charge_resolution : ∀ k j (c : TypeAt V k j) (y : ℝ), ∃! P : LinkAction,
    IsProjection P ∧ ∀ x : (LinkIndex × LinkIndex) → ℂ,
      P *ᵥ x = x ↔ linkedType c.val *ᵥ x = x ∧ charge *ᵥ x = (y : ℂ) • x
  conjugate_charge : ∀ X (y : ℝ), act charge X = (y : ℂ) • X →
    act charge Xᴴ = (-y : ℂ) • Xᴴ

def retainedFor {V : ParentDirections} (hV : UnitaryDirections V)
    {s : Fin 4} (M : MarkedComparison V s) : RetainedComparison M where
  closed := circleRecord
  action := relativeLinkHom
  charge := relativeLinkCharge
  inclusion k j := linkRecordInclusion_gram _ (hV k j)
  forward_record k j := linkRecord_forward _ (hV k j)
  reverse_record k j := linkRecord_reverse _ (hV k j)
  recording := relativeRecordAction_recording V hV
  transition := relativeLinkAction_transition V
  histories u := records V hV _ _ (fun k j => relativeRecordAction_recording V hV k j u)
  retained k j u := relativeLinkAction_linkedType u (typeSupport V k j)
  normalize_upper u X := (relativeLinkAction_marked u s X).trans
    (M.matrix_action (relativeElement u) X).symm
  normalize_lower u X := by
    rw [M.matrix_adjoint]
    change act (relativeLinkAction u) (linkLower (markedMatrix s X)ᴴ) = _
    rw [relativeLinkAction_lower_adjoint]
    simp [markedMatrix,action32,relativeElement,scalarPhaseUnitary,Matrix.smul_mul,Matrix.mul_smul]
  forward := relativeLinkAction_upper
  reverse := relativeLinkAction_lower_adjoint
  neutral := relativeLinkAction_neutral V
  neutral_center := relativeLinkAction_neutral_center V
  generator := relativeLinkCharge_generator
  hermitian := relativeLinkCharge_hermitian
  sectors _ _ c := relativeLinkCharge_linkedType c.val
  charge_resolution k j := linked_charge_resolution V k j relativeLinkCharge
  conjugate_charge := relativeLinkCharge_conjugate_charge

/-- One closed representation for every path of the same stationary
direction. Its realization uses both original Pauli recording columns. -/
def comparisonFor (V : ParentDirections) (hV : UnitaryDirections V)
    (hconst : ∀ k j, V k j = V 0 ()) (s : Fin 4) (hs : s ≠ 0)
    (hc : ∀ k j, MarkedComplete V k j s) : MarkedComparison V s := by
  let ρ := markedRecordingSource s hs (V 0 ()) (hV 0 ())
  have h (k : ℕ) (j : Word k) (G : Unit32) :
      (closedRecordHom ρ G).val * linkRecordInclusion (V k j) =
        linkRecordInclusion (V k j) * (markedLinkRepresentation s hs G).val := by
    rw [hconst k j]
    have e := common_recording ρ V hV 0 () G
    unfold ρ at *
    rw [markedRecordingSource_at_parent] at e
    exact e
  exact {
    spatial := hs
    complete := hc
    closed := closedRecordHom ρ
    action := markedLinkRepresentation s hs
    recording := h
    transition := fun G => records V hV _ _ (fun k j => h k j G)
    matrix_action := markedLinkRepresentation_matrix_action s hs
    matrix_adjoint := markedLinkRepresentation_matrix_adjoint s hs
    scalar_kernel := markedRecordingSource_closed_kernel s hs (V 0 ()) (hV 0 ())
    adjunction := markedLinkRepresentation_adjunction s hs
  }
end
end PalomarChallenge.GaugeStatements.Matched

/-! S.IV.4(i), S.IV.5(ii): one recorded action in both history descriptions.
The branch and filter argument adapts ActualHistorySymmetryMatch and
ActualHistoryCommonLift from the independent enumeration. The marked action
is the full coordinate action at its specified occurrence. The relative circle
also passes the stationary test on all the actual sectors. -/
namespace GaugeHistory
open BoundaryV2 ChallengeIV PartV3ClosedEntanglement
open PartVCarrierDilationMatch PartVCarrierHistory PartVRegionalCount
open PalomarChallenge.GaugeStatements
open PalomarChallenge.Part8Draft (RecordIndex)
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 12000

variable {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def receiving (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) : Matrix.unitaryGroup (σ × κ) ℂ :=
  ⟨liftCarrier (σ:=σ) ((F μ*S*(F μ)⁻¹):Operator κ),liftCarrier_unitary (σ:=σ) (F μ*S*(F μ)⁻¹)⟩

def incoming (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) : Operator (Fin 4 × (σ × κ)) :=
  incomingComparison V (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ)))

theorem incoming_unitary (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) : IsMatrixUnitary (incoming (σ:=σ) V F S) :=
  incomingComparison_unitary V (receiving (σ:=σ) F S)

def selectedFilter (μ : Fin 4) (x : σ → EventPoint) : Operator (Fin 4 × (σ × κ)) :=
  Matrix.single μ μ 1 ⊗ₖ zeroEvent (κ:=κ) x

omit [Fintype σ] [Fintype κ] in
theorem filter_as_record (μ : Fin 4) (x : σ → EventPoint) :
    selectedFilter (κ:=κ) μ x=
      recordOperator (fun ν : Fin 4 => if ν=μ then zeroEvent (κ:=κ) x else 0) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases ha : a=μ <;> by_cases hb : b=μ <;> by_cases hab : a=b <;>
    simp_all [selectedFilter,recordOperator,Matrix.kroneckerMap_apply,Matrix.single_apply] <;> aesop

theorem control_event_commutes (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (x : σ → EventPoint) :
    Commute (control (fun ν => (receiving (σ:=σ) F S ν:Operator (σ × κ))))
      (selectedFilter (κ:=κ) μ x) := by
  change recordOperator (fun ν => (receiving (σ:=σ) F S ν:Operator (σ × κ)))*_=
    _*recordOperator (fun ν => (receiving (σ:=σ) F S ν:Operator (σ × κ)))
  rw [filter_as_record,record_mul,record_mul]
  congr 1
  funext ν
  by_cases h : ν=μ
  · rw [ite_eq_left h]
    exact (PartVIncidentInteraction.origin_commutes x
      ((F ν*S*(F ν)⁻¹):Operator κ)).symm
  · rw [ite_eq_right h,Matrix.mul_zero,Matrix.zero_mul]

def incomingFilter (V : U4) (μ : Fin 4) (x : σ → EventPoint) :
    Operator (Fin 4 × (σ × κ)) :=
  adjointAction (pauliDirection V ⊗ₖ (1:Operator (σ × κ)))ᴴ
    (selectedFilter (κ:=κ) μ x)

private theorem pull_commute {ι : Type} [Fintype ι] [DecidableEq ι]
    {B A P : Operator ι} (hB : B*Bᴴ=1) (h : Commute A P) :
    Commute (Bᴴ*A*B) (Bᴴ*P*B) := by
  change _ * _ = _ * _
  simp only [Matrix.mul_assoc,← Matrix.mul_assoc B Bᴴ, hB,Matrix.one_mul]
  rw [← Matrix.mul_assoc A P, h.eq,Matrix.mul_assoc]

theorem incoming_event_commutes (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (x : σ → EventPoint) :
    Commute (incoming (σ:=σ) V F S) (incomingFilter V μ x) := by
  unfold incoming incomingComparison incomingFilter adjointAction
  rw [Matrix.conjTranspose_conjTranspose]
  exact pull_commute (PartVCarrierDilationMatch.window_unitary (κ:=σ × κ) V).2
    (control_event_commutes F S μ x)

theorem coherent_blocks_match (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (R : Operator (Fin 4 × (σ × κ))) (μ ν : Fin 4) :
    (pauliBranch V μ ⊗ₖ (1:Operator (σ × κ)))*
      adjointAction (incoming (σ:=σ) V F S) R*
        (pauliBranch V ν ⊗ₖ (1:Operator (σ × κ)))ᴴ=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
        ((receiving (σ:=σ) F S μ:Operator (σ × κ))*block (aligned V R) μ ν*
          (receiving (σ:=σ) F S ν:Operator (σ × κ))ᴴ) :=
  matching_all_blocks V (fun ν => (receiving (σ:=σ) F S ν:Operator (σ × κ))) R μ ν

open PalomarChallenge.RecordLift

def ambient (F : Fin 4 → Matrix.unitaryGroup κ ℂ) (S : Matrix.unitaryGroup κ ℂ) :
    Operator (Fin 4 × (Fin 4 × (σ × κ))) :=
  lift (PartVForcedIncomingRestriction.receivingMap (κ:=σ × κ))
    (control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))))

theorem ambient_unitary (F : Fin 4 → Matrix.unitaryGroup κ ℂ) (S : Matrix.unitaryGroup κ ℂ) :
    IsMatrixUnitary (ambient (σ:=σ) F S) :=
  lift_unitary _ PartVForcedIncomingRestriction.receivingMap_gram _
    (control_unitary (receiving (σ:=σ) F S))

theorem same_lift (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) :
    lift (PartV3ClosedEntanglement.column (κ:=σ × κ) V)
      (incoming (σ:=σ) V F S)=ambient F S := by
  let B := pauliDirection V ⊗ₖ (1:Operator (σ × κ))
  have hB : IsMatrixUnitary B := PartVCarrierDilationMatch.window_unitary (κ:=σ × κ) V
  have hm : incoming (σ:=σ) V F S*Bᴴ=
      Bᴴ*control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))) := by
    change (Bᴴ*control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ)))*B)*Bᴴ=_
    simp only [Matrix.mul_assoc,hB.2,Matrix.mul_one]
  have he := same_lift_of_matched_frames
    (PartVForcedIncomingRestriction.receivingMap (κ:=σ × κ)) Bᴴ
    (control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))))
    (incoming (σ:=σ) V F S) (isMatrixUnitary_adjoint hB) hm
  rw [PartV3ClosedEntanglement.column_eq]
  simpa only [B,PartVForcedIncomingRestriction.receivingMap,ambient,
    Matrix.conjTranspose_conjTranspose] using he

theorem both_inclusions (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) :
    ambient (σ:=σ) F S*PartV3ClosedEntanglement.column V=
      PartV3ClosedEntanglement.column V*incoming (σ:=σ) V F S ∧
    ambient (σ:=σ) F S*PartVForcedIncomingRestriction.receivingMap=
      PartVForcedIncomingRestriction.receivingMap*
        control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))) := by
  constructor
  · rw [← same_lift V F S]
    exact lift_column _ (column_gram V) _
  · exact lift_column _ PartVForcedIncomingRestriction.receivingMap_gram _

theorem incoming_filter_forced (V : U4) (μ : Fin 4) (x : σ → EventPoint) :
    incomingFilter (κ:=κ) V μ x=
      PartVForcedIncomingRestriction.incoming V (selectedFilter (κ:=κ) μ x) := by
  rw [PartVForcedIncomingRestriction.incoming_formula]
  rfl

theorem same_event_projection (V : U4) (μ : Fin 4) (x : σ → EventPoint) :
    complete V (incomingFilter (κ:=κ) V μ x)=
      PartVForcedIncomingRestriction.receivingOutput (selectedFilter (κ:=κ) μ x) := by
  rw [incoming_filter_forced,PartVForcedIncomingRestriction.complete_restriction]

/-- Simultaneous matching of the dilation, its event test and every coherent block. -/
def MatchedHistory (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (x : σ → EventPoint) : Prop :=
  let A := ambient (σ:=σ) F S
  let I := incoming (σ:=σ) V F S
  let U := fun μ => (receiving (σ:=σ) F S μ : Operator (σ × κ))
  IsMatrixUnitary A ∧ IsMatrixUnitary I ∧
    A*column V=column V*I ∧
    A*PartVForcedIncomingRestriction.receivingMap =
      PartVForcedIncomingRestriction.receivingMap * PartVCarrierDilationMatch.control U ∧
    (∀ μ, Commute (PartVCarrierDilationMatch.control U) (selectedFilter μ x) ∧ Commute I (incomingFilter V μ x) ∧
      complete V (incomingFilter (κ:=κ) V μ x) =
        PartVForcedIncomingRestriction.receivingOutput (selectedFilter (κ:=κ) μ x)) ∧
    ∀ (R : Operator (Fin 4 × (σ × κ))) (μ ν : Fin 4),
      (pauliBranch V μ ⊗ₖ (1:Operator (σ × κ))) *
        adjointAction I R * (pauliBranch V ν ⊗ₖ (1:Operator (σ × κ)))ᴴ =
        Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
          (U μ * block (aligned V R) μ ν * (U ν)ᴴ)

theorem matched_history (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (x : σ → EventPoint) :
    MatchedHistory V F S x :=
  ⟨ambient_unitary F S,incoming_unitary V F S,(both_inclusions V F S).1,
    (both_inclusions V F S).2,fun μ => ⟨control_event_commutes F S μ x,
      incoming_event_commutes V F S μ x,same_event_projection V μ x⟩,
    coherent_blocks_match V F S⟩

open PalomarChallenge (ParentDirections UnitaryDirections sourceWindowFamily wordSourceEquiv
  Unit32 childWindow_unitary)

/-- The actual step of the given family, before selecting a Kraus component. -/
def direction (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : PalomarChallenge.Word k) : U4 :=
  PartVPropagation.parent (sourceWindowFamily V hV) k (wordSourceEquiv k j)

/-- Use the two columns of the same recorded dilation to express the
branch adjoint action on the two linking orientations. -/
def branchFrame (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : PalomarChallenge.Word k) (μ : Fin 4) :
    Matrix.unitaryGroup RecordIndex ℂ :=
  ⟨lift (linkRecordInclusion (V k j)) (linkStep V k j μ),
    lift_unitary _ (linkRecordInclusion_gram _ (hV k j)) _
      (linkBasis_unitary _ (childWindow_unitary V hV k j μ))⟩

theorem frame_column (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : PalomarChallenge.Word k) (μ : Fin 4) :
    (branchFrame V hV k j μ).val * linkRecordInclusion (V k j) =
      linkRecordInclusion (V k j) * linkStep V k j μ :=
  lift_column _ (linkRecordInclusion_gram _ (hV k j)) _

/-- The same linked occurrence, now in the coordinates of each actual branch. -/
def RecordedMatch (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : PalomarChallenge.Word k) (S : Matrix.unitaryGroup RecordIndex ℂ)
    (B : LinkAction) (x : σ → EventPoint) : Prop :=
  let F := branchFrame V hV k j
  let C := linkRecordInclusion (V k j)
  S.val*C = C*B ∧
  (∀ μ, (F μ*S*(F μ)⁻¹).val * (C*linkStep V k j μ) =
    (C*linkStep V k j μ) * B) ∧
  MatchedHistory (direction V hV k j) F S x

theorem recorded_match (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : PalomarChallenge.Word k) (S : Matrix.unitaryGroup RecordIndex ℂ)
    (B : LinkAction) (x : σ → EventPoint)
    (h : S.val * linkRecordInclusion (V k j) = linkRecordInclusion (V k j) * B) :
    RecordedMatch V hV k j S B x := by
  refine ⟨h,?_,matched_history _ _ _ _⟩
  intro μ
  let F := branchFrame V hV k j μ
  have he : (F*S*F⁻¹).val * F.val = F.val * S.val := by
    change ((F*S*F⁻¹)*F).val = (F*S).val
    rw [mul_assoc,inv_mul_cancel,mul_one]
  rw [← frame_column V hV k j μ,← Matrix.mul_assoc,he,
    Matrix.mul_assoc,h,← Matrix.mul_assoc]

/-- S.IV.2(v) full coordinate action at the selected occurrence, tested
through the Pauli dilation with an arbitrary history event map. -/
theorem marked_history (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : PalomarChallenge.Word k) (s : Fin 4) (hs : s ≠ 0)
    (G : Unit32) (x : σ → EventPoint) :
    RecordedMatch V hV k j
      (closedRecordHom (markedRecordingSource s hs (V k j) (hV k j)) G)
      (markedLinkRepresentation s hs G).val x := by
  apply recorded_match
  have h := common_recording (markedRecordingSource s hs (V k j) (hV k j)) V hV k j G
  rw [markedRecordingSource_at_parent] at h
  exact h

def circle (u : unitary ℂ) : Matrix.unitaryGroup RecordIndex ℂ :=
  ⟨relativeRecordAction u,relativeRecordAction_unitary u⟩

/-- Every relative action passes the same coherent test and is central in
the neutral commutant, without a branch-specific choice of symmetry. -/
theorem circle_history (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : PalomarChallenge.Word k) (u : unitary ℂ) (x : σ → EventPoint) :
    RecordedMatch V hV k j (circle u) (relativeLinkAction u) x ∧
    IsNeutral V k j (relativeLinkAction u) ∧
    ∀ N, IsNeutral V k j N → Commute (relativeLinkAction u) N :=
  ⟨recorded_match V hV k j _ _ x (relativeRecordAction_recording V hV k j u),
    relativeLinkAction_neutral V k j u,relativeLinkAction_neutral_center V k j u⟩

/-- The relative circle and the relative element of the marked action agree
on both orientations of the marked occurrence. This asserts no equality
on the complement of those orientations. -/
theorem marked_agreement (s : Fin 4) (hs : s ≠ 0) (u : unitary ℂ)
    (X : PalomarChallenge.Matrix32) :
    let B := (markedLinkRepresentation s hs (relativeElement u)).val
    PalomarChallenge.act B (PalomarChallenge.GaugeStatements.linkUpper (markedMatrix s X)) =
      PalomarChallenge.act (relativeLinkAction u) (PalomarChallenge.GaugeStatements.linkUpper (markedMatrix s X)) ∧
    PalomarChallenge.act B (linkLower (markedMatrix s X)ᴴ) =
      PalomarChallenge.act (relativeLinkAction u) (linkLower (markedMatrix s X)ᴴ) := by
  constructor
  · exact (markedLinkRepresentation_matrix_action s hs (relativeElement u) X).trans
      (relativeLinkAction_marked u s X).symm
  · have hm : markedMatrix s (PalomarChallenge.action32 (relativeElement u) X) =
        (u : ℂ) • markedMatrix s X := by
      simp [markedMatrix,PalomarChallenge.action32,relativeElement,scalarPhaseUnitary,
        Matrix.smul_mul,Matrix.mul_smul]
    rw [markedLinkRepresentation_matrix_adjoint,relativeLinkAction_lower_adjoint,hm]

/-- Both actions use the same branch coordinates and the same Pauli–Fourier
event filter. Only the relative symmetry is asserted to be neutral. -/
theorem fourier_match (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : PalomarChallenge.Word k) (s : Fin 4) (hs : s ≠ 0)
    (G : Unit32) (u : unitary ℂ) (L : ℕ) (a : PauliFourierAmplitude L) :
    let x := pauliFourierEventPosition L a
    RecordedMatch V hV k j
      (closedRecordHom (markedRecordingSource s hs (V k j) (hV k j)) G)
      (markedLinkRepresentation s hs G).val x ∧
    RecordedMatch V hV k j (circle u) (relativeLinkAction u) x ∧
    IsNeutral V k j (relativeLinkAction u) ∧
    ∀ N, IsNeutral V k j N → Commute (relativeLinkAction u) N :=
  ⟨marked_history V hV k j s hs G _, circle_history V hV k j u _⟩
end
end GaugeHistory

/-! The two Pauli columns belong to a single dilation. Lift a unitary on
their direct sum to a unitary on the original sixteen-dimensional record
before passing to conjugation on its operator algebra. -/
namespace PalomarChallenge.GaugeStatements.Moving
open Part8Draft Part9Draft Part10Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Act as T on the represented column space, and as the identity on
its orthogonal complement. -/
def recordUnitary (P : WindowOperator) (T : LinkOperator) : Operator (Fin 4 × Fin 4) :=
  RecordLift.lift (linkPauliColumn P) T

theorem recordUnitary_column (P : WindowOperator) (hp : IsMatrixUnitary P) (T : LinkOperator) :
    recordUnitary P T * linkPauliColumn P = linkPauliColumn P * T :=
  RecordLift.lift_column _ (linkPauliColumn_gram P hp) T

theorem recordUnitary_unitary (P : WindowOperator) (hp : IsMatrixUnitary P)
    (T : LinkOperator) (ht : IsMatrixUnitary T) : IsMatrixUnitary (recordUnitary P T) :=
  RecordLift.lift_unitary _ (linkPauliColumn_gram P hp) T ht

/-- Conjugation agrees simultaneously on every link operator, including both
diagonal blocks and both off-diagonal orientations. -/
theorem recordUnitary_conjugation (P : WindowOperator) (hp : IsMatrixUnitary P)
    (T : LinkOperator) : barred (recordUnitary P T) * linkRecordInclusion P =
      linkRecordInclusion P * barred T := by
  change barred (recordUnitary P T) * PartVSourceInclusion.operatorLift (linkPauliColumn P) =
    PartVSourceInclusion.operatorLift (linkPauliColumn P) * barred T
  rw [← operatorLift_barred, ← operatorLift_barred T,
    ← PartVSourceInclusion.operatorLift_mul, ← PartVSourceInclusion.operatorLift_mul,
    recordUnitary_column P hp T]

theorem closed_conjugation (P : WindowOperator) (hp : IsMatrixUnitary P)
    (T : LinkOperator) (ht : IsMatrixUnitary T) :
    ∃ U : Operator (Fin 4 × Fin 4), IsMatrixUnitary U ∧
      barred U * linkRecordInclusion P = linkRecordInclusion P * barred T :=
  ⟨recordUnitary P T, recordUnitary_unitary P hp T ht, recordUnitary_conjugation P hp T⟩

/-- The same extension preserves identity and composition for the whole group. -/
def recordUnitaryHom (P : WindowOperator) (hp : IsMatrixUnitary P) :
    Matrix.unitaryGroup LinkIndex ℂ →* Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ where
  toFun T := ⟨recordUnitary P T.val, recordUnitary_unitary P hp T.val
    ⟨Unitary.coe_star_mul_self T, Unitary.coe_mul_star_self T⟩⟩
  map_one' := by
    apply Subtype.ext
    exact RecordLift.lift_one (linkPauliColumn P)
  map_mul' T S := by
    apply Subtype.ext
    exact (RecordLift.lift_mul _ (linkPauliColumn_gram P hp) T.val S.val).symm

theorem recordUnitaryHom_conjugation (P : WindowOperator) (hp : IsMatrixUnitary P)
    (T : Matrix.unitaryGroup LinkIndex ℂ) :
    barred (recordUnitaryHom P hp T).val * linkRecordInclusion P =
      linkRecordInclusion P * barred T.val :=
  recordUnitary_conjugation P hp T.val
end
end PalomarChallenge.GaugeStatements.Moving
namespace PalomarChallenge.GaugeStatements.Moving
open Part8Draft Part9Draft Part10Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

/-- Lift the two marked unitary factors on the two window copies.
The complement of their five columns is fixed on the vector space. -/
def pairHom (s : Fin 4) (hs : s ≠ 0) : Unit32 →* Matrix.unitaryGroup LinkIndex ℂ where
  toFun G := ⟨RecordLift.lift (markedLinkColumn s) (markedLinkPair G),
    RecordLift.lift_unitary _ (markedLinkColumn_gram s hs) _ (markedLinkPair_unitary G)⟩
  map_one' := by
    apply Subtype.ext
    change RecordLift.lift _ (markedLinkPair 1) = 1
    rw [markedLinkPair_one,RecordLift.lift_one]
  map_mul' G H := by
    apply Subtype.ext
    change RecordLift.lift _ (markedLinkPair (G*H)) = _ * _
    rw [markedLinkPair_mul]
    exact (RecordLift.lift_mul _ (markedLinkColumn_gram s hs) _ _).symm

theorem pair_column (s : Fin 4) (hs : s ≠ 0) (G : Unit32) :
    (pairHom s hs G).val * markedLinkColumn s = markedLinkColumn s * markedLinkPair G :=
  RecordLift.lift_column _ (markedLinkColumn_gram s hs) _

/-- The same unitary acts on both orientations by conjugation. -/
theorem pair_carrier (s : Fin 4) (hs : s ≠ 0) (G : Unit32) (X : Operator MarkedLinkIndex) :
    let C := markedLinkColumn s
    let B := markedLinkPair G
    act (barred (pairHom s hs G).val) (C * X * Cᴴ) = C * (B * X * Bᴴ) * Cᴴ := by
  have hc := pair_column s hs G
  have hd := congrArg Matrix.conjTranspose hc
  simp only [Matrix.conjTranspose_mul] at hd
  dsimp only
  rw [barred_apply,adjointAction]
  simp only [Matrix.mul_assoc,hd]
  rw [← Matrix.mul_assoc, hc]
  simp only [Matrix.mul_assoc]

theorem pair_upper (s : Fin 4) (hs : s ≠ 0) (G : Unit32) (X : Matrix32) :
    act (barred (pairHom s hs G).val) (linkUpper (markedMatrix s X)) =
      linkUpper (markedMatrix s (action32 G X)) := by
  simpa [markedLinkColumn,markedLinkPair,markedMatrix,linkUpper,action32,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_conjTranspose] using
    pair_carrier s hs G (Matrix.fromBlocks 0 X 0 0)

theorem pair_lower (s : Fin 4) (hs : s ≠ 0) (G : Unit32) (X : Matrix32) :
    act (barred (pairHom s hs G).val) (linkLower (markedMatrix s X)ᴴ) =
      linkLower (markedMatrix s (action32 G X))ᴴ := by
  simpa [markedLinkColumn,markedLinkPair,markedMatrix,linkLower,action32,Matrix.conjTranspose_mul,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_conjTranspose,Matrix.mul_assoc] using
    pair_carrier s hs G (Matrix.fromBlocks 0 0 Xᴴ 0)

/-- The kernel on the marked upper block. It is the same on the adjoint block. -/
theorem pair_kernel (s : Fin 4) (hs : s ≠ 0) (G : Unit32) :
    (∀ X, act (barred (pairHom s hs G).val) (linkUpper (markedMatrix s X)) =
      linkUpper (markedMatrix s X)) ↔
      ∃ u : unitary ℂ, G.1.val = (u : ℂ) • 1 ∧ G.2.val = (u : ℂ) • 1 := by
  have inj : Function.Injective (fun X => linkUpper (markedMatrix s X)) := by
    intro X Y h
    have eq : markedMatrix s X = markedMatrix s Y := by
      ext i j
      exact congrArg (fun M : LinkOperator => M (Sum.inl i) (Sum.inr j)) h
    have q := congrArg (fun A : WindowOperator => spatialEmbeddingᴴ * A * markedRight s) eq
    simp only [markedMatrix, Matrix.mul_assoc, markedRight_gram s hs, Matrix.mul_one] at q
    simp only [← Matrix.mul_assoc, spatialEmbedding_spec.1, Matrix.one_mul] at q
    exact q
  rw [show (∀ X, act (barred (pairHom s hs G).val) (linkUpper (markedMatrix s X)) =
      linkUpper (markedMatrix s X)) ↔ ∀ X, action32 G X = X from
        forall_congr' (fun X => by rw [pair_upper]; exact inj.eq_iff)]
  have fixed := ChallengeIV.rectangularAction_fixed_iff_diagonalScalar G.1 G.2
  constructor
  · intro h
    obtain ⟨z,hz,hL,hR⟩ := fixed.mp h
    exact ⟨⟨z,Unitary.mem_iff_star_mul_self.mpr hz⟩,hL,hR⟩
  · rintro ⟨u,hu,hv⟩
    exact fixed.mpr ⟨(u : ℂ),Unitary.coe_star_mul_self u,hu,hv⟩
end
end PalomarChallenge.GaugeStatements.Moving
namespace PalomarChallenge.GaugeStatements.Moving
open Part8Draft Part9Draft Part10Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- Same two orientations of a single window unitary. -/
def doubleWindow (U : WindowOperator) : LinkOperator := sourceLinkPair U U

theorem transport_product (T : LinkOperator) (hT : IsMatrixUnitary T)
    (U V : LinkOperator) :
    adjointAction T (U * V) = adjointAction T U * adjointAction T V := by
  simp only [adjointAction,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Tᴴ T, hT.1, Matrix.one_mul]

theorem transport_loop (T : LinkOperator) (hT : IsMatrixUnitary T)
    (U V : LinkOperator) :
    plaquette (adjointAction T U) (adjointAction T V) = adjointAction T (plaquette U V) := by
  rw [plaquette,plaquette,transport_product T hT,transport_product T hT,transport_product T hT]
  simp only [adjointAction, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- Form the defect from the transformed windows themselves. -/
theorem commute_defect (T : LinkOperator) (hT : IsMatrixUnitary T)
    (U V : LinkOperator) :
    plaquetteDefect (adjointAction T U) (adjointAction T V) * barred T =
    barred T * plaquetteDefect U V := by
  have hloop : adjointAction T (plaquette U V) * T = T * plaquette U V := by
    rw [adjointAction, Matrix.mul_assoc, hT.1,Matrix.mul_one]
  rw [plaquetteDefect,plaquetteDefect,transport_loop T hT,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,PalomarChallenge.barred_mul,PalomarChallenge.barred_mul,hloop]

theorem original_upper (U V X : WindowOperator) :
    act (plaquetteDefect (doubleWindow U) (doubleWindow V)) (linkUpper X) =
      linkUpper (act (plaquetteDefect U V) X) := by
  rw [plaquetteDefect,plaquetteDefect,act_sub,act_sub,act_one,act_one,barred_apply,barred_apply]
  simp [adjointAction,plaquette,linkUpper,doubleWindow,sourceLinkPair,
    Matrix.fromBlocks_multiply,Matrix.fromBlocks_conjTranspose]
  ext (i|i) (j|j) <;> simp

/-- For G in the full group, compute the transformed action of every actual
defect on the marked inputs. This compares two coordinate descriptions. -/
theorem actual_defect (s : Fin 4) (hs : s ≠ 0) (G : Unit32)
    (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) (X : Matrix32) :
    let T := (pairHom s hs G).val
    let B := fun i => adjointAction T (doubleWindow (childWindow V k j i))
    act (plaquetteDefect (B μ) (B ν)) (linkUpper (markedMatrix s (action32 G X))) =
      act (barred T) (linkUpper (act (windowDefect V k j μ ν) (markedMatrix s X))) := by
  intro T B
  have ht : IsMatrixUnitary T := ⟨Unitary.coe_star_mul_self _,Unitary.coe_mul_star_self _⟩
  rw [← pair_upper s hs G X, ← act_mul,commute_defect T ht,act_mul,original_upper]
  rfl

/-- The complete record realizes every pair by a single unitary. -/
def closedPair (P : WindowOperator) (hp : IsMatrixUnitary P) (s : Fin 4) (hs : s ≠ 0) :=
  (recordUnitaryHom P hp).comp (pairHom s hs)

theorem closed_record (P : WindowOperator) (hp : IsMatrixUnitary P)
    (s : Fin 4) (hs : s ≠ 0) (G : Unit32) :
    barred (closedPair P hp s hs G).val * linkRecordInclusion P =
      linkRecordInclusion P * barred (pairHom s hs G).val :=
  recordUnitaryHom_conjugation P hp _

/-- Both sides of the transformed defect identity in the actual Pauli record. -/
theorem recorded_defect (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (s : Fin 4) (hs : s ≠ 0) (G : Unit32)
    (μ ν : Fin 4) (X : Matrix32) :
    let T := (pairHom s hs G).val
    let B := fun i => adjointAction T (doubleWindow (childWindow V k j i))
    let C := linkRecordInclusion (V k j)
    let U := (closedPair (V k j) (hV k j) s hs G).val
    C *ᵥ vec (act (plaquetteDefect (B μ) (B ν)) (linkUpper (markedMatrix s (action32 G X)))) =
    barred U *ᵥ (C *ᵥ vec (linkUpper (act (windowDefect V k j μ ν) (markedMatrix s X)))) := by
  intro T B C U
  have e : barred U * C = C * barred T := closed_record _ _ s hs G
  rw [actual_defect s hs G V k j μ ν X, Matrix.mulVec_mulVec,e, ← Matrix.mulVec_mulVec]
  rfl
end
end PalomarChallenge.GaugeStatements.Moving
namespace PalomarChallenge.GaugeStatements.Moving
open Part8Draft Part9Draft Part10Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

/-- The new child windows are generated by the same Pauli conjugation rule
on the two linking orientations, expressed in the new coordinates. -/
theorem advance_basis (T : LinkOperator) (hT : IsMatrixUnitary T)
    (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :
    adjointAction T (doubleWindow (childWindow V k j μ)) =
      adjointAction (adjointAction T (doubleWindow (windowLeft μ)))
        (adjointAction T (doubleWindow (V k j))) := by
  have eq : doubleWindow (childWindow V k j μ) =
      doubleWindow (windowLeft μ) * doubleWindow (V k j) * (doubleWindow (windowLeft μ))ᴴ := by
    simp [childWindow,doubleWindow,sourceLinkPair,
      Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]
  rw [eq,transport_product T hT,transport_product T hT]
  simp only [adjointAction,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- A corner is specified by its left and right supports. Under a change of
coordinates the new corner acts on the transformed operator. -/
theorem corner_change (T : LinkOperator) (hT : IsMatrixUnitary T)
    (L R : LinkOperator) :
    twoSided (adjointAction T L) (adjointAction T R) * barred T =
      barred T * twoSided L R := by
  change BoundaryV2.twoSided (adjointAction T L) (adjointAction T R) *
    BoundaryV2.twoSided T Tᴴ = BoundaryV2.twoSided T Tᴴ * BoundaryV2.twoSided L R
  rw [BoundaryV2.twoSided_mul,BoundaryV2.twoSided_mul]
  have l : adjointAction T L * T = T * L := by
    rw [adjointAction,Matrix.mul_assoc,hT.1,Matrix.mul_one]
  have r : Tᴴ * adjointAction T R = R * Tᴴ := by
    rw [adjointAction,← Matrix.mul_assoc,← Matrix.mul_assoc,hT.1,Matrix.one_mul]
  rw [l,r]

/-- The complete transition between two ordered corners, including the
defect obtained from the two real child directions. -/
theorem ordered_transition (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4)
    (T : LinkOperator) (hT : IsMatrixUnitary T)
    (L R L' R' : LinkOperator) :
    let B := fun i => doubleWindow (childWindow V k j i)
    let A := adjointAction T
    twoSided (A L) (A R) * plaquetteDefect (A (B μ)) (A (B ν)) *
        twoSided (A L') (A R') * barred T =
      barred T * (twoSided L R * plaquetteDefect (B μ) (B ν) * twoSided L' R') := by
  intro B A
  rw [Matrix.mul_assoc _ (twoSided (A L') (A R')),corner_change T hT,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ (plaquetteDefect _ _),commute_defect T hT,
    ← Matrix.mul_assoc,corner_change T hT]
  simp only [Matrix.mul_assoc]
end
end PalomarChallenge.GaugeStatements.Moving
namespace PalomarChallenge.GaugeStatements.Moving
open Part8Draft Part9Draft Part10Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 340000
set_option maxRecDepth 6000

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def matrixRecord (P : WindowOperator) (s : Fin 4) : Matrix32 →ₗ[ℂ] (RecordIndex → ℂ) where
  toFun X := linkRecordInclusion P *ᵥ vec (linkUpper (markedMatrix s X))
  map_add' X Y := by
    have he : vec (linkUpper (markedMatrix s (X+Y))) =
        vec (linkUpper (markedMatrix s X)) + vec (linkUpper (markedMatrix s Y)) := by
      funext ⟨i,j⟩
      cases i <;> cases j <;> simp [vec,linkUpper,markedMatrix,Matrix.mul_add,Matrix.add_mul]
    rw [he,Matrix.mulVec_add]
  map_smul' c X := by
    have he : vec (linkUpper (markedMatrix s (c • X))) =
        c • vec (linkUpper (markedMatrix s X)) := by
      funext ⟨i,j⟩
      cases i <;> cases j <;> simp [vec,linkUpper,markedMatrix,Matrix.mul_smul,Matrix.smul_mul]
    rw [he,Matrix.mulVec_smul]
    rfl

def recordAdjoint (U : Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ) :
    Matrix.unitaryGroup RecordIndex ℂ :=
  ⟨barred U.val, PalomarChallenge.barred_unitary (U := U.val)
    ⟨Unitary.coe_star_mul_self U,Unitary.coe_mul_star_self U⟩⟩

def applyRecord (P : WindowOperator) (hp : IsMatrixUnitary P)
    (s : Fin 4) (hs : s ≠ 0) (G : Unit32) : Matrix.unitaryGroup RecordIndex ℂ :=
  recordAdjoint (closedPair P hp s hs G)

theorem record_action (P : WindowOperator) (hp : IsMatrixUnitary P)
    (s : Fin 4) (hs : s ≠ 0) (G : Unit32) (X : Matrix32) :
    (applyRecord P hp s hs G).val *ᵥ matrixRecord P s X =
      matrixRecord P s (action32 G X) := by
  change barred (closedPair P hp s hs G).val *ᵥ
    (linkRecordInclusion P *ᵥ vec (linkUpper (markedMatrix s X))) =
     linkRecordInclusion P *ᵥ vec (linkUpper (markedMatrix s (action32 G X)))
  rw [Matrix.mulVec_mulVec,closed_record P hp s hs G,← Matrix.mulVec_mulVec,← pair_upper s hs G X]
  rfl

theorem recorded_history (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (s : Fin 4) (hs : s ≠ 0) (G : Unit32)
    (g : EventRepresentation) (d : ℕ) (l : Word d) (n : ℕ) :
    GaugeHistory.RecordedMatch V hV k j (applyRecord (V k j) (hV k j) s hs G)
      (barred (pairHom s hs G).val) (g.events d l n) :=
  GaugeHistory.recorded_match V hV k j (applyRecord (V k j) (hV k j) s hs G)
    (barred (pairHom s hs G).val) (g.events d l n) (closed_record (V k j) (hV k j) s hs G)

theorem record_linear_deriv (f : Matrix32 →ₗ[ℂ] (RecordIndex → ℂ))
    (a : ℝ → Matrix32) (b : Matrix32) (h : HasDerivAt a b 0) :
    HasDerivAt (fun t => f (a t)) (f b) 0 := by
  let F : (Fin 3 → Fin 2 → ℂ) →ₗ[ℝ] (RecordIndex → ℂ) :=
    { toFun := fun v => f (Matrix.of v)
      map_add' := fun x y => f.map_add (Matrix.of x) (Matrix.of y)
      map_smul' := fun c x => (f.restrictScalars ℝ).map_smul c (Matrix.of x) }
  let q := F.toContinuousLinearMap
  have hh : HasDerivAt (fun t i j => a t i j) (fun i j => b i j) (0 : ℝ) := h
  exact q.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hh

/-- The infinitesimal action is the derivative of conjugation on the record.
The same one-parameter group in marked coordinates works at every parent. -/
theorem generator_record (h : Generators32) :
    ∃ γ : Multiplicative ℝ →* Unit32, ∀ P (hp : IsMatrixUnitary P)
      (s : Fin 4) (hs : s ≠ 0) (X : Matrix32),
      HasDerivAt (fun t : ℝ =>
        (applyRecord P hp s hs (γ (Multiplicative.ofAdd t))).val *ᵥ matrixRecord P s X)
        (matrixRecord P s (generatorAction32 h X)) 0 := by
  obtain ⟨γ,hγ⟩ := infinitesimal_realization h
  refine ⟨γ,?_⟩
  intro P hp s hs X
  simp only [record_action]
  exact record_linear_deriv (matrixRecord P s) _ _ (hγ X)

theorem matrixRecord_injective (P : WindowOperator) (hp : IsMatrixUnitary P)
    (s : Fin 4) (hs : s ≠ 0) : Function.Injective (matrixRecord P s) := by
  intro X Y h
  let C := linkRecordInclusion P
  change C *ᵥ vec (linkUpper (markedMatrix s X)) = C *ᵥ vec (linkUpper (markedMatrix s Y)) at h
  have hC : Cᴴ * C = 1 := linkRecordInclusion_gram P hp
  have hv := congrArg (fun v => Cᴴ *ᵥ v) h
  simp only [Matrix.mulVec_mulVec,hC,Matrix.one_mulVec] at hv
  have eq : markedMatrix s X = markedMatrix s Y := by
    ext i j
    exact congrFun hv (Sum.inl i,Sum.inr j)
  have q := congrArg (fun A : WindowOperator => spatialEmbeddingᴴ * A * markedRight s) eq
  simp only [markedMatrix, Matrix.mul_assoc, markedRight_gram s hs, Matrix.mul_one] at q
  simp only [← Matrix.mul_assoc, spatialEmbedding_spec.1, Matrix.one_mul] at q
  exact q

theorem generator_record_kernel (P : WindowOperator) (hp : IsMatrixUnitary P)
    (s : Fin 4) (hs : s ≠ 0) (h : Generators32) :
    (∀ X, matrixRecord P s (generatorAction32 h X) = 0) ↔ h ∈ commonScalarGenerators := by
  rw [← generator_kernel]
  exact forall_congr' fun X => (map_eq_zero_iff (matrixRecord P s)
    (matrixRecord_injective P hp s hs))
end
end PalomarChallenge.GaugeStatements.Moving
namespace PalomarChallenge.GaugeStatements.Matched
open Part8Draft Part9Draft Part10Draft SwapGeometry
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

theorem marked_unit (s : Fin 4) (r : Fin 3) (b : Fin 2) :
    markedMatrix s (Matrix.single r b 1) =
      markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit r.succ (if b=0 then 0 else s)) := by
  let F := BoundaryV2.windowPauliFrame
  let X := BoundaryV2.boundaryMatrixUnit r.succ (if b=0 then 0 else s)
  have hF : Fᴴ * F = 1 := BoundaryV2.windowPauliFrame_unitary.1
  have e : BoundaryV2.windowToBoundary (markedMatrix s (Matrix.single r b 1)) = F * X * Fᴴ := by
    ext i j
    change markedMatrix s (Matrix.single r b 1) (BoundaryV2.windowIndexEquiv.symm i)
      (BoundaryV2.windowIndexEquiv.symm j) = _
    have entry {κ ι τ : Type} [Fintype ι] [Fintype τ] [DecidableEq ι] [DecidableEq τ]
        (M : Matrix κ ι ℂ) (N : Matrix κ τ ℂ) (a : ι) (c : τ) (x y : κ) :
        (M * Matrix.single a c (1 : ℂ) * Nᴴ) x y = M x a * star (N y c) := by
      rw [Matrix.mul_apply, Finset.sum_eq_single c, Matrix.mul_single_apply_same]
      · rw [mul_one,Matrix.conjTranspose_apply]
      · intro z _ hz
        rw [Matrix.mul_single_apply_of_ne (1:ℂ) a c x z hz M, zero_mul]
      · simp
    rw [markedMatrix, entry, show X = Matrix.single r.succ (if b=0 then 0 else s) 1 from rfl, entry]
    rfl
  apply (markedPauliCoordinates.eq_symm_apply).mpr
  rw [markedPauliCoordinates_apply,e]
  change Fᴴ * (F * X * Fᴴ) * Fᴴᴴ = X
  rw [Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hF,
    Matrix.one_mul, Matrix.mul_assoc, hF, Matrix.mul_one]
end
end PalomarChallenge.GaugeStatements.Matched

/-! Which marked entries survive projection onto the active swap sectors? -/
namespace PalomarChallenge.GaugeStatements.Matched
open Part8Draft Part9Draft Part10Draft SwapGeometry
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

private def markedInclusion (s : Fin 4) : Matrix32 →ₗ[ℂ] WindowOperator where
  toFun := markedMatrix s
  map_add' X Y := by simp only [markedMatrix, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [markedMatrix, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

private def omitEntry (r : Fin 3) : Matrix32 →ₗ[ℂ] Matrix32 where
  toFun X := X - Matrix.single r 1 (X r 1)
  map_add' X Y := by rw [Matrix.add_apply, Matrix.single_add]; abel
  map_smul' c X := by rw [Matrix.smul_apply, RingHom.id_apply, smul_sub, Matrix.smul_single]

private theorem omitEntry_apply (r : Fin 3) (X : Matrix32) :
    omitEntry r X = X - Matrix.single r 1 (X r 1) := rfl

private theorem retained_single (k : ℕ) (j : Word k) (r i : Fin 3) (b : Fin 2) :
    act (typeSupport parent k j) (markedMatrix r.succ (Matrix.single i b 1)) =
      markedMatrix r.succ (omitEntry r (Matrix.single i b 1)) := by
  rw [omitEntry_apply]
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · have he : (Matrix.single i 0 1 : Matrix32) r 1 = 0 := by simp
    rw [he, Matrix.single_zero, sub_zero, marked_unit]
    exact swap_active_offdiagonal _ _ _ _ (Fin.succ_ne_zero i)
  · by_cases h : i = r
    · subst i
      have he : (Matrix.single r 1 1 : Matrix32) r 1 = 1 := by simp
      rw [he, sub_self, marked_diagonal, swap_kills_diagonal]
      simp [markedMatrix]
    · have hn : i.succ ≠ r.succ := fun e => h (Fin.succ_injective _ e)
      have he : (Matrix.single i 1 1 : Matrix32) r 1 = 0 := by
        simp [h]
      rw [he, Matrix.single_zero, sub_zero, marked_unit]
      exact swap_active_offdiagonal _ _ _ _ hn

/-- The full marked bimodule has six coordinates. The active projection
omits exactly the overlap of the marked spatial row and the second column. -/
theorem swap_five_entries (k : ℕ) (j : Word k) (r : Fin 3) (X : Matrix32) :
    act (typeSupport parent k j) (markedMatrix r.succ X) =
      markedMatrix r.succ (X - Matrix.single r 1 (X r 1)) := by
  have he : (linearAct (typeSupport parent k j)).comp (markedInclusion r.succ) =
      (markedInclusion r.succ).comp (omitEntry r) := by
    apply (Matrix.stdBasis ℂ (Fin 3) (Fin 2)).ext
    rintro ⟨i,b⟩
    rw [Matrix.stdBasis_eq_single]
    exact retained_single k j r i b
  exact LinearMap.congr_fun he X

theorem swap_marked_fixed_iff (k : ℕ) (j : Word k) (r : Fin 3) (X : Matrix32) :
    act (typeSupport parent k j) (markedMatrix r.succ X) = markedMatrix r.succ X ↔
      X r 1 = 0 := by
  rw [swap_five_entries]
  constructor
  · intro h
    have recover (Y : Matrix32) :
        spatialEmbeddingᴴ * markedMatrix r.succ Y * markedRight r.succ = Y := by
      rw [markedMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, spatialEmbedding_spec.1,
        Matrix.one_mul, Matrix.mul_assoc, markedRight_gram _ (Fin.succ_ne_zero r), Matrix.mul_one]
    have e := congrArg (fun Y => spatialEmbeddingᴴ * Y * markedRight r.succ) h
    rw [recover, recover] at e
    have he := congrArg (fun Y : Matrix32 => Y r 1) e
    simpa using he.symm
  · intro h
    rw [h, Matrix.single_zero, sub_zero]

private theorem action32_ternary (G : Unit32) (X Y Z : Matrix32) :
    action32 G (X * Yᴴ * Z) = action32 G X * (action32 G Y)ᴴ * action32 G Z := by
  have ha : G.1.valᴴ * G.1.val = 1 := Unitary.coe_star_mul_self G.1
  have hb : G.2.valᴴ * G.2.val = 1 := Unitary.coe_star_mul_self G.2
  simp only [action32, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G.1.valᴴ G.1.val, ha, Matrix.one_mul,
    ← Matrix.mul_assoc G.2.valᴴ G.2.val, hb, Matrix.one_mul]

/-- A pair fixing all five entries fixes their ternary products, including the
omitted sixth unit. The kernel is the kernel of the full matrix action. -/
theorem five_entries_kernel_iff (r : Fin 3) (G : Unit32) :
    (∀ X : Matrix32, X r 1 = 0 → action32 G X = X) ↔ G ∈ representation32.ker := by
  change _ ↔ representation32 G = 1
  constructor
  · intro h
    obtain ⟨i,hi⟩ : ∃ i : Fin 3, i ≠ r := exists_ne r
    let E := fun a b => (Matrix.single a b 1 : Matrix32)
    have he : E r 0 * (E i 0)ᴴ * E i 1 = E r 1 := by simp [E]
    have hf : action32 G (E r 1) = E r 1 := by
      rw [← he, action32_ternary, h _ (by simp [E]), h _ (by simp [E]), h _ (by simp [E,hi])]
    apply LinearEquiv.ext
    intro X
    have heq : (representation32 G).toLinearMap = LinearMap.id := by
      apply (Matrix.stdBasis ℂ (Fin 3) (Fin 2)).ext
      rintro ⟨a,b⟩
      rw [Matrix.stdBasis_eq_single]
      change action32 G (E a b) = E a b
      by_cases h₁ : a = r
      · subst a
        by_cases h₂ : b = 1
        · subst b; exact hf
        · exact h _ (by simp [E,h₂])
      · exact h _ (by simp [E,h₁])
    exact LinearMap.congr_fun heq X
  · intro h X _
    change representation32 G X = X
    rw [h]
    rfl
end
end PalomarChallenge.GaugeStatements.Matched
namespace PalomarChallenge.GaugeStatements.Matched
open Part8Draft Part9Draft Part10Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-- Both actions use the Pauli dilation of this very family. The event
filter is on the continuation, and the coherent record keeps both labels. -/
def DilationMatch (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) {s : Fin 4} (M : MarkedComparison V s)
    (Y : RetainedComparison M) : Prop :=
  ∀ k j d (ℓ : Word d) L,
    (∀ G, GaugeHistory.RecordedMatch V hV k j (M.closed G) (M.action G).val (g.events d ℓ L)) ∧
    (∀ u, GaugeHistory.RecordedMatch V hV k j (Y.closed u) (Y.action u).val (g.events d ℓ L))

theorem dilation_match (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) {s : Fin 4} (M : MarkedComparison V s)
    (Y : RetainedComparison M) : DilationMatch V hV g M Y :=
  fun k j _ _ _ => ⟨fun G => GaugeHistory.recorded_match V hV k j _ _ _ (M.recording k j G),
    fun u => GaugeHistory.recorded_match V hV k j _ _ _ (Y.recording k j u)⟩

/-- Agreement on all the selected inputs tests the full marked action. -/
def DetectsAction (V : ParentDirections) : Prop := ∀ k j (s : Fin 4), s ≠ 0 → ∀ G : Unit32,
  (∀ X, act (typeSupport V k j) (markedMatrix s X) = markedMatrix s X → action32 G X = X) ↔ G ∈ representation32.ker

theorem swap_detects : DetectsAction SwapGeometry.parent := by
  intro k j s hs G
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hs
  simp only [swap_marked_fixed_iff]
  exact five_entries_kernel_iff r G
end
end PalomarChallenge.GaugeStatements.Matched
namespace PalomarChallenge.GaugeStatements.Moving
open Part8Draft Part9Draft Part10Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 380000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 6000

open Matched
/-- The omitted matrix unit is a ternary product of three selected inputs.
Every Hermitian left/right pair fixing the selected inputs infinitesimally
therefore fixes all six. -/
theorem five_generator (r : Fin 3) (h : Generators32) :
    (∀ X : Matrix32, X r 1 = 0 → generatorAction32 h X = 0) ↔
       h ∈ commonScalarGenerators := by
  rw [← generator_kernel]
  let A := h.1.val
  let B := h.2.val
  have test (X : Matrix32) : generatorAction32 h X = 0 ↔ A * X = X * B := by
    simp [generatorAction32, Complex.I_ne_zero, sub_eq_zero,A,B]
  simp only [test]
  refine ⟨?_,fun h X _ => h X⟩
  intro fix X
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, i ≠ r := exists_ne r
  let E := fun a b => (Matrix.single a b 1 : Matrix32)
  have he : E r 0 * (E i 0)ᴴ * E i 1 = E r 1 := by simp [E]
  have adj : B * (E i 0)ᴴ = (E i 0)ᴴ * A := by
    have eq := congrArg Matrix.conjTranspose (fix (E i 0) (by simp [E]))
    have ah : Aᴴ = A := h.1.property
    have bh : Bᴴ = B := h.2.property
    simpa only [Matrix.conjTranspose_mul,ah,bh] using eq.symm
  have missing : A * E r 1 = E r 1 * B := by
    rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,fix (E r 0) (by simp [E]),
      Matrix.mul_assoc (E r 0) B,adj]
    simp only [Matrix.mul_assoc,fix (E i 1) (by simp [E,hi])]
  let Z := X r 1 • E r 1
  have hx := fix (X - Z) (by simp [Z,E])
  have hz : A * Z = Z * B := by simp only [Z,Matrix.mul_smul,Matrix.smul_mul,missing]
  rw [Matrix.mul_sub,Matrix.sub_mul,hz] at hx
  have hx' := congrArg (· + Z * B) hx
  simpa only [sub_add_cancel] using hx'

/-- A generator is undetectable on the selected marked inputs exactly when it
is the same scalar on the two supports. The response is tested in the entire
closed record. No projection of the response back to the input sector is used. -/
def DetectsGenerators (V : ParentDirections) : Prop :=
  ∀ k j (s : Fin 4), s ≠ 0 → ∀ h : Generators32,
    (∀ X, act (typeSupport V k j) (markedMatrix s X) = markedMatrix s X →
      matrixRecord (V k j) s (generatorAction32 h X) = 0) ↔ h ∈ commonScalarGenerators

theorem swap_detects_generators : DetectsGenerators SwapGeometry.parent := by
  intro k j s hs h
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hs
  have hi := matrixRecord_injective _ (SwapGeometry.parent_unitary k j) r.succ (Fin.succ_ne_zero r)
  simp only [swap_marked_fixed_iff,map_eq_zero_iff _ hi]
  exact five_generator r h

def OrderedActions (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) : Prop :=
  ∀ (s : Fin 4) (hs : s ≠ 0) (G : Unit32),
    ∃ S : Matrix.unitaryGroup RecordIndex ℂ, ∀ k j,
    let T := (pairHom s hs G).val
    let B := fun i => adjointAction T (doubleWindow (childWindow V k j i))
    let C := linkRecordInclusion (V k j)
    S = applyRecord (V k j) (hV k j) s hs G ∧
    (∀ d (l : Word d) n, GaugeHistory.RecordedMatch V hV k j S (barred T) (g.events d l n)) ∧
    (∀ X, S.val *ᵥ matrixRecord (V k j) s X = matrixRecord (V k j) s (action32 G X)) ∧
    ∀ μ ν X,
    C *ᵥ vec (act (plaquetteDefect (B μ) (B ν)) (linkUpper (markedMatrix s (action32 G X)))) =
    S.val *ᵥ (C *ᵥ vec (linkUpper (act (windowDefect V k j μ ν) (markedMatrix s X))))
theorem recorded_everywhere (V : ParentDirections) (hV : UnitaryDirections V)
    (hconst : ∀ k j, V k j = V 0 ()) (g : EventRepresentation) : OrderedActions V hV g := by
  intro s hs G
  refine ⟨applyRecord (V 0 ()) (hV 0 ()) s hs G, ?_⟩
  intro k j T B C
  have h : applyRecord (V 0 ()) (hV 0 ()) s hs G = applyRecord (V k j) (hV k j) s hs G := by
    have same (P Q : WindowOperator) (hp : IsMatrixUnitary P) (hq : IsMatrixUnitary Q)
        (e : P = Q) : applyRecord P hp s hs G = applyRecord Q hq s hs G := by
      subst Q
      rfl
    exact same _ _ _ _ (hconst k j).symm
  rw [h]
  exact ⟨rfl, recorded_history V hV k j s hs G g,
    record_action (V k j) (hV k j) s hs G, recorded_defect V hV k j s hs G⟩
/-- An existence statement from the original starting data. The full group
acts on the closed records, including the recorded defects in their transformed
coordinates. The last clause identifies the two orientations with the same
marked action used for the relative charge. -/
theorem recorded_realization (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
      (V : ParentDirections) (g : EventRepresentation) (hV : UnitaryDirections V),
      RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧
      AllRecordUnitaries I S ∧ (∀ k j, defectSpace V k j = ⊤) ∧ DetectsAction V ∧
      OrderedActions V hV g ∧ DetectsGenerators V ∧
      Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1 ∧
      (∀ h : Generators32, ∃ γ : Multiplicative ℝ →* Unit32, ∀ k j
        (s : Fin 4) (hs : s ≠ 0) (X : Matrix32),
        HasDerivAt (fun t : ℝ =>
          (applyRecord (V k j) (hV k j) s hs (γ (Multiplicative.ofAdd t))).val *ᵥ
            matrixRecord (V k j) s X)
          (matrixRecord (V k j) s (generatorAction32 h X)) 0) ∧
      ∀ (s : Fin 4) (hs : s ≠ 0), ∃ (M : MarkedComparison V s) (Y : RetainedComparison M),
        DilationMatch V hV g M Y ∧
        ∀ G X, act (barred (pairHom s hs G).val) (linkUpper (markedMatrix s X)) =
          act (M.action G).val (linkUpper (markedMatrix s X)) ∧
          act (barred (pairHom s hs G).val) (linkLower (markedMatrix s X)ᴴ) =
          act (M.action G).val (linkLower (markedMatrix s X)ᴴ) := by
  let V := SwapGeometry.parent
  have hV : UnitaryDirections V := SwapGeometry.parent_unitary
  refine ⟨realizedSupports I, realizedAdvances I, V, SwapGeometry.geometry, hV,
    ?_, canonical_defect_decomposition _, ambient I, SwapGeometry.swap_defectSpace, swap_detects,
    recorded_everywhere V hV (fun _ _ => rfl) _, swap_detects_generators,
    twelve_generators, ?_, ?_⟩
  · exact ⟨realizedSupports_zero I, realizedSupports_next I, realizedSupports_frame_coordinates I,
      hV, ambient_window_realization I V hV, SwapGeometry.realizes_geometry, swap_field_identity,
      path_snapshot_contract _ hV _, swap_field_coefficients, SwapGeometry.realized_curvature_nonzero,
      window_defect_curvature_same_range _ hV⟩
  · intro h
    obtain ⟨γ,hγ⟩ := generator_record h
    exact ⟨γ, fun k j => hγ (V k j) (hV k j)⟩
  · intro s hs
    let M := comparisonFor V hV (fun _ _ => rfl) s hs
      (fun k j => SwapGeometry.swap_marked_complete k j s)
    refine ⟨M, retainedFor hV M, dilation_match V hV _ M _,?_⟩
    intro G X
    exact ⟨(pair_upper s hs G X).trans (M.matrix_action G X).symm,
      (pair_lower s hs G X).trans (M.matrix_adjoint G X).symm⟩
end
end PalomarChallenge.GaugeStatements.Moving
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
namespace Matched
/-- MD G030, G033. The same unitary representations act on both orientations and on the Pauli record. Recompute each defect in the transformed windows. -/ def Recorded {V : ParentDirections} {s : Fin 4} (M : MarkedComparison V s) : Prop :=
  ∃ (T : Unit32 →* Matrix.unitaryGroup LinkIndex ℂ) (U : Unit32 →* Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ),
  let ρ := fun k j X => linkRecordInclusion (V k j) *ᵥ vec (linkUpper (markedMatrix s X))
  (∀ h : Generators32, ∃ γ : Multiplicative ℝ →* Unit32, ∀ k j X,
    HasDerivAt (fun t : ℝ => barred (U (γ (Multiplicative.ofAdd t))).val *ᵥ ρ k j X) (ρ k j (generatorAction32 h X)) 0) ∧
  (∀ k j (h : Generators32), (∀ X, act (typeSupport V k j) (markedMatrix s X) = markedMatrix s X →
    ρ k j (generatorAction32 h X) = 0) ↔ h ∈ commonScalarGenerators) ∧ ∀ G,
  MatchedRecords V (barred (U G).val) (barred (T G).val) ∧
  (∀ X, act (barred (T G).val) (linkUpper (markedMatrix s X)) = act (M.action G).val (linkUpper (markedMatrix s X))) ∧
  (∀ X, act (barred (T G).val) (linkLower (markedMatrix s X)ᴴ) = act (M.action G).val (linkLower (markedMatrix s X)ᴴ)) ∧
  ∀ k j, let C := linkRecordInclusion (V k j)
  barred (U G).val * C = C * barred (T G).val ∧ ∀ μ ν X,
  let B := fun i => let W := childWindow V k j i; adjointAction (T G).val (Matrix.fromBlocks W 0 0 W)
  C *ᵥ vec (act (plaquetteDefect (B μ) (B ν)) (linkUpper (markedMatrix s (action32 G X)))) =
    barred (U G).val *ᵥ (C *ᵥ vec (linkUpper (act (windowDefect V k j μ ν) (markedMatrix s X))))
end Matched
/-- MD C045, A002. The coordinate vectors are an infinite linearly independent family. -/
theorem ambient_infinite_dimension (I : Type) [Infinite I] :
    ¬ FiniteDimensional ℂ (positionHilbert I) := by
  intro h
  exact Module.Finite.not_linearIndependent_of_infinite (R := ℂ) _
    (discreteBasis I).orthonormal.linearIndependent
/-- MD C045; G029; G030; G031; G033; G034. Infinite labels give the ambient dimension and one joint family for geometry and sectors. -/
theorem single_phase_challenge : (∃ I : Type, Infinite I) ∧ ∀ (I : Type) [Infinite I], ¬ FiniteDimensional ℂ (positionHilbert I) ∧
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g : EventRepresentation),
      RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧
      (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧
      ∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M := by
  refine ⟨⟨ℕ, inferInstance⟩, ?_⟩
  intro I hI
  refine ⟨ambient_infinite_dimension I, ?_⟩
  obtain ⟨S,r,V,g,hV,hr,hdec,ha,hd,hfaith,hordered,hgen,_,hder,hmarks⟩ :=
    Moving.recorded_realization I
  refine ⟨S,r,V,g,hr,hdec,ha,hd,hfaith,?_⟩
  intro s hs
  obtain ⟨M,Y,_,hM⟩ := hmarks s hs
  refine ⟨M,⟨Y⟩,Moving.pairHom s hs,Moving.closedPair (V 0 ()) (hV 0 ()) s hs,?_⟩
  dsimp only
  have same (G : Unit32) (k : ℕ) (j : Word k) :
      barred (Moving.closedPair (V 0 ()) (hV 0 ()) s hs G).val =
      barred (Moving.closedPair (V k j) (hV k j) s hs G).val := by
    obtain ⟨U,hU⟩ := hordered s hs G
    exact congrArg Subtype.val ((hU 0 ()).1.symm.trans (hU k j).1)
  refine ⟨?_,fun k j => hgen k j s hs,?_⟩
  · intro h
    obtain ⟨γ,hγ⟩ := hder h
    refine ⟨γ,?_⟩
    intro k j X
    simp only [same _ k j]
    exact hγ k j s hs X
  · intro G
    have recG (k : ℕ) (j : Word k) :
        barred (Moving.closedPair (V 0 ()) (hV 0 ()) s hs G).val * linkRecordInclusion (V k j) =
          linkRecordInclusion (V k j) * barred (Moving.pairHom s hs G).val := by
      rw [same G k j]
      exact Moving.closed_record _ (hV k j) s hs G
    refine ⟨Matched.records V hV _ _ recG,fun X => (hM G X).1,fun X => (hM G X).2,?_⟩
    intro k j
    refine ⟨recG k j,?_⟩
    rw [same G k j]
    exact Moving.recorded_defect V hV k j s hs G
end
end PalomarChallenge.GaugeStatements
