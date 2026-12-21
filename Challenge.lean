module
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.Calculus.Deriv.Basic
@[expose] public section
/-!
# Relational quantum frames from algebraic first principles
See Challenge.md for the statement and README.md for instructions.
Solution.lean proves the theorems and supplies the two definitions in G028(a).
-/
namespace PalomarChallenge
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker InnerProductSpace ComplexOrder
/-- MD A001; A002; A003; D001. Complex square-summable functions on the basis-label set I. -/ abbrev positionHilbert (I : Type) := lp (fun _ : I => ℂ) 2
/-- MD D004. Hilbert–Schmidt operators represented by their square-summable columns. -/ abbrev HSColumns (I : Type) := lp (fun _ : I => positionHilbert I) 2
/-- MD A003; D001. The canonical coordinate Hilbert basis of the square-summable space. -/
def discreteBasis (I : Type) : HilbertBasis I ℂ (positionHilbert I) :=
  ⟨LinearIsometryEquiv.refl ℂ _⟩
/-- MD D002. A classically chosen initial basis label in the infinite label set. -/ def initialIndex (I : Type) [Infinite I] : I := Classical.choice inferInstance
/-- MD D002. The unit basis vector with the chosen initial label. -/ def initialVector (I : Type) [Infinite I] : positionHilbert I :=
  discreteBasis I (initialIndex I)
/-- MD D002. The complex line spanned by the initial basis vector. -/ def initialSupport (I : Type) [Infinite I] : Submodule ℂ (positionHilbert I) :=
  ℂ ∙ initialVector I
/-- MD D004. The rank-one operator taking z to x times the inner product of y with z, in column coordinates. -/
def outerColumns {I : Type} (x y : positionHilbert I) : HSColumns I :=
  ⟨fun j => star (y j) • x, by apply ((lp.memℓp y).norm.const_mul ‖x‖).mono; intro j; simp [norm_smul, mul_comm]⟩
/-- MD D009. Closed span of rank-one operators with both defining vectors in S. -/ def supportedColumns {I : Type} (S : Submodule ℂ (positionHilbert I)) : Submodule ℂ (HSColumns I) :=
  (Submodule.span ℂ {X | ∃ x ∈ S, ∃ y ∈ S, X = outerColumns x y}).topologicalClosure
/-- MD D004; D009. Completeness of the closed supported Hilbert–Schmidt subspace. -/ instance {I : Type} (S : Submodule ℂ (positionHilbert I)) :
    CompleteSpace (supportedColumns S) :=
  Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
/-- MD D009. Orthogonal projection onto the supported Hilbert–Schmidt subspace. -/ def compression {I : Type} (S : Submodule ℂ (positionHilbert I)) :=
  (supportedColumns S).starProjection
/-- MD D015. The two complete comparisons have the same compression to the local support. -/ def compatible {I : Type} (S : Submodule ℂ (positionHilbert I)) (U V : HSColumns I ≃ₗᵢ[ℂ] HSColumns I) : Prop :=
  compression S * V.toContinuousLinearEquiv.toContinuousLinearMap * compression S =
    compression S * U.toContinuousLinearEquiv.toContinuousLinearMap * compression S
/-- MD D015. All complete unitary comparisons with the specified local compression. -/
def completionEnsemble {I : Type} (S : Submodule ℂ (positionHilbert I)) (U : HSColumns I ≃ₗᵢ[ℂ] HSColumns I) := {V | compatible S U V}
/-- MD D002. Rank-one operator on Hilbert–Schmidt space defined by the initial support projector. -/ def globalCorner (I : Type) [Infinite I] : HSColumns I →L[ℂ] HSColumns I :=
  InnerProductSpace.rankOne ℂ
    (outerColumns (initialVector I) (initialVector I))
    (outerColumns (initialVector I) (initialVector I))
/-- MD A004. The same global operator at every refinement stage. -/ def globalSnapshot {I : Type} (ρ : HSColumns I →L[ℂ] HSColumns I) (_ : ℕ) := ρ
section Ambient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- MD D005. The least subspace containing S and its image under V. -/ def forwardSupport (S : Submodule ℂ H) (V : H ≃ₗᵢ[ℂ] H) : Submodule ℂ H :=
  S ⊔ S.map (V : H →ₗ[ℂ] H)
/-- MD D029. The component of V on S orthogonal to S. -/
def innovation (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H) : S →L[ℂ] H :=
  ((1 - S.starProjection).comp V.toContinuousLinearEquiv.toContinuousLinearMap).comp
    S.subtypeL
/-- MD G002; G003. A unitary support advance with inherited algebra action, intertwining and nonzero support innovation. -/ structure RealizedAdvance (S : Submodule ℂ H) [FiniteDimensional ℂ S] where
  direction : H ≃ₗᵢ[ℂ] H
  inherit : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H)
  onSupport : ∀ A, (inherit A).comp S.subtypeL = S.subtypeL.comp A
  transport : ∀ A,
    direction.toContinuousLinearEquiv.toContinuousLinearMap.comp (inherit A) =
      (inherit A).comp direction.toContinuousLinearEquiv.toContinuousLinearMap
  advancing : innovation S direction ≠ 0
end Ambient
/-- MD C004; C005. A finite-dimensional complex subspace of the ambient coordinate Hilbert space. -/ structure FiniteSupport (I : Type) where
  space : Submodule ℂ (positionHilbert I)
  finite : FiniteDimensional ℂ space
attribute [instance] FiniteSupport.finite
/-- MD G003. The support advance on a finite subspace of the ambient space. -/ abbrev SupportAdvance {I : Type} (S : FiniteSupport I) := RealizedAdvance S.space
/-- MD D003. Complex matrices indexed by the coordinate type. -/
abbrev Operator (ι : Type) := Matrix ι ι ℂ
/-- MD D008. Complex matrices on the row-column coordinates of operator space. -/ abbrev Superoperator (ι : Type) := Matrix (ι × ι) (ι × ι) ℂ
section Coordinates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- MD D011. Matrix unit with its only nonzero entry, equal to one, at row a and column b. -/ def E (a b : ι) : Operator ι := Matrix.single a b 1
/-- MD D012. Rank-one map sending matrix unit β to α and every other matrix unit to zero. -/ def T (α β : ι × ι) : Superoperator ι := Matrix.single α β 1
/-- MD D022. Matrix entries regarded as vector coordinates indexed by row-column pairs. -/
def vec (X : Operator ι) (a : ι × ι) : ℂ := X a.1 a.2
/-- MD D008. Action of a superoperator on a matrix through its row-column coordinates. -/ def act (F : Superoperator ι) (X : Operator ι) : Operator ι :=
  fun a b => (F *ᵥ vec X) (a,b)
/-- MD D008. The Hilbert–Schmidt inner product, trace of AᴴB. -/ def pairing (A B : Operator ι) : ℂ := Matrix.trace (Aᴴ * B)
/-- MD D024. Outer product |A)(B| on the operator Hilbert space. -/ def rawOuter (A B : Operator ι) : Superoperator ι :=
  Matrix.vecMulVec (vec A) (star (vec B))
/-- MD D048. Matrix of the operator-space map X ↦ AXB. -/
def twoSided (A B : Operator ι) : Superoperator ι := A ⊗ₖ Bᵀ
/-- MD D016. Matrix of left multiplication by A on operator space. -/ def leftAction (A : Operator ι) : Superoperator ι := twoSided A 1
/-- MD D021. Conjugation of X by U, namely UXUᴴ. -/ def adjointAction (U X : Operator ι) : Operator ι := U * X * Uᴴ
/-- MD D003; C024. Both adjoint products of U equal the identity. -/ def IsMatrixUnitary (U : Operator ι) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1
/-- MD D025. An orthogonal projection: a self-adjoint idempotent matrix. -/
def IsProjection (C : Operator ι) : Prop := Cᴴ = C ∧ C * C = C
/-- MD D008. The linear map on operator space represented by a superoperator matrix. -/ def linearAct (F : Superoperator ι) : Operator ι →ₗ[ℂ] Operator ι where
  toFun := act F
  map_add' X Y := by ext a b; exact congrFun (Matrix.mulVec_add F (vec X) (vec Y)) (a,b)
  map_smul' c X := by ext a b; exact congrFun (Matrix.mulVec_smul F c (vec X)) (a,b)
/-- MD D025. Orthogonal projection whose linear-action range is S. -/ def IsProjectionOnto (S : Submodule ℂ (Operator ι)) (C : Superoperator ι) : Prop :=
  IsProjection C ∧ (linearAct C).range = S

theorem exists_unique_projection (S : Submodule ℂ (Operator ι)) : ∃! C : Superoperator ι, IsProjectionOnto S C := by sorry
/-- MD D025. The uniquely determined orthogonal projection onto S. -/ def opProjection (S : Submodule ℂ (Operator ι)) : Superoperator ι :=
  Classical.choose (exists_unique_projection S).exists
end Coordinates
/-- MD D011; C025. Binary coordinate labels for the finite support at stage k. -/ def FrameIndex : ℕ → Type | 0 => Unit | k+1 => FrameIndex k × Fin 2
/-- MD D018. Length-k histories with four branch symbols at each step. -/ def Word : ℕ → Type | 0 => Unit | k+1 => Word k × Fin 4
/-- MD C025. Finite coordinate structure on the binary support indices. -/ instance frameFintype : (k : ℕ) → Fintype (FrameIndex k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := frameFintype k; inferInstanceAs (Fintype (FrameIndex k × Fin 2))
/-- MD D018. Finite coordinate structure on the four-symbol histories. -/ instance wordFintype : (k : ℕ) → Fintype (Word k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := wordFintype k; inferInstanceAs (Fintype (Word k × Fin 4))
/-- MD D011. Decidable equality of finite support coordinate labels. -/ instance frameDecidable : (k : ℕ) → DecidableEq (FrameIndex k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := frameDecidable k; inferInstanceAs (DecidableEq (FrameIndex k × Fin 2))
/-- MD D018. Decidable equality of finite branch histories. -/ instance wordDecidable : (k : ℕ) → DecidableEq (Word k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := wordDecidable k; inferInstanceAs (DecidableEq (Word k × Fin 4))
/-- MD D011. The all-zero binary coordinate label at stage k. -/
def origin : (k : ℕ) → FrameIndex k | 0 => () | k+1 => (origin k, 0)
/-- MD D030. The identity and three Pauli matrices, in the fixed t,x,y,z order. -/ def pauli : Fin 4 → Operator (Fin 2) :=
  ![1, !![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]]
/-- MD D031. Orthogonal projection onto the operator line spanned by the selected Pauli matrix. -/ def pauliLine (μ : Fin 4) : Superoperator (Fin 2) :=
  (2 : ℂ)⁻¹ • rawOuter (pauli μ) (pauli μ)
/-- MD D032. Tensor product of the Pauli matrices selected by the history. -/ def Q : (k : ℕ) → Word k → Operator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => Q k j ⊗ₖ pauli μ
/-- MD D032. Unnormalized frame outer product |Q)(Q|. -/
def frameElement (k : ℕ) (j : Word k) := rawOuter (Q k j) (Q k j)
/-- MD D032. Normalized rank-one corner of the Pauli-history operator Q. -/ def frameCorner (k : ℕ) (j : Word k) := ((2 : ℂ)^k)⁻¹ • frameElement k j
/-- MD D035. Extends an operator by tensoring with the zero-coordinate rank-one projector. -/ def zeroExtend (ι : Type) [Fintype ι] [DecidableEq ι] :
    Operator ι →ₗ[ℂ] Operator (ι × Fin 2) where
  toFun A := A ⊗ₖ E (0 : Fin 2) 0
  map_add' := by sorry
  map_smul' := by sorry
/-- MD D035. Span of the successive history operators after their zero extensions to the current grade. -/ def prefixHistory : (k : ℕ) → Word k → Submodule ℂ (Operator (FrameIndex k))
  | 0, j => ℂ ∙ Q 0 j
  | k+1, (j,μ) => (prefixHistory k j).map (zeroExtend (FrameIndex k)) ⊔
      ℂ ∙ Q (k+1) (j,μ)
/-- MD D035. Orthogonal projection onto the prefix-history subspace. -/
def piHistory (k : ℕ) (j : Word k) := opProjection (prefixHistory k j)
/-- MD D036. Logarithm of the rank of the recorded-history projector. -/ def historyEntropy (k : ℕ) (j : Word k) : ℝ := Real.log (piHistory k j).rank
theorem history_entropy (k : ℕ) (j : Word k) (μ : Fin 4) : historyEntropy k j = Real.log (k+1) ∧ historyEntropy (k+1) (j,μ) - historyEntropy k j = Real.log /- MD C031. -/
  (((k : ℝ)+2) / ((k : ℝ)+1)) ∧ 0 < historyEntropy (k+1) (j,μ) - historyEntropy k j := by sorry
/-- MD D038; C033. Matrix-unit coordinates of the four-dimensional boundary window. -/ abbrev WindowIndex := Fin 2 × Fin 2
/-- MD D040. Operators on the four-dimensional one-step operator space. -/
abbrev WindowOperator := Superoperator (Fin 2)
/-- MD C033. The complex four-dimensional Hilbert space in window coordinates. -/ abbrev WindowHilbert := EuclideanSpace ℂ WindowIndex
/-- MD G006. A window operator for each parent history and stage. -/ abbrev ParentDirections := (k : ℕ) → Word k → WindowOperator
/-- MD G006. Every parent window direction is unitary; a construction requirement. -/
def UnitaryDirections (V : ParentDirections) : Prop :=
  ∀ k j, IsMatrixUnitary (V k j)
/-- MD D030; D040. Left multiplication by the selected Pauli matrix on one-step operator space. -/ def windowLeft (μ : Fin 4) : WindowOperator := leftAction (pauli μ)
/-- MD G008. Outcome recording block after removing that outcome's Pauli orientation. -/ def recordedBlock (V : WindowOperator) (μ : Fin 4) : WindowOperator :=
  (windowLeft μ)ᴴ * pauliLine μ * V
/-- MD G008. Four-outcome dilation assembled from shifted Pauli-line recording blocks. -/ def closedDilation (V : WindowOperator) : Operator (Fin 4 × WindowIndex) :=
  fun (μ,a) (ν,b) => ((windowLeft μ)ᴴ * pauliLine (μ-ν) * V) a b
/-- MD G008. The μ,ν block of a dilation matrix in outcome coordinates. -/
def dilationBlock (D : Operator (Fin 4 × WindowIndex)) (μ ν : Fin 4) : WindowOperator := fun a b => D (μ,a) (ν,b)
theorem closed_dilation (V : WindowOperator) (hV : IsMatrixUnitary V) : IsMatrixUnitary (closedDilation V) ∧ ∀ μ, dilationBlock (closedDilation V) μ 0 = /- MD G008. -/
  recordedBlock V μ := by sorry
/-- MD C028; D034. Positive measurement effect obtained from the recorded branch and its adjoint. -/ def measurementEffect (V : WindowOperator) (μ : Fin 4) : WindowOperator :=
  (recordedBlock V μ)ᴴ * recordedBlock V μ
theorem measurement_completeness (V : WindowOperator) (hV : IsMatrixUnitary V) : (∀ μ, measurementEffect V μ = Vᴴ * pauliLine μ * V ∧ (measurementEffect V /- MD C028. -/
  μ).PosSemidef ∧ IsProjection (measurementEffect V μ)) ∧ (∑ μ, measurementEffect V μ) = 1 := by sorry
/-- MD D018. Concatenation of a current history and a continuation. -/
def appendWord {k : ℕ} (j : Word k) : (n : ℕ) → Word n → Word (k+n)
  | 0, _ => j
  | n+1, (η,μ) => (appendWord j n η, μ)
/-- MD D033. Ordered product of recording blocks along a continuation of j. -/ def continuation (V : ParentDirections) (k : ℕ) (j : Word k) :
    (n : ℕ) → Word n → WindowOperator
  | 0, _ => 1
  | n+1, (η,μ) => recordedBlock (V (k+n) (appendWord j n η)) μ *
      continuation V k j n η
/-- MD D033. The η,ξ history block retaining the common initial window corner. -/ def omegaBlock (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η ξ : Word n) : WindowOperator :=
  continuation V k j n η * pauliLine 0 * (continuation V k j n ξ)ᴴ
/-- MD D033. Joint history/window operator retaining all diagonal and off-diagonal continuation blocks. -/ def Omega (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) : Operator (Word n × WindowIndex) := fun (η,a) (ξ,b) => omegaBlock V k j n η ξ a b
/-- MD C030. Real trace of the diagonal history block. -/
def historyWeight (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) : ℝ := (Matrix.trace (omegaBlock V k j n η η)).re
/-- MD D034. Trace-normalized diagonal history block, used at positive history weight. -/ def conditionalRecord (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) : WindowOperator :=
  ((historyWeight V k j n η : ℂ)⁻¹) • omegaBlock V k j n η η
/-- MD D035; D037. A history operator carried by successive zero extensions into comparison grade K. -/ def historyGenerator : (K : ℕ) → Word K → Fin (K+1) → Operator (FrameIndex K)
  | 0, j, _ => Q 0 j
  | K+1, (j,μ), n => Fin.lastCases (Q (K+1) (j,μ))
      (fun r => zeroExtend (FrameIndex K) (historyGenerator K j r)) n
/-- MD D037. Span of the history generators through level n in the common grade. -/
def historyFlag (K : ℕ) (j : Word K) (n : ℕ) : Submodule ℂ (Operator (FrameIndex K)) :=
  Submodule.span ℂ {X | ∃ r : Fin (K+1), r.val ≤ n ∧ X = historyGenerator K j r}
/-- MD D037. Orthogonal projection onto the represented history flag. -/ def piFlag (K : ℕ) (j : Word K) (n : ℕ) := opProjection (historyFlag K j n)
/-- MD D037. The initial flag projection and its successive projection differences. -/ def historyCorner (K : ℕ) (j : Word K) : ℕ → Superoperator (FrameIndex K)
  | 0 => piFlag K j 0
  | n+1 => piFlag K j (n+1) - piFlag K j n
theorem history_frames (K : ℕ) (j : Word K) : ∃ F : ℕ → Superoperator (FrameIndex K), F 0 = 1 ∧ ∀ n ≤ K, IsMatrixUnitary (F n) ∧ adjointAction (F n) /- MD G009. -/
  (historyCorner K j 0) = historyCorner K j n := by sorry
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
/-- MD D039. Complete comparison extended by the identity on the new window factor. -/
def extendComparison (k : ℕ) (U : Superoperator (FrameIndex k)) : Superoperator (FrameIndex (k+1)) :=
  (tensorCoordinates k).symm (U ⊗ₖ (1 : WindowOperator))
/-- MD D038. Sum of the four child-frame corner projections belonging to one parent. -/ def boundarySupport (k : ℕ) (j : Word k) : Superoperator (FrameIndex (k+1)) :=
  ∑ μ : Fin 4, frameCorner (k+1) (j,μ)
theorem boundary_window (k : ℕ) (j : Word k) : IsProjection (boundarySupport k j) ∧ (boundarySupport k j).rank = 4 ∧ tensorCoordinates k (boundarySupport k /- MD C033. -/
  j) = frameCorner k j ⊗ₖ (1 : WindowOperator) ∧ (linearAct (boundarySupport k j)).range = Submodule.span ℂ {Y | ∃ X : Operator (Fin 2), Y = Q k j ⊗ₖ X} := by sorry
/-- MD D040. Parent window direction conjugated by the chosen Pauli left action. -/ def childWindow (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  windowLeft μ * V k j * (windowLeft μ)ᴴ
/-- MD D039. The last realized child window, with identity at the root. -/
def precedingWindow (V : ParentDirections) : (k : ℕ) → Word k → WindowOperator
  | 0, _ => 1
  | k+1, (j,μ) => childWindow V k j μ
/-- MD D039. Adjoint of the preceding window action lifted to the current grade. -/ def boundaryAlignment (V : ParentDirections) :
    (k : ℕ) → Word k → Superoperator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => liftWindow k (precedingWindow V (k+1) (j,μ))ᴴ
/-- MD G012. Recursive complete endpoint comparison incorporating alignment and the next child window. -/ def boundaryEndpoint (V : ParentDirections) :
    (k : ℕ) → Word k → Superoperator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => liftWindow k (childWindow V k j μ) * liftWindow k (windowLeft μ) *
      extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j)

theorem recursive_factorization (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (μ : Fin 4) : IsMatrixUnitary (boundaryEndpoint V /- MD G012. -/
  (k+1) (j,μ)) ∧ IsMatrixUnitary (childWindow V k j μ) ∧ act (childWindow V k j μ) = (fun X => pauli μ * act (V k j) ((pauli μ)ᴴ * X)) ∧ boundaryEndpoint V
  (k+1) (j,μ) * (liftWindow k (windowLeft μ) * extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j))ᴴ = liftWindow k (childWindow V k j μ) :=
  by sorry
/-- MD D040. Lifted child-window operator restricted to its parent boundary support. -/ def windowFlow (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  boundarySupport k j * liftWindow k (childWindow V k j μ) * boundarySupport k j
/-- MD D040. Conjugation by the supported window flow. -/ def windowAdjointFlow (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  adjointAction (windowFlow V k j μ)
section CurvatureIdentities
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- MD D021. Matrix representing the conjugation map X ↦ UXUᴴ. -/ def barred (U : Operator ι) : Superoperator ι := twoSided U Uᴴ
/-- MD D041. Oriented product UVUᴴVᴴ. -/
def plaquette (U V : Operator ι) : Operator ι := U * V * Uᴴ * Vᴴ
/-- MD D042. Commutator of the two conjugation actions on operator space. -/ def curvature (U V : Operator ι) : Superoperator ι :=
  barred U * barred V - barred V * barred U
/-- MD D043. Plaquette conjugation action minus the identity action. -/ def plaquetteDefect (U V : Operator ι) : Superoperator ι := barred (plaquette U V) - 1
theorem curvature_defect (U V : Operator ι) (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) : plaquetteDefect U V = curvature U V * (barred U)ᴴ * (barred /- MD G013. -/
  V)ᴴ := by sorry
end CurvatureIdentities
/-- MD D041. Oriented plaquette of the two realized child-window directions. -/
def windowPlaquette (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  plaquette (childWindow V k j μ) (childWindow V k j ν)
/-- MD D042. Commutator of the two child-window conjugation actions. -/ def windowCurvature (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  curvature (childWindow V k j μ) (childWindow V k j ν)
/-- MD D043. Plaquette defect of the two realized child-window directions. -/ def windowDefect (V : ParentDirections) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
  plaquetteDefect (childWindow V k j μ) (childWindow V k j ν)
/-- MD G012. Child endpoint comparison after removing the aligned parent comparison. -/ def alignedChild (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  boundaryEndpoint V (k+1) (j,μ) *
    (liftWindow k (windowLeft μ) *
      extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j))ᴴ
/-- MD G014. Applies a window superoperator to each inherited-index block. -/
def amplifyWindowAction (k : ℕ) (F : Superoperator WindowIndex) (Y : Operator ((FrameIndex k × FrameIndex k) × WindowIndex)) :=
  fun (p,a) (q,b) => act F (fun c d => Y (p,c) (q,d)) a b
theorem boundary_confinement (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (μ ν : Fin 4) : tensorCoordinates k (plaquette /- MD G014. -/
  (alignedChild V k j μ) (alignedChild V k j ν)) = (1 : Superoperator (FrameIndex k)) ⊗ₖ windowPlaquette V k j μ ν ∧ (∀ Y, act (curvature (tensorCoordinates k
  (alignedChild V k j μ)) (tensorCoordinates k (alignedChild V k j ν))) Y = amplifyWindowAction k (windowCurvature V k j μ ν) Y) ∧ (∀ Y, act (plaquetteDefect
  (tensorCoordinates k (alignedChild V k j μ)) (tensorCoordinates k (alignedChild V k j ν))) Y = amplifyWindowAction k (windowDefect V k j μ ν) Y) := by sorry
/-- MD D044. Ordered product of the actual child windows along a continuation. -/ def pathComparison (V : ParentDirections) (k : ℕ) (j : Word k) :
    (n : ℕ) → Word n → WindowOperator
  | 0, _ => 1
  | n+1, (η,σ) => childWindow V (k+n) (appendWord j n η) σ * pathComparison V k j n η
/-- MD D044. Adjoint comparison from the continuation frame back to the current frame. -/ def leafToRoot (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) :=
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
/-- MD D046. Complex span of the images of all positively oriented window defects. -/ def defectSeed (V : ParentDirections) (k : ℕ) (j : Word k) : Submodule ℂ WindowOperator :=
  Submodule.span ℂ {Y | ∃ μ ν : Fin 4, μ < ν ∧
    ∃ X : WindowOperator, Y = act (windowDefect V k j μ ν) X}
/-- MD D047. Closure under the operator ternary product XYᴴZ. -/ def IsTernaryClosed (S : Submodule ℂ WindowOperator) : Prop :=
  ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X * Yᴴ * Z ∈ S
/-- MD D047. Least complex subspace containing S and closed under XYᴴZ. -/ def ternaryHull (S : Submodule ℂ WindowOperator) : Submodule ℂ WindowOperator :=
  sInf {R | S ≤ R ∧ IsTernaryClosed R}
/-- MD D047. Ternary-closed subspace generated by the actual window-defect images. -/ def defectSpace (V : ParentDirections) (k : ℕ) (j : Word k) :=
  ternaryHull (defectSeed V k j)
/-- MD C038. Projection belonging to S and acting as identity on both sides of every element of S. -/ def IsSupportIdentity (S : Submodule ℂ WindowOperator) (P : WindowOperator) : Prop :=
  P ∈ S ∧ IsProjection P ∧ ∀ A ∈ S, P * A = A ∧ A * P = A
/-- MD D050. Projection onto the three Pauli lines orthogonal to the temporal line. -/ def spatialProjection : WindowOperator := 1 - pauliLine 0
/-- MD D050. Sum of the temporal and s Pauli-line projections; a projection when s≠0. -/ def plusProjection (s : Fin 4) : WindowOperator := pauliLine 0 + pauliLine s
/-- MD D051. Defect subspace compressed between the spatial and temporal-plus-s supports. -/ def markedCompression (S : Submodule ℂ WindowOperator) (s : Fin 4) :=
  S.map (linearAct (twoSided spatialProjection (plusProjection s)))
/-- MD D051. Range of the full spatial-to-temporal-plus-s compression map. -/ def fullMarkedSpace (s : Fin 4) :=
  (linearAct (twoSided spatialProjection (plusProjection s))).range
/-- MD G017. The compressed defect space equals the full marked compression space. -/ def MarkedComplete (V : ParentDirections) (k : ℕ) (j : Word k) (s : Fin 4) : Prop :=
  markedCompression (defectSpace V k j) s = fullMarkedSpace s
/-- MD G017. Complex 3-by-2 matrices representing the complete marked compression. -/ abbrev Matrix32 := Matrix (Fin 3) (Fin 2) ℂ
/-- MD G017. Product of the unitary groups in dimensions three and two. -/ abbrev Unit32 := Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
/-- MD D049; G017. Left-right unitary action X ↦ UXVᴴ on 3-by-2 matrices. -/ def action32 (G : Unit32) (X : Matrix32) : Matrix32 :=
  (G.1 : Operator (Fin 3)) * X * (G.2 : Operator (Fin 2))ᴴ
/-- MD G017. Hilbert–Schmidt inner product on complex 3-by-2 matrices. -/ def pairing32 (X Y : Matrix32) : ℂ := Matrix.trace (Xᴴ * Y)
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
/-- MD G017. Group representation defined by the left-right action on 3-by-2 matrices. -/ def representation32 : Unit32 →* (Matrix32 ≃ₗ[ℂ] Matrix32) where
  toFun := action32Equiv
  map_one' := LinearEquiv.ext action32_one
  map_mul' G H := LinearEquiv.ext (action32_mul G H)
/-- MD G017. Acting unitary product modulo the kernel of its matrix representation. -/ abbrev Faithful32 := Unit32 ⧸ representation32.ker
theorem marked_matrix_space (V : ParentDirections) (k : ℕ) (j : Word k) (s : Fin 4) (hs : s ≠ 0) (complete : MarkedComplete V k j s) : ∃ e : /- MD G017. -/
  markedCompression (defectSpace V k j) s ≃ₗ[ℂ] Matrix32, ∀ X Y, pairing X.val Y.val = pairing32 (e X) (e Y) := by sorry
theorem marked_action (V : ParentDirections) (k : ℕ) (j : Word k) (s : Fin 4) (hs : s ≠ 0) (complete : MarkedComplete V k j s) : ∃ (e : markedCompression /- MD G017. -/
  (defectSpace V k j) s ≃ₗ[ℂ] Matrix32) (ρ : Unit32 →* (markedCompression (defectSpace V k j) s ≃ₗ[ℂ] markedCompression (defectSpace V k j) s)), ρ.ker =
  representation32.ker ∧ ∀ G X, e (ρ G X) = action32 G (e X) := by sorry
/-- MD G017. Product SU(3) × SU(2) × U(1) used to express the same matrix-group action. -/ abbrev SMProduct := Matrix.specialUnitaryGroup (Fin 3) ℂ ×
  Matrix.specialUnitaryGroup (Fin 2) ℂ × unitary ℂ
/-- MD G017. Left-right special-unitary action multiplied by the U(1) phase. -/ def smAction (g : SMProduct) (X : Matrix32) : Matrix32 :=
  (g.2.2 : ℂ) • ((g.1 : Operator (Fin 3)) * X * (g.2.1 : Operator (Fin 2))ᴴ)
/-- MD G017. The special-unitary and phase action as a complex-linear equivalence. -/ def smActionEquiv (g : SMProduct) : Matrix32 ≃ₗ[ℂ] Matrix32 where
  toFun := smAction g
  map_add' := by sorry
  map_smul' := by sorry
  invFun := smAction g⁻¹
  left_inv := by sorry
  right_inv := by sorry
/-- MD G017. Group representation induced by the special-unitary and phase action. -/ def smRepresentation : SMProduct →* (Matrix32 ≃ₗ[ℂ] Matrix32) where
  toFun := smActionEquiv
  map_one' := by sorry
  map_mul' := by sorry

theorem six_element_kernel : Nonempty (smRepresentation.ker ≃* Multiplicative (ZMod 6)) := by sorry /- MD G017. -/
theorem standard_group_form : Nonempty (Faithful32 ≃* (SMProduct ⧸ smRepresentation.ker)) := by sorry /- MD G017. -/
/-- MD G017; G033. Pairs of Hermitian 3-by-3 and 2-by-2 infinitesimal generators. -/ abbrev Generators32 := selfAdjoint (Operator (Fin 3)) × selfAdjoint (Operator (Fin 2))
/-- MD G017; G033. Real line of equal scalar Hermitian generators in both factors. -/ def commonScalarGenerators : Submodule ℝ Generators32 :=
  Submodule.span ℝ {h | ∃ r : ℝ,
    (h.1 : Operator (Fin 3)) = (r : ℂ) • 1 ∧
    (h.2 : Operator (Fin 2)) = (r : ℂ) • 1}
/-- MD G017; G033. Infinitesimal left-right action i(HX−XK). -/ def generatorAction32 (h : Generators32) (X : Matrix32) : Matrix32 :=
  Complex.I • ((h.1 : Operator (Fin 3)) * X - X * (h.2 : Operator (Fin 2)))
theorem infinitesimal_realization (h : Generators32) : ∃ γ : Multiplicative ℝ →* Unit32, ∀ X : Matrix32, HasDerivAt (fun t : ℝ => action32 (γ /- MD G017. -/
  (Multiplicative.ofAdd t)) X) (generatorAction32 h X) 0 := by sorry
theorem generator_kernel (h : Generators32) : (∀ X, generatorAction32 h X = 0) ↔ h ∈ commonScalarGenerators := by sorry /- MD G017. -/
theorem twelve_generators : Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 12 := by sorry /- MD G017. -/
end
end PalomarChallenge
namespace PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
/-- MD D052. Matrix-unit labels for operators on the four-dimensional window. -/ abbrev SourceIndex := WindowIndex × WindowIndex
/-- MD D052. Operators on the sixteen-dimensional Hilbert space of window matrices. -/ abbrev SourceOperator := Operator SourceIndex
/-- MD D054. Four-symbol labels for the dilation record operator space. -/ abbrev RecordIndex := (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
/-- MD D054(b). Change from matrix-unit coordinates to the normalized Pauli basis. -/ def pauliCoordinates : Matrix (Fin 4) WindowIndex ℂ :=
  fun μ a => (Real.sqrt 2 : ℂ)⁻¹ * star (pauli μ a.1 a.2)
/-- MD D054(b). Pauli matrix divided by its Hilbert–Schmidt norm √2. -/ def normalizedPauli (μ : Fin 4) : Operator (Fin 2) :=
  (Real.sqrt 2 : ℂ)⁻¹ • pauli μ
/-- MD D054(a). The initially blank outcome column of the closed dilation. -/ def closedColumn (V : WindowOperator) : Matrix (Fin 4 × WindowIndex) WindowIndex ℂ :=
  fun (μ,a) b => closedDilation V (μ,a) (0,b)
/-- MD D054(a); D054(b). Selected dilation column expressed in normalized Pauli coordinates. -/ def pauliColumn (V : WindowOperator) : Matrix (Fin 4 × Fin 4) WindowIndex ℂ :=
  ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinates) * closedColumn V
/-- MD D054(a). Conjugation map induced by the selected Pauli-coordinate recording column. -/ def sourceInclusion (V : WindowOperator) : Matrix RecordIndex SourceIndex ℂ :=
  pauliColumn V ⊗ₖ (pauliColumn V).map (starRingEnd ℂ)
/-- MD D052(a). Actual window defect applied to one window matrix unit. -/ def sample (V : ParentDirections) (h : ℕ) (ell : Word h) (μ ν : Fin 4) (a b : WindowIndex) : WindowOperator :=
  act (windowDefect V h ell μ ν) (E a b)
/-- MD D052(b). Sum of sample times sample-adjoint over the complete matrix-unit basis. -/ def leftGram (V : ParentDirections) (h : ℕ) (ell : Word h) (μ ν : Fin 4) :=
  ∑ a : WindowIndex, ∑ b : WindowIndex, sample V h ell μ ν a b * (sample V h ell μ ν a b)ᴴ
/-- MD D052(b). Sum of sample-adjoint times sample over the same basis. -/ def rightGram (V : ParentDirections) (h : ℕ) (ell : Word h) (μ ν : Fin 4) :=
  ∑ a : WindowIndex, ∑ b : WindowIndex, (sample V h ell μ ν a b)ᴴ * sample V h ell μ ν a b
/-- MD D052(c). Unital star algebra generated by the left/right Gram actions and plaquette actions. -/ def typeAlgebra (V : ParentDirections) (h : ℕ) (ell : Word h) : StarSubalgebra ℂ SourceOperator :=
  StarAlgebra.adjoin ℂ {A | ∃ μ ν : Fin 4, μ < ν ∧
    (A = leftAction (leftGram V h ell μ ν) ∨
     A = twoSided (1 : WindowOperator) (rightGram V h ell μ ν) ∨
     A = barred (windowPlaquette V h ell μ ν))}
/-- MD D052(d). An orthogonal projection in the algebra commuting with every algebra element. -/ def IsCentralProjection (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) : Prop :=
  P ∈ A ∧ IsProjection P ∧ ∀ X ∈ A, P * X = X * P
/-- MD D052(d). Nonzero central projection with no proper nonzero central subprojection. -/ def IsMinimalCentral (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) : Prop :=
  IsCentralProjection A P ∧ P ≠ 0 ∧
    ∀ Q, IsCentralProjection A Q → Q * P = Q → Q = 0 ∨ Q = P
theorem central_resolution_unique (A : StarSubalgebra ℂ SourceOperator) : ∃! S : Finset SourceOperator, ∀ P, P ∈ S ↔ IsMinimalCentral A P := by sorry /- MD G018. -/
/-- MD G018. The unique finite set of nonzero minimal central projections of the represented algebra. -/ def allTypes (V : ParentDirections) (h : ℕ) (ell : Word h) :=
  Classical.choose (central_resolution_unique (typeAlgebra V h ell))
/-- MD D053(a). A central component responds nontrivially to at least one actual window defect. -/ def active (V : ParentDirections) (h : ℕ) (ell : Word h) (P : SourceOperator) : Prop :=
  ∃ μ ν : Fin 4, μ < ν ∧ ∃ X : WindowOperator,
    act P (act (windowDefect V h ell μ ν) X) ≠ 0
/-- MD D053(a). Minimal central projections selected by the nonzero-defect criterion. -/ def retainedTypes (V : ParentDirections) (h : ℕ) (ell : Word h) : Finset SourceOperator := by
  classical
  exact (allTypes V h ell).filter (active V h ell)
/-- MD D053(a). The retained central projections regarded as a label type. -/ abbrev TypeAt (V : ParentDirections) (h : ℕ) (ell : Word h) := ↥(retainedTypes V h ell)
/-- MD D053(b). Sum of the retained central projections. -/ def typeSupport (V : ParentDirections) (h : ℕ) (ell : Word h) : SourceOperator :=
  ∑ P ∈ retainedTypes V h ell, P
/-- MD D054(c). Recording inclusion restricted to the retained defect support. -/ def retainedInclusion (V : ParentDirections) (h : ℕ) (ell : Word h) :=
  sourceInclusion (V h ell) * typeSupport V h ell
theorem derived_type_resolution (V : ParentDirections) (hV : UnitaryDirections V) (h : ℕ) (ell : Word h) : (∀ c : TypeAt V h ell, IsProjection c.val) ∧ (∀ c d : /- MD C041(a). -/
  TypeAt V h ell, c ≠ d → c.val * d.val = 0) ∧ IsProjection (typeSupport V h ell) ∧ (retainedInclusion V h ell)ᴴ * retainedInclusion V h ell = typeSupport V h
  ell ∧ ∀ μ ν : Fin 4, μ < ν → ∀ X : WindowOperator, act (typeSupport V h ell) (act (windowDefect V h ell μ ν) X) = act (windowDefect V h ell μ ν) X := by sorry
/-- MD D053(c). Index type for m tensor factors, with a singleton at m=0. -/ def Copies (ι : Type) : ℕ → Type | 0 => Unit | m+1 => ι × Copies ι m
/-- MD D053(c). Finite coordinate structure on tensor-power indices. -/ instance copiesFinite (ι : Type) [Fintype ι] : (m : ℕ) → Fintype (Copies ι m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m+1 => letI := copiesFinite ι m; inferInstanceAs (Fintype (ι × Copies ι m))
/-- MD D053(c). Decidable equality of tensor-power indices. -/ instance copiesEq (ι : Type) [DecidableEq ι] : (m : ℕ) → DecidableEq (Copies ι m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m+1 => letI := copiesEq ι m; inferInstanceAs (DecidableEq (ι × Copies ι m))
/-- MD D054(c). Tensor power of a matrix, with the identity for zero factors. -/ def copyMap {ι κ : Type} [Fintype ι] [DecidableEq ι] (A : Matrix κ ι ℂ) :
    (m : ℕ) → Matrix (Copies κ m) (Copies ι m) ℂ
  | 0 => (1 : Operator Unit)
  | m+1 => A ⊗ₖ copyMap A m
/-- MD D054(a). Four-symbol history associated with one record matrix-unit label. -/ def recordWord (p : RecordIndex) : Word 4 := (((((),p.1.1),p.1.2),p.2.1),p.2.2)
/-- MD D054(c). Concatenates the four-symbol records of the m tensor factors. -/ def copyWord : (m : ℕ) → Copies RecordIndex m → Word (4*m)
  | 0, _ => ()
  | m+1, (p,r) => cast (congrArg Word ((Nat.add_comm 4 (4*m)).trans (Nat.mul_succ 4 m).symm))
      (appendWord (recordWord p) (4*m) (copyWord m r))
/-- MD N000. Continuation beginning with μ and followed by η. -/ def firstWord (L : ℕ) (μ : Fin 4) (η : Word L) : Word (L+1) :=
  cast (congrArg Word (Nat.add_comm 1 L)) (appendWord (k:=1) ((),μ) L η)
/-- MD D055(a). Root-history matrix obtained by tracing the window blocks of Ω. -/ def historyMatrix (V : ParentDirections) (n : ℕ) : Operator (Word n) :=
  fun η ξ => Matrix.trace (omegaBlock V 0 () n η ξ)
/-- MD D055(a). Block of the root-history matrix with the fixed local prefix j. -/ def prefixMatrix (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) : Operator (Word n) :=
  fun η ξ => historyMatrix V (k+n) (appendWord j n η) (appendWord j n ξ)
/-- MD D055(b). Prefix matrix regrouped into future histories and m four-symbol record factors. -/
def jointRecord (V : ParentDirections) (k : ℕ) (j : Word k) (L m : ℕ) : Operator (Word L × Copies RecordIndex m) := fun (η,a) (ξ,b) =>
  prefixMatrix V k j (L+4*m) (appendWord η (4*m) (copyWord m a))
    (appendWord ξ (4*m) (copyWord m b))
/-- MD D055(b). Compression of the joint record by the tensor power of the retained inclusion. -/ def rawCarrierState (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) : Operator (Word L × Copies SourceIndex m) :=
  ((1 : Operator (Word L)) ⊗ₖ copyMap (retainedInclusion V h ell) m)ᴴ *
    jointRecord V k j L m *
    ((1 : Operator (Word L)) ⊗ₖ copyMap (retainedInclusion V h ell) m)
/-- MD D044. Ordered product of the realized child windows from the root to j. -/ def rootPath (V : ParentDirections) : (k : ℕ) → Word k → WindowOperator
  | 0, _ => 1
  | k+1, (j,μ) => childWindow V k j μ * rootPath V k j
/-- MD D056(a). Tensor-power adjoint comparison from the represented history to the current history. -/
def carrierFrame (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (m : ℕ) :=
  copyMap (barred (rootPath V k j * (rootPath V h ell)ᴴ)) m
/-- MD D056(b). Joint history/carrier operator expressed in the current local frame. -/ def jointState (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) :=
  adjointAction ((1 : Operator (Word L)) ⊗ₖ carrierFrame V h ell k j m)
    (rawCarrierState V h ell k j L m)
/-- MD G020. The μ-selected diagonal block of the incoming joint operator. -/ def selectedIncoming (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) : Operator (Word L × Copies SourceIndex m) := fun (η,a) (ξ,b) =>
  jointState V h ell k j (L+1) m (firstWord L μ η,a) (firstWord L μ ξ,b)
/-- MD G020. Identity on future records tensored with the child-window comparisons on carrier factors. -/ def stepComparison (V : ParentDirections) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) :=
  (1 : Operator (Word L)) ⊗ₖ copyMap (barred (childWindow V k j μ)) m
/-- MD D058(a). Sum of a type projection acting in each of the m tensor factors. -/ def count (P : SourceOperator) : (m : ℕ) → Operator (Copies SourceIndex m)
  | 0 => 0
  | m+1 => P ⊗ₖ (1 : Operator (Copies SourceIndex m)) +
      (1 : SourceOperator) ⊗ₖ count P m
/-- MD D058(b). The type-count operator transported into the current frame. -/ def countInFrame (V : ParentDirections) (h : ℕ) (ell : Word h) (c : TypeAt V h ell) (k : ℕ) (j : Word k) (m : ℕ) :=
  adjointAction (carrierFrame V h ell k j m) (count c.val m)
/-- MD D057(a). Real four-dimensional event-coordinate vectors. -/ abbrev EventPoint := Fin 4 → ℝ
/-- MD D057(a). Event coordinates for each length-L continuation label. -/ abbrev EventQuery (L : ℕ) := Word L → EventPoint
/-- MD D057(b). Conjugation sign of a pair of Pauli labels. -/ def pauliCharacter (s η : Fin 4) : ℝ := if s=0 ∨ η=0 ∨ s=η then 1 else -1
/-- MD D057(b). Product of the Pauli conjugation signs along two histories. -/ def fourierKernel : (L : ℕ) → Word L → Word L → ℝ
  | 0, _, _ => 1
  | L+1, (s,σ), (η,μ) => fourierKernel L s η * pauliCharacter σ μ
/-- MD D057(c). Normalized Pauli–Fourier coefficient of one event-coordinate component. -/ def fourierCoefficient (L : ℕ) (x : EventQuery L) (α : Fin 4) (s : Word L) : ℝ :=
  (4^L : ℝ)⁻¹ * ∑ η : Word L, x η α * fourierKernel L s η
/-- MD D057(c). Reconstruction of event coordinates from their Pauli–Fourier coefficients. -/ def fourierPosition (L : ℕ) (a : Fin 4 → Word L → ℝ) : EventQuery L :=
  fun η α => ∑ s : Word L, a α s * fourierKernel L s η
theorem kernel_is_pauli_trace (L : ℕ) (s η : Word L) : (fourierKernel L s η : ℂ) = ((2 : ℂ)^L)⁻¹ * Matrix.trace ((Q L η)ᴴ * Q L s * Q L η * (Q L s)ᴴ) := by sorry
/-- MD D057(a). Diagonal record operator containing one event-coordinate component. -/ def coordinateObservable (L : ℕ) (x : EventQuery L) (α : Fin 4) : Operator (Word L) :=
  Matrix.diagonal (fun η => (x η α : ℂ))
/-- MD D057(c). Diagonal projector selecting all records whose event coordinates belong to M. -/ def eventProjection (L : ℕ) (x : EventQuery L) (M : Set EventPoint) : Operator (Word L) := by
  classical
  exact Matrix.diagonal (fun η => if x η ∈ M then 1 else 0)
/-- MD D058(c). Event-region selection on records tensored with the represented type count. -/
def regionalCount (V : ParentDirections) (h : ℕ) (ell : Word h) (c : TypeAt V h ell) (k : ℕ) (j : Word k) (L m : ℕ) (x : EventQuery L) (M : Set EventPoint) :=
  eventProjection L x M ⊗ₖ countInFrame V h ell c k j m
theorem fourier_trace_representation (L : ℕ) (x : EventQuery L) : fourierPosition L (fourierCoefficient L x) = x ∧ (∀ α β, coordinateObservable L x α * /- MD G021. -/
  coordinateObservable L x β = coordinateObservable L x β * coordinateObservable L x α) ∧ ∀ M, IsProjection (eventProjection L x M) := by sorry
/-- MD D058(c). Joint-state trace of the regional type-count operator. -/ def regionalValue (V : ParentDirections) (h : ℕ) (ell : Word h) (c : TypeAt V h ell) (k : ℕ) (j : Word k) (L m : ℕ) (x : EventQuery L) (M : Set EventPoint) : ℂ :=
  Matrix.trace (jointState V h ell k j L m * regionalCount V h ell c k j L m x M)
/-- MD D059. Partial trace over the records and all carrier factors except the first. -/ def firstMarginal {L m : ℕ} (R : Operator (Word L × Copies SourceIndex (m+1))) : SourceOperator := fun a b => ∑ η : Word L, ∑ r : Copies SourceIndex m,
      R (η,(a,r)) (η,(b,r))
/-- MD D059. Operator on the first carrier factor with identities on records and remaining factors. -/
def firstObservable (L m : ℕ) (B : SourceOperator) : Operator (Word L × Copies SourceIndex (m+1)) :=
  fun (η,(a,r)) (ξ,(b,s)) => if η = ξ ∧ r = s then B a b else 0
theorem nonlocal_restriction {L m : ℕ} (R : Operator (Word L × Copies SourceIndex (m+1))) (hR : R.PosSemidef) : (firstMarginal R).PosSemidef ∧ ∀ Y : /- MD G023. -/
  SourceOperator, (∀ B : SourceOperator, Matrix.trace (Y * B) = Matrix.trace (R * firstObservable L m B)) ↔ Y = firstMarginal R := by sorry
theorem path_conditional_event_description (V : ParentDirections) (hV : UnitaryDirections V) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4) : /- MD G022. -/
  ∃! R : Operator (Word L × Copies SourceIndex m), R.PosSemidef ∧ (∀ X, Matrix.trace (R * X) = Matrix.trace (selectedIncoming V h ell k j L m μ * adjointAction
  (stepComparison V k j L m μ)ᴴ X)) ∧ ∀ (c : TypeAt V h ell) (x : EventQuery L) (M : Set EventPoint), Matrix.trace (R * regionalCount V h ell c (k+1) (j,μ) L m
  (fourierPosition L (fourierCoefficient L x)) M) = regionalValue V h ell c (k+1) (j,μ) L m x M := by sorry
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable
/-- MD D062(c). Real 4-by-4 matrices for event bases, metrics and transports. -/ abbrev EventMatrix := Matrix (Fin 4) (Fin 4) ℝ
/-- MD D062(a). Hermitian Pauli matrix representing the real four-vector v. -/ def pauliCarrier (v : EventPoint) : Operator (Fin 2) :=
  ∑ α : Fin 4, (v α : ℂ) • pauli α
/-- MD G024(a). Signed quadratic form with one positive temporal and three negative spatial squares. -/ def minkowskiInterval (v : EventPoint) : ℝ :=
  (v 0)^2 - (v 1)^2 - (v 2)^2 - (v 3)^2
/-- MD N002(b). Coefficient matrix diag(1,−1,−1,−1) of the Pauli determinant. -/ def minkowskiForm : EventMatrix := Matrix.diagonal ![1,-1,-1,-1]
/-- MD N004. A real matrix congruent to the Minkowski form by an invertible real basis change. -/ def IsLorentzMetric (g : EventMatrix) : Prop :=
  ∃ B : EventMatrix, Matrix.det B ≠ 0 ∧ g = Bᵀ * minkowskiForm * B
theorem pauli_interval (v : EventPoint) : (pauliCarrier v)ᴴ = pauliCarrier v ∧ Matrix.det (pauliCarrier v) = (minkowskiInterval v : ℂ) := by sorry /- MD G024(a). -/
section Polar
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- MD D062(b.ii). Spectral square root of the positive part of Hermitian A; zero for non-Hermitian A. -/ def positiveSqrt (A : Operator ι) : Operator ι :=
  if h : A.IsHermitian then
    let U : Operator ι := h.eigenvectorUnitary
    U * Matrix.diagonal (fun i => (Real.sqrt (h.eigenvalues i) : ℂ)) * Uᴴ
  else 0
/-- MD D062(b.ii). Polar partial isometry of A, using zero inverse on its kernel. -/ def Pol (A : Operator ι) : Operator ι :=
  let h := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Operator ι := h.eigenvectorUnitary
  A * U * Matrix.diagonal (fun i => ((Real.sqrt (h.eigenvalues i))⁻¹ : ℂ)) * Uᴴ
/-- MD D062(b.i). Hilbert–Schmidt norm of A. -/ def hsLength (A : Operator ι) : ℝ := Real.sqrt (pairing A A).re
/-- MD D062(b.i). Hilbert–Schmidt normalization of A; zero when A is zero. -/ def normalizedQ (A : Operator ι) : Operator ι := (hsLength A : ℂ)⁻¹ • A
/-- MD D062(b.i). Outer product of the normalized operator with itself; zero when A is zero. -/ def normalizedCorner (A : Operator ι) : Superoperator ι :=
  rawOuter (normalizedQ A) (normalizedQ A)
end Polar
/-- MD N003(a). Predecessor operator embedded in the child grade by the parent direction. -/
def predecessorQ (V : ParentDirections) (k : ℕ) (j : Word k) : Operator (FrameIndex (k+1)) := Q k j ⊗ₖ act (V k j) 1
/-- MD N003(a); G024(b). The selected Pauli-line component of the predecessor in the child grade. -/ def selectedQ (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) : Operator (FrameIndex (k+1)) := Q k j ⊗ₖ act (pauliLine μ) (act (V k j) 1)
/-- MD G024(b). Polar comparison obtained from the selected and predecessor corner square roots. -/ def polarStep (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  Pol (positiveSqrt (normalizedCorner (selectedQ V k j μ)) *
    positiveSqrt (normalizedCorner (predecessorQ V k j)))
theorem bures_temporal_ray (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (μ : Fin 4) (hμ : selectedQ V k j μ ≠ 0) : pairing /- MD G024(b). -/
  (selectedQ V k j μ) (predecessorQ V k j) = pairing (selectedQ V k j μ) (selectedQ V k j μ) ∧ 0 < (pairing (selectedQ V k j μ) (predecessorQ V k j)).re ∧
  polarStep V k j μ = (((hsLength (selectedQ V k j μ) * hsLength (predecessorQ V k j) : ℝ) : ℂ)⁻¹) • rawOuter (selectedQ V k j μ) (predecessorQ V k j) ∧
  (polarStep V k j μ)ᴴ * polarStep V k j μ = normalizedCorner (predecessorQ V k j) ∧ polarStep V k j μ * (polarStep V k j μ)ᴴ = normalizedCorner (selectedQ V k
  j μ) ∧ adjointAction (polarStep V k j μ) (normalizedCorner (predecessorQ V k j)) = normalizedCorner (selectedQ V k j μ) := by sorry
theorem receiving_temporal_line (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (μ : Fin 4) (hμ : selectedQ V k j μ ≠ 0) : /- MD G024(b). -/
  normalizedCorner (selectedQ V k j μ) = frameCorner (k+1) (j,μ) ∧ adjointAction (liftWindow k (windowLeft μ))ᴴ (normalizedCorner (selectedQ V k j μ)) =
  frameCorner (k+1) (j,0) ∧ adjointAction (windowLeft μ)ᴴ (pauliLine μ) = pauliLine 0 := by sorry
/-- MD D064(a.ii). Diagonal restriction of S in the matrix-unit basis of window operator space. -/ def recordRestriction (S : Superoperator WindowIndex) : Superoperator WindowIndex :=
  ∑ α : WindowIndex × WindowIndex, T α α * S * T α α
/- Solution III.2(iv), Canonical restriction to the local record algebra: recordConditionalExpectation_unique.
   The ordered matrix-unit corners determine the only record-algebra element with these corner compressions. -/
theorem record_restriction_unique (S Y : Superoperator WindowIndex) : (Y ∈ Submodule.span ℂ (Set.range (fun α : WindowIndex × WindowIndex => (T α α : /- MD G028(c). -/
  Superoperator WindowIndex))) ∧ ∀ α, T α α * Y * T α α = T α α * S * T α α) ↔ Y = recordRestriction S := by sorry
/- Solution III.2(iii), The represented marginal curvature, and III.2(iv), Canonical restriction to the local record algebra.
   stationaryRecordCurvature_component applies that restriction to the transported curvature and retains its complex component. -/
theorem record_curvature (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) (μ ν : Fin 4) (α : WindowIndex × WindowIndex) : act /- MD G028(c). -/
  (recordRestriction (representedCurvature V k j L η μ ν)) (E α.1 α.2) = marginalComponent V k j L η μ ν α α • E α.1 α.2 := by sorry
/-- MD D064(a.iii). Sums w over histories whose event coordinates lie in the selected region M. -/
def eventPushforward (L : ℕ) (x : EventQuery L) (w : Word L → ℂ) (M : Set EventPoint) : ℂ := ∑ η : Word L, if x η ∈ M then w η else 0
/- Solution III.2(i), The event projector as the forced spectral pushforward: eventProjector_unique.
   The complete label projections resolve the commuting event observables, including every label with the same event coordinates. -/
theorem event_projector (L : ℕ) (x : EventQuery L) (M : Set EventPoint) : eventProjection L x M = (∑ η : Word L, if x η ∈ M then E η η else 0) ∧ ∀ P : /- MD G028(c); D057(c). -/
  Operator (Word L), (∀ η, P * E η η = if x η ∈ M then E η η else 0) ↔ P = eventProjection L x M := by sorry
/-- MD D061(a). Diagonal record operator with scalar component o at each continuation label. -/ def recordObservable (L : ℕ) (o : Word L → ℂ) : Operator (Word L) := Matrix.diagonal o
/-- MD D061(a). Record operator tensored with the identity on all carrier factors. -/ def recordLift (L m : ℕ) (A : Operator (Word L)) :=
  A ⊗ₖ (1 : Operator (Copies SourceIndex m))
/-- MD D061(c). Joint-state trace of a record component selected by event region M. -/
def eventNumerator (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) : ℂ :=
  Matrix.trace (R * recordLift L m (eventProjection L x M * recordObservable L o))
/-- MD D061(b). Joint-state trace of the event-region projector lifted to all carrier factors. -/ def eventWeight (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L) (M : Set EventPoint) : ℂ :=
  eventNumerator L m R x (fun _ => 1) M
/-- MD D061(c). Singleton-event numerator divided by its weight, used at positive event weight. -/ def snapshotValue (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L) (o : Word L → ℂ) (p : EventPoint) : ℂ :=
  eventNumerator L m R x o {p} / eventWeight L m R x {p}
/- Solution III.2(v), The forced curvature pushforward: expand the trace using the common event-label resolution.
   The joint-state proof is PartVRegionalCount.value_leaf_sum; the actual curvature input first uses III.2(iv)'s record restriction. -/
theorem snapshot_reduction (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) : /- MD C043(a). -/
  eventNumerator L m R x o M = ∑ η : Word L, if x η ∈ M then o η * Matrix.trace (R * recordLift L m (E η η)) else 0 := by sorry
/- Solution III.2(v), The forced curvature pushforward; joint-state trace expansion: PartVRegionalCount.value_leaf_sum.
   Substitute the G or T coefficient array for o to obtain both regional pushforwards in D064(a.iii). -/
theorem event_pushforward (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) : /- MD G028(c). -/
  eventNumerator L m R x o M = eventPushforward L x (fun η => Matrix.trace (R * recordLift L m (E η η)) * o η) M := by sorry
/- Solution III.2(vi), Reduced curvature as the unique conditional value: stationaryRecordReducedCurvature_unique_at_positive.
   The positive event weight is nonzero; division gives the unique conditional value for either coefficient array. -/
theorem snapshot_unique (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (x : EventQuery L) (o : Word L → ℂ) (p : EventPoint) (hp : 0 < /- MD C043(a); G028(c). -/
  (eventWeight L m R x {p}).re) : eventWeight L m R x {p} * snapshotValue L m R x o p = eventNumerator L m R x o {p} ∧ ∃! z : ℂ, eventWeight L m R x {p} * z =
  eventNumerator L m R x o {p} := by sorry
/-- MD D062(b.iii). Prefix record normalized by its trace, with the state interpretation at positive trace. -/ def futureRecord (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :=
  (Matrix.trace (prefixMatrix V k j L))⁻¹ • prefixMatrix V k j L
/-- MD D062(b.iii). Future-grade operator coordinates together with their continuation labels. -/ abbrev FutureIndex (k L : ℕ) := (FrameIndex (k+L) × FrameIndex (k+L)) × Word L
/-- MD D062(b.iii). Maps each continuation label to its normalized future-frame vector with the same record. -/ def futureInclusion (k : ℕ) (j : Word k) (L : ℕ) : Matrix (FutureIndex k L) (Word L) ℂ := fun (a,η) ξ =>
  if η = ξ then vec (normalizedQ (Q (k+L) (appendWord j L η))) a else 0
/-- MD D062(b.iii). Conjugates the record matrix into the coherent future-frame representation. -/ def futureAssembly (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) :=
  futureInclusion k j L * R * (futureInclusion k j L)ᴴ
/-- MD D062(b.iii). Future-frame representation of the trace-normalized prefix record. -/ def futureState (V : ParentDirections) (k : ℕ) (j : Word k) (L : ℕ) :=
  futureAssembly k j L (futureRecord V k j L)
theorem future_rank (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) : (futureAssembly k j L R).rank = R.rank ∧ (R.PosSemidef → (futureAssembly k j L /- MD C043(b). -/
  R).PosSemidef) ∧ Matrix.trace (futureAssembly k j L R) = Matrix.trace R := by sorry
/-- MD C043(c). Separates the first branch symbol from the rest of a continuation. -/ def splitFirst : (n : ℕ) → Word (n+1) → Fin 4 × Word n | 0, ((),μ) => (μ,()) | n+1, (η,ν) => let (μ,ξ) := splitFirst n η; (μ,(ξ,ν))
/-- MD C043(c). Regroups one future symbol into the current history at fixed total length. -/ def recordRegroup (k n : ℕ) : Word k × Word (n+1) ≃ Word (k+1) × Word n where
  toFun := fun (j,η) => let (μ,ξ) := splitFirst n η; ((j,μ),ξ)
  invFun := fun ((j,μ),ξ) => (j,firstWord n μ ξ)
  left_inv := by sorry
  right_inv := by sorry
/-- MD C043(c). Permutation matrix implementing the history/future regrouping. -/ def regroupMatrix (k n : ℕ) : Matrix (Word (k+1) × Word n) (Word k × Word (n+1)) ℂ :=
  fun b a => if recordRegroup k n a = b then 1 else 0
theorem record_regroup (k n : ℕ) : (∀ j μ η, recordRegroup k n (j,firstWord n μ η) = ((j,μ),η)) ∧ (regroupMatrix k n)ᴴ * regroupMatrix k n = 1 ∧ /- MD C043(c). -/
  regroupMatrix k n * (regroupMatrix k n)ᴴ = 1 ∧ Fintype.card (Word k × Word (n+1)) = 4^(k+n+1) ∧ Fintype.card (Word (k+1) × Word n) = 4^(k+n+1) := by sorry
/-- MD D062(c). Event coordinates, an embedding of real directions and real branch transports to be realized. -/ structure EventRepresentation where
  events : (k : ℕ) → Word k → (L : ℕ) → EventQuery L
  tangent : (k : ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator
  transport : (k : ℕ) → Word k → Fin 4 → EventMatrix
/-- MD D062(f). Selects the μ block, subtracts its one-hop origin and applies the branch transport. -/ def advanceEventObservable (g : EventRepresentation) (k : ℕ) (j : Word k) (n : ℕ) (μ : Fin 4) (A : Fin 4 → Operator (Word (n+1))) : Fin 4 → Operator (Word n) :=
  fun α => ∑ β : Fin 4, (g.transport k j μ α β : ℂ) •
    ((A β).submatrix (firstWord n μ) (firstWord n μ) -
      (g.events k j 1 ((),μ) β : ℂ) • (1 : Operator (Word n)))
/-- MD D062(f). Selected μ block of a lifted coordinate observable before rebasing. -/
def selectedCoordinate (g : EventRepresentation) (k : ℕ) (j : Word k) (n m : ℕ) (μ α : Fin 4) : Operator (Word n × Copies SourceIndex m) :=
  fun (η,a) (ξ,b) => recordLift (n+1) m
    (coordinateObservable (n+1) (g.events k j (n+1)) α)
    (firstWord n μ η,a) (firstWord n μ ξ,b)
theorem coordinate_fourier (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (α : Fin 4) : coordinateObservable L (g.events k j L) α = ∑ s : Word L, /- MD G021. -/
  (fourierCoefficient L (g.events k j L) α s : ℂ) • Matrix.diagonal (fun η => (fourierKernel L s η : ℂ)) := by sorry
/-- MD D062(d). Matrix whose columns are the four one-hop event displacement vectors. -/ def eventBasis (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) : EventMatrix := fun α μ => g.events k j (L+1) (η,μ) α - g.events k j L η α
/-- MD D062(d). Minkowski form represented through the inverse event-basis matrix. -/ def leafMetric (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :=
  ((eventBasis g k j L η)⁻¹)ᵀ * minkowskiForm * (eventBasis g k j L η)⁻¹
/-- MD D063(a). Commutator of the two real event-direction transports. -/ def tangentCurvature (g : EventRepresentation) (k : ℕ) (j : Word k) (μ ν : Fin 4) :=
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
/-- MD G028(a). Real source coefficients to be constructed independently from the window defects; value pending. -/ abbrev sourceCoefficients (D : Fin 4 → Fin 4 → Superoperator WindowIndex) : EventMatrix := by sorry
/-- MD G028(a). Derived common normalization required by the source identity; value pending. -/ abbrev sourceNormalization : ℝ := by sorry
/-- MD N005. Independent source coefficients of the actual defect family in its intrinsic Pauli basis. -/ def intrinsicSource (V : ParentDirections) (k : ℕ) (j : Word k) : EventMatrix :=
  sourceCoefficients (windowDefect V k j)
/-- MD D064(a). Intrinsic source matrix transformed covariantly into the event-coordinate basis. -/ def leafSource (V : ParentDirections) (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :=
  ((eventBasis g k j L η)⁻¹)ᵀ *
    intrinsicSource V (k+L) (appendWord j L η) *
    (eventBasis g k j L η)⁻¹
/-- MD D064(a). Diagonal record of one represented source component. -/ def sourceRecord (V : ParentDirections) (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (α β : Fin 4) :=
  recordObservable L (fun η => (leafSource V g k j L η α β : ℂ))
/-- MD D063(c). Diagonal record of one represented temporal-direction component. -/ def temporalRecord (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (α : Fin 4) :=
  recordObservable L (fun η => (eventBasis g k j L η α 0 : ℂ))
/-- MD D063(c). Diagonal record of one event-coordinate component of the closed transport loop. -/ def holonomyRecord (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (μ ν α β : Fin 4) := recordObservable L (fun η =>
  ((eventBasis g k j L η * tangentLoop g (k+L) (appendWord j L η) μ ν *
    (eventBasis g k j L η)⁻¹) α β : ℂ))
/-- MD D064(a). Diagonal record of one represented Einstein component. -/ def einsteinRecord (g : EventRepresentation) (k : ℕ) (j : Word k) (L : ℕ) (α β : Fin 4) :=
  recordObservable L (fun η => (leafEinstein g k j L η α β : ℂ))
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
theorem geometric_common_action (V : ParentDirections) (hV : UnitaryDirections V) (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word /- MD G026(c). -/
  k) (μ ν : Fin 4) (v : EventPoint) : act (windowCurvature V k j μ ν) (g.tangent k j v) = g.tangent k j (tangentCurvature g k j μ ν *ᵥ v) ∧ act (windowDefect V
  k j μ ν) (g.tangent k j v) = g.tangent k j ((tangentLoop g k j μ ν - 1) *ᵥ v) := by sorry
theorem defect_type_detects_geometry (V : ParentDirections) (hV : UnitaryDirections V) (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : /- MD G026(d). -/
  Word k) (μ ν : Fin 4) (hμν : μ < ν) (v : EventPoint) (hv : tangentCurvature g k j μ ν *ᵥ v ≠ 0) : ∃ c : TypeAt V k j, ∃ X : WindowOperator, act c.val (act
  (windowDefect V k j μ ν) X) ≠ 0 := by sorry
/-- MD D063(c). Event-conditioned componentwise average of the represented metric, at positive weight. -/ def reducedMetric (g : EventRepresentation) (k : ℕ) (j : Word k) (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (p : EventPoint) : EventMatrix :=
  fun α β => (snapshotValue L m R (g.events k j L)
    (fun η => (leafMetric g k j L η α β : ℂ)) p).re
/-- MD D063(c). Event-conditioned componentwise average of the represented Ricci matrix, at positive weight. -/ def reducedRicci (g : EventRepresentation) (k : ℕ) (j : Word k) (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (p : EventPoint) : EventMatrix :=
  fun α β => (snapshotValue L m R (g.events k j L)
    (fun η => (leafRicci g k j L η α β : ℂ)) p).re
/-- MD D063(d). Contraction of reduced Ricci with the inverse reduced metric. -/
def reducedScalar (g : EventRepresentation) (k : ℕ) (j : Word k) (L m : ℕ) (R : Operator (Word L × Copies SourceIndex m)) (p : EventPoint) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, (reducedMetric g k j L m R p)⁻¹ α β *
    reducedRicci g k j L m R p α β
theorem reduced_geometry (V : ParentDirections) (g : EventRepresentation) (hg : RealizesGeometry V g) (k : ℕ) (j : Word k) (L m : ℕ) (R : Operator (Word L /- MD G027(b). -/
  × Copies SourceIndex m)) (hR : R.PosSemidef) (p : EventPoint) (hp : 0 < (eventWeight L m R (g.events k j L) {p}).re) : IsLorentzMetric (reducedMetric g k j L
  m R p) ∧ ∀ α β, (snapshotValue L m R (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) p).re = reducedRicci g k j L m R p α β - reducedScalar g k j
  L m R p / 2 * reducedMetric g k j L m R p α β := by sorry
/-- MD G028(b). Nonzero derived normalization and the Einstein–source identity at every represented frame. -/ def FieldIdentity (V : ParentDirections) (g : EventRepresentation) : Prop :=
  sourceNormalization ≠ 0 ∧ ∀ k j L η,
    leafEinstein g k j L η = sourceNormalization • leafSource V g k j L η
/- Solution III.3(iv), The operator identity and its forced pointwise pushforward: apply the same trace reduction to FieldIdentity.
   This lemma carries the already established identity to events; it does not construct the source or prove FieldIdentity. -/
theorem field_pushforward (V : ParentDirections) (g : EventRepresentation) (hfield : FieldIdentity V g) (k : ℕ) (j : Word k) (L m : ℕ) (R : Operator (Word /- MD G028(c). -/
  L × Copies SourceIndex m)) (α β : Fin 4) : einsteinRecord g k j L α β = (sourceNormalization : ℂ) • sourceRecord V g k j L α β ∧ (∀ M : Set EventPoint,
  eventNumerator L m R (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) M = (sourceNormalization : ℂ) * eventNumerator L m R (g.events k j L) (fun η
  => (leafSource V g k j L η α β : ℂ)) M) ∧ ∀ p : EventPoint, snapshotValue L m R (g.events k j L) (fun η => (leafEinstein g k j L η α β : ℂ)) p =
  (sourceNormalization : ℂ) * snapshotValue L m R (g.events k j L) (fun η => (leafSource V g k j L η α β : ℂ)) p := by sorry
/-- MD G029. Realizes parent directions by complete ambient comparisons with unchanged local compression. -/
def AmbientWindowRealization (I : Type) (S : ℕ → FiniteSupport I) (V : ParentDirections) : Prop := ∀ k j,
  ∃ (e : WindowHilbert →ₗᵢ[ℂ] HSColumns I)
    (W : WindowHilbert ≃ₗᵢ[ℂ] WindowHilbert)
    (U : HSColumns I ≃ₗᵢ[ℂ] HSColumns I),
    (∀ x, compression (S k).space (e x) = 0) ∧
    U ∈ completionEnsemble (S k).space (LinearIsometryEquiv.refl ℂ _) ∧
    (∀ x a, W x a = (V k j *ᵥ fun b => x b) a) ∧ ∀ x, U (e x) = e (W x)
/-- MD G029; G022. Unique positive receiving joint operator reproducing every selected trace and regional count. -/ def PathSnapshotContract (V : ParentDirections) (g : EventRepresentation) : Prop :=
  ∀ h (ell : Word h) k (j : Word k) n m μ,
    ∃! R : Operator (Word n × Copies SourceIndex m), R.PosSemidef ∧
      (∀ X, Matrix.trace (R * X) =
        Matrix.trace (selectedIncoming V h ell k j n m μ *
          adjointAction (stepComparison V k j n m μ)ᴴ X)) ∧
      ∀ (c : TypeAt V h ell) (M : Set EventPoint),
        Matrix.trace (R * regionalCount V h ell c (k+1) (j,μ) n m
          (g.events (k+1) (j,μ) n) M) =
        regionalValue V h ell c (k+1) (j,μ) n m (g.events (k+1) (j,μ) n) M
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
theorem interval_snapshot_advance (V : ParentDirections) (hV : UnitaryDirections V) (g : EventRepresentation) (hg : RealizesGeometry V g) (h : ℕ) (ell : /- MD C044. -/
  Word h) (k : ℕ) (j : Word k) (n m : ℕ) (μ : Fin 4) (reference p : EventPoint) : coordinateObservable n (g.events (k+1) (j,μ) n) = advanceEventObservable g k j
  n μ (coordinateObservable (n+1) (g.events k j (n+1))) ∧ snapshotValue n m (jointState V h ell (k+1) (j,μ) n m) (g.events (k+1) (j,μ) n)
  (geometricIntervalComponents g (k+1) (j,μ) n reference) p = Matrix.trace (selectedIncoming V h ell k j n m μ * adjointAction (stepComparison V k j n m μ)ᴴ
  (recordLift n m (eventProjection n (g.events (k+1) (j,μ) n) {p} * recordObservable n (geometricIntervalComponents g (k+1) (j,μ) n reference)))) / Matrix.trace
  (selectedIncoming V h ell k j n m μ * adjointAction (stepComparison V k j n m μ)ᴴ (recordLift n m (eventProjection n (g.events (k+1) (j,μ) n) {p}))) := by sorry
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part10Draft
open Part8Draft Part9Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
/-- MD D066(a). Labels for a direction pair and a window matrix unit in the defect sample family. -/ abbrev SampleIndex := (Fin 4 × Fin 4) × SourceIndex
/-- MD D066(a). Sector projections of the actual μ<ν defect samples; zero for the other ordered pairs. -/ def sectorSamples (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) (q : SampleIndex) : WindowOperator :=
  if q.1.1 < q.1.2 then act c.val (sample V k j q.1.1 q.1.2 q.2.1 q.2.2) else 0
/-- MD D066(b). Positive operator summing both left and right Gram contributions of a finite sample family. -/
def sampleQuadratic {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] (X : τ → Operator ι) : Operator ι := ∑ q, ((X q)ᴴ * X q + X q * (X q)ᴴ)
/-- MD D066(b). Inclusion of the three normalized spatial Pauli directions into the window matrix coordinates. -/ def spatialEmbedding : Matrix WindowIndex (Fin 3) ℂ :=
  fun a s => normalizedPauli s.succ a.1 a.2
/-- MD D066(b). Defect-sample quadratic operator restricted to the three spatial Pauli directions. -/ def sectorQuadratic (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : Operator (Fin 3) :=
  spatialEmbeddingᴴ * sampleQuadratic (sectorSamples V k j c) * spatialEmbedding
theorem spatialEmbedding_spec : spatialEmbeddingᴴ * spatialEmbedding = 1 ∧ spatialEmbedding * spatialEmbeddingᴴ = spatialProjection := by sorry
theorem sampleQuadratic_basis_independent {ι τ : Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] (X : τ → Operator ι) (U : Operator τ) (hU :
  IsMatrixUnitary U) : sampleQuadratic (fun q => ∑ r, U r q • X r) = sampleQuadratic X := by sorry
/-- MD G031. Specifies the spatial quadratic form as the sum of squared sample and adjoint-sample responses. -/ def RepresentsDefectQuadratic (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) (A : Operator (Fin 3)) : Prop := ∀ v : Fin 3 → ℂ,
    dotProduct (star v) (A *ᵥ v) = ∑ q : SampleIndex,
      (dotProduct (star (sectorSamples V k j c q *ᵥ (spatialEmbedding *ᵥ v)))
        (sectorSamples V k j c q *ᵥ (spatialEmbedding *ᵥ v)) +
      dotProduct (star ((sectorSamples V k j c q)ᴴ *ᵥ (spatialEmbedding *ᵥ v)))
        ((sectorSamples V k j c q)ᴴ *ᵥ (spatialEmbedding *ᵥ v)))
theorem sectorQuadratic_characterization (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : RepresentsDefectQuadratic V k j c (sectorQuadratic V k
  j c) ∧ ∀ A, RepresentsDefectQuadratic V k j c A → A = sectorQuadratic V k j c := by sorry
theorem sectorQuadratic_pos (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : (sectorQuadratic V k j c).PosSemidef := by sorry
section Spectral
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- MD G031. Orthogonal projection whose fixed space is the level eigenspace of A. -/ def IsEigenProjection (A : Operator ι) (level : ℝ) (P : Operator ι) : Prop :=
  IsProjection P ∧ ∀ v : ι → ℂ, P *ᵥ v = v ↔ A *ᵥ v = (level : ℂ) • v
end Spectral
/-- MD G031. Three nonnegative eigenvalues of the sector quadratic, counted with multiplicity. -/ def spectralLevels (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : Fin 3 → ℝ :=
  (sectorQuadratic_pos V k j c).isHermitian.eigenvalues
theorem three_root_spectrum (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : (∀ g, 0 ≤ spectralLevels V k j c g) ∧ (sectorQuadratic V k j /- MD G031. -/
  c).charpoly = ∏ g : Fin 3, (Polynomial.X - Polynomial.C (spectralLevels V k j c g : ℂ)) := by sorry
/-- MD G034. Superoperator obtained by transporting a type projection through matrix adjunction. -/ def conjugateProjection (P : SourceOperator) : SourceOperator :=
  fun a b => star (P (a.2,a.1) (b.2,b.1))
theorem conjugate_sectors (V : ParentDirections) (k : ℕ) (j : Word k) (c : TypeAt V k j) : ∃! d : TypeAt V k j, d.val = conjugateProjection c.val ∧ /- MD G034. -/
  sectorQuadratic V k j d = sectorQuadratic V k j c := by sorry
/-- MD G033. Real trace as a real-linear functional on Hermitian matrices. -/ def hermitianTrace {ι : Type} [Fintype ι] [DecidableEq ι] :
    selfAdjoint (Operator ι) →ₗ[ℝ] ℝ where
  toFun H := (Matrix.trace (H : Operator ι)).re
  map_add' := by intros; simp
  map_smul' := by intros; simp
theorem generator_counts : Module.finrank ℝ (hermitianTrace (ι := Fin 3)).ker = 8 ∧ Module.finrank ℝ (hermitianTrace (ι := Fin 2)).ker = 3 ∧ Module.finrank /- MD G033. -/
  ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1 := by sorry
theorem generator_covariance (G : Unit32) (h : Generators32) (X : Matrix32) : action32 G (generatorAction32 h X) = Complex.I • (((G.1 : Operator (Fin 3)) * /- MD G033. -/
  (h.1 : Operator (Fin 3)) * (G.1 : Operator (Fin 3))ᴴ) * action32 G X - action32 G X * ((G.2 : Operator (Fin 2)) * (h.2 : Operator (Fin 2)) * (G.2 : Operator
  (Fin 2))ᴴ)) := by sorry
/-- MD G029; G031; G034; C041(c). Canonical active central sectors, positive quadratics, unique spectral projections and conjugate sectors. -/ def CanonicalDefectDecomposition (V : ParentDirections) : Prop := ∀ k j,
  (∃! S : Finset SourceOperator, ∀ P, P ∈ S ↔
    IsMinimalCentral (typeAlgebra V k j) P ∧ active V k j P) ∧
  ∀ c : TypeAt V k j, (sectorQuadratic V k j c).PosSemidef ∧
    (∀ level : ℝ, ∃! P : Operator (Fin 3), IsEigenProjection (sectorQuadratic V k j c) level P) ∧
    ∃! d : TypeAt V k j, d.val = conjugateProjection c.val ∧
      sectorQuadratic V k j d = sectorQuadratic V k j c
end
end PalomarChallenge.Part10Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable
/-- MD G030. Two copies of the window coordinate space for the two linking orientations. -/ abbrev LinkIndex := WindowIndex ⊕ WindowIndex
/-- MD G030. Operators on the direct sum of the two window copies. -/ abbrev LinkOperator := Operator LinkIndex
/-- MD G030. Superoperators on the linking operator space. -/ abbrev LinkAction := Superoperator LinkIndex
/-- MD G030. Embeds a window operator in the upper off-diagonal block, with other blocks zero. -/ def linkUpper (X : WindowOperator) : LinkOperator := Matrix.fromBlocks 0 X 0 0
/-- MD G030. Embeds a window operator in the lower off-diagonal block, with other blocks zero. -/ def linkLower (X : WindowOperator) : LinkOperator := Matrix.fromBlocks 0 0 X 0
/-- MD G030; G034. Applies the type action to each off-diagonal block and annihilates both diagonal blocks. -/ def linkedTypeApply (P : SourceOperator) (X : LinkOperator) : LinkOperator :=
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
/-- MD G030. Complete closed dilation expressed in Pauli coordinates on the window factor. -/ def fullRecordFrame (V : WindowOperator) :=
  ((1 : Operator (Fin 4)) ⊗ₖ pauliCoordinates) * closedDilation V
/-- MD G030. Conjugates the outcome swap into the complete Pauli-record coordinates. -/ def recordBridge (V : WindowOperator) : Operator (Fin 4 × Fin 4) :=
  fullRecordFrame V * (recordSwap ⊗ₖ (1 : WindowOperator)) * (fullRecordFrame V)ᴴ
/-- MD G030. Right multiplication by the record-coordinate bridge. -/ def recordRightBridge (V : WindowOperator) : Operator RecordIndex := twoSided 1 (recordBridge V)
/-- MD G030. Left multiplication by the record-coordinate bridge. -/ def recordLeftBridge (V : WindowOperator) : Operator RecordIndex := twoSided (recordBridge V) 1
/-- MD G030. Adjoint branch comparison acting on both window orientations. -/ def linkStep (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) : LinkAction :=
  barred (Matrix.fromBlocks (childWindow V k j μ) 0 0 (childWindow V k j μ))
/-- MD G030. Projection onto the selected off-diagonal orientation in linking operator space. -/ def linkOrientation (forward : Bool) : LinkAction :=
  if forward then twoSided (Matrix.fromBlocks 1 0 0 0) (Matrix.fromBlocks 0 0 0 1)
  else twoSided (Matrix.fromBlocks 0 0 0 1) (Matrix.fromBlocks 1 0 0 0)
/-- MD G030. Unital star algebra generated by represented type actions and the two orientation projections. -/ def neutralAlgebra (V : ParentDirections) (k : ℕ) (j : Word k) : StarSubalgebra ℂ LinkAction :=
  StarAlgebra.adjoin ℂ {A | (∃ B ∈ typeAlgebra V k j, A = linkedType B) ∨
    A = linkOrientation true ∨ A = linkOrientation false}
/-- MD G030. A unitary in the commutant of the represented type-and-orientation algebra. -/ def IsNeutral (V : ParentDirections) (k : ℕ) (j : Word k) (N : LinkAction) : Prop :=
  IsMatrixUnitary N ∧ ∀ A ∈ neutralAlgebra V k j, Commute N A
/-- MD G017; G030. Two columns given by the normalized temporal and selected Pauli directions. -/ def markedRight (s : Fin 4) : Matrix WindowIndex (Fin 2) ℂ :=
  fun a b => normalizedPauli (if b = 0 then 0 else s) a.1 a.2
/-- MD G017; G030. Represents a 3-by-2 matrix between the marked window supports. -/ def markedMatrix (s : Fin 4) (X : Matrix32) : WindowOperator :=
  spatialEmbedding * X * (markedRight s)ᴴ
/-- MD G030. Scalar phase acting on the three-dimensional factor. -/ def scalarPhaseUnitary (u : unitary ℂ) : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨(u : ℂ) • 1, by
    obtain ⟨hu,hv⟩ := Unitary.mem_iff.mp u.property
    apply Unitary.mem_iff.mpr
    constructor <;> simp only [star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, hu, hv, one_smul]⟩
/-- MD G030. Relative phase on the three-dimensional factor, with identity on the two-dimensional factor. -/ def relativeElement (u : unitary ℂ) : Unit32 :=
  (scalarPhaseUnitary u, 1)
/-- MD G030. Unit complex phase exp(i t), regarded as an element of U(1). -/ def phase (t : ℝ) : unitary ℂ := ⟨Complex.exp ((t : ℂ) * Complex.I), by
  apply Unitary.mem_iff_star_mul_self.mpr
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp⟩
namespace Matched
/-- MD G030. Unitaries on the linking operator space. -/ abbrev LinkedGroup := Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ
/-- MD G030. Unitaries on the complete record. -/ abbrev RecordGroup := Matrix.unitaryGroup RecordIndex ℂ
/-- MD G030. Express both orientations in the same window coordinates. -/ def basis (U : WindowOperator) : LinkAction := barred (Matrix.fromBlocks U 0 0 U)
/-- MD G030. Compare along the ordered continuation. -/ def route (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (η : Word n) := basis (pathComparison V k j n η)
/-- MD G030. Express an action in path coordinates. -/ def inCoordinates (F A : LinkAction) := Fᴴ * A * F
/-- MD G030. Include the two orientations in the record after changing coordinates. -/ def inclusion (P : WindowOperator) (F : LinkAction) := linkRecordInclusion P * F
/-- MD G029; G030. A common embedding extends every record unitary while fixing the local compression. -/ def AllRecordUnitaries (I : Type) (S : ℕ → FiniteSupport I) : Prop := ∀ k,
  ∃ e : EuclideanSpace ℂ RecordIndex →ₗᵢ[ℂ] HSColumns I, (∀ x, compression (S k).space (e x) = 0) ∧ ∀ G : RecordGroup,
  ∃ (W : EuclideanSpace ℂ RecordIndex ≃ₗᵢ[ℂ] EuclideanSpace ℂ RecordIndex) (U : HSColumns I ≃ₗᵢ[ℂ] HSColumns I),
    (∀ x i, W x i = ((G : Operator RecordIndex) *ᵥ fun b => x b) i) ∧
    U ∈ completionEnsemble (S k).space (LinearIsometryEquiv.refl ℂ _) ∧ ∀ x, U (e x) = e (W x)
/-- MD G030. The same continuation is described before and after its first symbol joins the history. -/ def MatchedRecords (V : ParentDirections) (C : Operator RecordIndex) (A : LinkAction) : Prop :=
  ∀ k (j : Word k) (μ : Fin 4) n (η : Word n),
    let ℓ := appendWord (k:=k+1) (j,μ) n η
    let P := V (k+1+n) ℓ
    let F := route V k j (1+n) (appendWord (k:=1) ((),μ) n η)
    let H := route V (k+1) (j,μ) n η
    let T := linkStep V k j μ
    (inclusion P H)ᴴ * inclusion P F = T ∧
    C * inclusion P F = inclusion P F * inCoordinates F A ∧ C * inclusion P H = inclusion P H * inCoordinates H A ∧
    inCoordinates H A * T = T * inCoordinates F A ∧ ∀ c : TypeAt V (k+1+n) ℓ,
    inCoordinates H (linkedType c.val) * T = T * inCoordinates F (linkedType c.val) ∧
    (Commute (inCoordinates H A) (inCoordinates H (linkedType c.val)) ↔ Commute (inCoordinates F A) (inCoordinates F (linkedType c.val)))
/-- MD G030. Only the common scalars fix every selected marked input. -/ def DetectsAction (V : ParentDirections) : Prop := ∀ k j (s : Fin 4), s ≠ 0 → ∀ G : Unit32,
  (∀ X, act (typeSupport V k j) (markedMatrix s X) = markedMatrix s X → action32 G X = X) ↔ G ∈ representation32.ker
/-- MD G030. The left and right action on the complete marked compression in the ternary bimodule. -/ structure MarkedComparison (V : ParentDirections) (s : Fin 4) where
  spatial : s ≠ 0
  complete : ∀ k j, MarkedComplete V k j s
  closed : Unit32 →* RecordGroup
  action : Unit32 →* LinkedGroup
  recording : ∀ k j G, (closed G).val * linkRecordInclusion (V k j) = linkRecordInclusion (V k j) * (action G).val
  transition : ∀ G, MatchedRecords V (closed G).val (action G).val
  matrix_action : ∀ G X, act (action G).val (linkUpper (markedMatrix s X)) = linkUpper (markedMatrix s (action32 G X))
  matrix_adjoint : ∀ G X, act (action G).val (linkLower (markedMatrix s X)ᴴ) = linkLower (markedMatrix s (action32 G X))ᴴ
  scalar_kernel : ∀ G, closed G = 1 ↔ ∃ u : unitary ℂ, G.1.val = (u : ℂ) • 1 ∧ G.2.val = (u : ℂ) • 1
  adjunction : ∀ G X, act (action G).val Xᴴ = (act (action G).val X)ᴴ
/-- MD G030; G034. The central circle on selected sectors agrees with the relative action on both marked orientations. -/ structure RetainedComparison {V : ParentDirections} {s : Fin 4} (M : MarkedComparison V s) where
  closed : unitary ℂ →* RecordGroup
  action : unitary ℂ →* LinkedGroup
  charge : LinkAction
  inclusion : ∀ k j, (linkRecordInclusion (V k j))ᴴ * linkRecordInclusion (V k j) = 1
  forward_record : ∀ k j, linkRecordInclusion (V k j) * linkInsertion true = recordRightBridge (V k j) * sourceInclusion (V k j)
  reverse_record : ∀ k j, linkRecordInclusion (V k j) * linkInsertion false = recordLeftBridge (V k j) * sourceInclusion (V k j)
  recording : ∀ k j u, (closed u).val * linkRecordInclusion (V k j) = linkRecordInclusion (V k j) * (action u).val
  transition : ∀ k j μ u, (action u).val * linkStep V k j μ = linkStep V k j μ * (action u).val
  histories : ∀ u, MatchedRecords V (closed u).val (action u).val
  retained : ∀ k j u, Commute (action u).val (linkedType (typeSupport V k j))
  normalize_upper : ∀ u X, act (action u).val (linkUpper (markedMatrix s X)) = act (M.action (relativeElement u)).val (linkUpper (markedMatrix s X))
  normalize_lower : ∀ u X, act (action u).val (linkLower (markedMatrix s X)ᴴ) = act (M.action (relativeElement u)).val (linkLower (markedMatrix s X)ᴴ)
  forward : ∀ u X, act (action u).val (linkUpper X) = linkUpper ((u : ℂ) • X)
  reverse : ∀ u X, act (action u).val (linkLower Xᴴ) = linkLower (((u : ℂ) • X)ᴴ)
  neutral : ∀ k j u, IsNeutral V k j (action u).val
  neutral_center : ∀ k j u N, IsNeutral V k j N → Commute (action u).val N
  generator : HasDerivAt (fun t : ℝ => (action (phase t)).val) (Complex.I • charge) 0
  hermitian : charge.IsHermitian
  sectors : ∀ k j (c : TypeAt V k j), Commute charge (linkedType c.val)
  charge_resolution : ∀ k j (c : TypeAt V k j) (y : ℝ), ∃! P : LinkAction, IsProjection P ∧ ∀ x : (LinkIndex × LinkIndex) → ℂ, P *ᵥ x = x ↔ linkedType c.val *ᵥ x = x ∧ charge *ᵥ x = (y : ℂ) • x
  conjugate_charge : ∀ X (y : ℝ), act charge X = (y : ℂ) • X → act charge Xᴴ = (-y : ℂ) • Xᴴ
/-- MD G030; G033. The same unitary representations act on both orientations and on the Pauli record. Recompute each defect in the transformed windows. -/ def Recorded {V : ParentDirections} {s : Fin 4} (M : MarkedComparison V s) : Prop :=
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
theorem linked_conjugation (P : SourceOperator) (X : LinkOperator) : act (linkedType (conjugateProjection P)) X = (act (linkedType P) Xᴴ)ᴴ := by sorry /- MD G034. -/
/-- C028 and S.III.3(ii,vi). Reproduce all four effects on the input space. In fixed Pauli
representatives, read the ordered tangent axes from the parent matrix entry (y,x). -/
def EventReading (V : ParentDirections) (g : EventRepresentation) : Prop :=
  (∀ k j i, (∑ μ, (g.events k j 1 ((),μ) i : ℂ) • measurementEffect (V k j) μ) = measurementEffect (V k j) i) ∧
  ∀ k j v, let P := fun i l => ((windowLeft i)ᴴ * pauliLine i)ᴴ * ((windowLeft l)ᴴ * pauliLine l)
           let z := Matrix.trace (P ⟨1,by decide⟩ ⟨2,by decide⟩ * V k j)
           let B := ![pauliLine ⟨0,by decide⟩, P ⟨0,by decide⟩ ⟨3,by decide⟩ + P ⟨3,by decide⟩ ⟨0,by decide⟩, (-Complex.I) • P ⟨0,by decide⟩ ⟨3,by decide⟩ + Complex.I • P ⟨3,by decide⟩ ⟨0,by decide⟩,
             (-1/(z.im : ℂ)) • pauliLine ⟨0,by decide⟩ + ((z.re : ℂ)/z.im) • pauliLine ⟨3,by decide⟩]
           g.tangent k j v = ∑ i, (v i : ℂ) • B i
/-- G025–G029. The same coherent columns determine the labelled intervals under EventReading.
The event map identifies distinct labels. Its pushforward uses the given state, including at zero weight. -/
def DeterminesEvents (V : ParentDirections) (g : EventRepresentation) : Prop :=
  EventReading V g ∧
  (∀ k j μ, g.events k j 1 ((),μ) = Pi.single μ 1) ∧
  (∀ k j n μ (η : Word n), g.events k j (n+1) (firstWord n μ η) = Pi.single μ 1 + (g.transport k j μ)⁻¹ *ᵥ g.events (k+1) (j,μ) n η) ∧
  (∀ W h, UnitaryDirections W → (∀ k j, closedColumn (W k j) = closedColumn (V k j)) → RealizesGeometry W h → EventReading W h →
    W = V ∧ h = g ∧ geometricIntervalComponents h = geometricIntervalComponents g) ∧
  (g.events 0 () 2 (((),⟨0,by decide⟩),⟨3,by decide⟩) = g.events 0 () 2 (((),⟨3,by decide⟩),⟨0,by decide⟩)) ∧
  ∀ k j L m (ρ : Operator (Word L × Copies SourceIndex m)),
    let x := g.events k j L
    (∀ M, eventProjection L x M = ∑ η : Word L, if x η ∈ M then E η η else 0) ∧
    (∀ o M, eventNumerator L m ρ x o M = eventPushforward L x (fun η => Matrix.trace (ρ * Part9Draft.recordLift L m (E η η)) * o η) M) ∧
    ∀ p, ρ.PosSemidef → 0 < (eventWeight L m ρ x {p}).re →
      (∀ o, ∃! z : ℂ, eventWeight L m ρ x {p} * z = eventNumerator L m ρ x o {p}) ∧
      ∀ α β, reducedRicci g k j L m ρ p α β - reducedScalar g k j L m ρ p / ((2 : ℕ) : ℝ) * reducedMetric g k j L m ρ p α β =
        ((sourceNormalization : ℂ) * snapshotValue L m ρ x (fun η => (leafSource V g k j L η α β : ℂ)) p).re
/-- MD C045; G029; G030; G031; G033; G034. For each scalar curvature R in (0,4], a single family of parent windows realizes the geometry and marked symmetry with intrinsic source entry tt equal to -R/2. -/
theorem palomar_challenge : (∃ I : Type, Infinite I) ∧ ∀ (I : Type) [Infinite I], ¬ FiniteDimensional ℂ (positionHilbert I) ∧
    ∀ R : ℝ, 0 < R → R ≤ 4 → ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g : EventRepresentation),
      (∀ k j L η, leafScalar g k j L η = R) ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧
      RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧
      (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧
      DeterminesEvents V g ∧
      (∀ h ell k j L m, 0 < m → jointState V h ell k j L m = 0) ∧
      (∀ h ell (c : TypeAt V h ell) k j L m x M, regionalValue V h ell c k j L m x M = 0) ∧
      ∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M := by sorry
end
end PalomarChallenge.GaugeStatements
