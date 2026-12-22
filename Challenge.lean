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
/-- A001; A002; A003; D001. Complex square-summable functions on the basis-label set I. -/ abbrev positionHilbert (I:Type):= lp (fun _:I => ℂ) 2
/-- D004. Hilbert–Schmidt operators represented by their square-summable columns. -/ abbrev HSColumns (I:Type):= lp (fun _:I => positionHilbert I) 2
/-- A003; D001. The canonical coordinate Hilbert basis of the square-summable space. -/ def discreteBasis (I:Type): HilbertBasis I ℂ (positionHilbert I):= ⟨LinearIsometryEquiv.refl ℂ _⟩
/-- D002. A classically chosen initial basis label in the infinite label set. -/ def initialIndex (I:Type) [Infinite I]: I:= Classical.choice inferInstance
/-- D002. The unit basis vector with the chosen initial label. -/ def initialVector (I:Type) [Infinite I]: positionHilbert I:=
  discreteBasis I (initialIndex I)
/-- D002. The complex line spanned by the initial basis vector. -/ def initialSupport (I:Type) [Infinite I]: Submodule ℂ (positionHilbert I):=
  ℂ ∙ initialVector I
/-- D004. The rank-one operator taking z to x times the inner product of y with z, in column coordinates. -/ def outerColumns {I:Type} (x y:positionHilbert I): HSColumns I:=
  ⟨fun j => star (y j) • x, by apply ((lp.memℓp y).norm.const_mul ‖x‖).mono; intro j; simp [norm_smul, mul_comm]⟩
/-- D009. Closed span of rank-one operators with both defining vectors in S. -/ def supportedColumns {I:Type} (S:Submodule ℂ (positionHilbert I)): Submodule ℂ (HSColumns I):=
  (Submodule.span ℂ {X | ∃ x ∈ S, ∃ y ∈ S, X = outerColumns x y}).topologicalClosure
/-- D004; D009. Completeness of the closed supported Hilbert–Schmidt subspace. -/ instance {I:Type} (S:Submodule ℂ (positionHilbert I)) :
    CompleteSpace (supportedColumns S):= Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
/-- D009. Orthogonal projection onto the supported Hilbert–Schmidt subspace. -/ def compression {I:Type} (S:Submodule ℂ (positionHilbert I)):=
  (supportedColumns S).starProjection
/-- D015. The two complete comparisons have the same compression to the local support. -/ def compatible {I:Type} (S:Submodule ℂ (positionHilbert I)) (U V:HSColumns I ≃ₗᵢ[ℂ] HSColumns I): Prop:=
  compression S * V.toContinuousLinearEquiv.toContinuousLinearMap * compression S =
    compression S * U.toContinuousLinearEquiv.toContinuousLinearMap * compression S
/-- D015. All complete unitary comparisons with the specified local compression. -/ def completionEnsemble {I:Type} (S:Submodule ℂ (positionHilbert I)) (U:HSColumns I ≃ₗᵢ[ℂ] HSColumns I):= {V | compatible S U V}
/-- D002. Rank-one operator on Hilbert–Schmidt space defined by the initial support projector. -/ def globalCorner (I:Type) [Infinite I]: HSColumns I →L[ℂ] HSColumns I:=
  InnerProductSpace.rankOne ℂ (outerColumns (initialVector I) (initialVector I)) (outerColumns (initialVector I) (initialVector I))
/-- A004. The same global operator at every refinement stage. -/ def globalSnapshot {I:Type} (ρ:HSColumns I →L[ℂ] HSColumns I) (_:ℕ):= ρ
section Ambient
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- D005. The least subspace containing S and its image under V. -/ def forwardSupport (S:Submodule ℂ H) (V:H ≃ₗᵢ[ℂ] H): Submodule ℂ H:=
  S ⊔ S.map (V:H →ₗ[ℂ] H)
/-- D029. The component of V on S orthogonal to S. -/ def innovation (S:Submodule ℂ H) [FiniteDimensional ℂ S] (V:H ≃ₗᵢ[ℂ] H): S →L[ℂ] H:=
  ((1 - S.starProjection).comp V.toContinuousLinearEquiv.toContinuousLinearMap).comp S.subtypeL
/-- G002; G003. A unitary support advance with inherited algebra action, intertwining and nonzero support innovation. -/ structure RealizedAdvance (S:Submodule ℂ H) [FiniteDimensional ℂ S] where
  direction:H ≃ₗᵢ[ℂ] H
  inherit:(S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H)
  onSupport:∀ A, (inherit A).comp S.subtypeL = S.subtypeL.comp A
  transport:∀ A, direction.toContinuousLinearEquiv.toContinuousLinearMap.comp (inherit A) =
      (inherit A).comp direction.toContinuousLinearEquiv.toContinuousLinearMap
  advancing:innovation S direction ≠ 0
end Ambient
/-- C004; C005. A finite-dimensional complex subspace of the ambient coordinate Hilbert space. -/ structure FiniteSupport (I:Type) where
  space:Submodule ℂ (positionHilbert I)
  finite:FiniteDimensional ℂ space
attribute [instance] FiniteSupport.finite
/-- G003. The support advance on a finite subspace of the ambient space. -/ abbrev SupportAdvance {I:Type} (S:FiniteSupport I):= RealizedAdvance S.space
/-- D003. Complex matrices indexed by the coordinate type. -/ abbrev Operator (ι:Type):= Matrix ι ι ℂ
/-- D008. Complex matrices on the row-column coordinates of operator space. -/ abbrev Superoperator (ι:Type):= Matrix (ι × ι) (ι × ι) ℂ
section Coordinates
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- D011. Matrix unit with its only nonzero entry, equal to one, at row a and column b. -/ def E (a b:ι): Operator ι:= Matrix.single a b 1
/-- D012. Rank-one map sending matrix unit β to α and every other matrix unit to zero. -/ def T (α β:ι × ι): Superoperator ι:= Matrix.single α β 1
/-- D022. Matrix entries regarded as vector coordinates indexed by row-column pairs. -/ def vec (X:Operator ι) (a:ι × ι): ℂ:= X a.1 a.2
/-- D008. Action of a superoperator on a matrix through its row-column coordinates. -/ def act (F:Superoperator ι) (X:Operator ι): Operator ι:=
  fun a b => (F *ᵥ vec X) (a,b)
/-- D008. The Hilbert–Schmidt inner product, trace of AᴴB. -/ def pairing (A B:Operator ι): ℂ:= Matrix.trace (Aᴴ * B)
/-- D024. Outer product |A)(B| on the operator Hilbert space. -/ def rawOuter (A B:Operator ι): Superoperator ι:= Matrix.vecMulVec (vec A) (star (vec B))
/-- D048. Matrix of the operator-space map X ↦ AXB. -/ def twoSided (A B:Operator ι): Superoperator ι:= A ⊗ₖ Bᵀ
/-- D016. Matrix of left multiplication by A on operator space. -/ def leftAction (A:Operator ι): Superoperator ι:= twoSided A 1
/-- D021. Conjugation of X by U, namely UXUᴴ. -/ def adjointAction (U X:Operator ι): Operator ι:= U * X * Uᴴ
/-- D003; C024. Both adjoint products of U equal the identity. -/ def IsMatrixUnitary (U:Operator ι): Prop:= Uᴴ * U = 1 ∧ U * Uᴴ = 1
/-- D025. An orthogonal projection: a self-adjoint idempotent matrix. -/ def IsProjection (C:Operator ι): Prop:= Cᴴ = C ∧ C * C = C
/-- D008. The linear map on operator space represented by a superoperator matrix. -/ def linearAct (F:Superoperator ι): Operator ι →ₗ[ℂ] Operator ι where
  toFun:= act F
  map_add' X Y:= by ext a b; exact congrFun (Matrix.mulVec_add F (vec X) (vec Y)) (a,b)
  map_smul' c X:= by ext a b; exact congrFun (Matrix.mulVec_smul F c (vec X)) (a,b)
/-- D025. Orthogonal projection whose linear-action range is S. -/ def IsProjectionOnto (S:Submodule ℂ (Operator ι)) (C:Superoperator ι): Prop:=
  IsProjection C ∧ (linearAct C).range = S
theorem exists_unique_projection (S:Submodule ℂ (Operator ι)): ∃! C:Superoperator ι, IsProjectionOnto S C:= by sorry
/-- D025. The uniquely determined orthogonal projection onto S. -/ def opProjection (S:Submodule ℂ (Operator ι)): Superoperator ι:=
  Classical.choose (exists_unique_projection S).exists
end Coordinates
/-- D011; C025. Binary coordinate labels for the finite support at stage k. -/ def FrameIndex:ℕ → Type | 0 => Unit | k+1 => FrameIndex k × Fin 2
/-- D018. Length-k histories with four branch symbols at each step. -/ def Word:ℕ → Type | 0 => Unit | k+1 => Word k × Fin 4
/-- C025. Finite coordinate structure on the binary support indices. -/ instance frameFintype:(k:ℕ) → Fintype (FrameIndex k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI:= frameFintype k; inferInstanceAs (Fintype (FrameIndex k × Fin 2))
/-- D018. Finite coordinate structure on the four-symbol histories. -/ instance wordFintype:(k:ℕ) → Fintype (Word k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI:= wordFintype k; inferInstanceAs (Fintype (Word k × Fin 4))
/-- D011. Decidable equality of finite support coordinate labels. -/ instance frameDecidable:(k:ℕ) → DecidableEq (FrameIndex k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI:= frameDecidable k; inferInstanceAs (DecidableEq (FrameIndex k × Fin 2))
/-- D018. Decidable equality of finite branch histories. -/ instance wordDecidable:(k:ℕ) → DecidableEq (Word k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI:= wordDecidable k; inferInstanceAs (DecidableEq (Word k × Fin 4))
/-- D011. The all-zero binary coordinate label at stage k. -/ def origin:(k:ℕ) → FrameIndex k | 0 => () | k+1 => (origin k, 0)
/-- D030. The identity and three Pauli matrices, in the fixed t,x,y,z order. -/ def pauli:Fin 4 → Operator (Fin 2):=
  ![1, !![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]]
/-- D031. Orthogonal projection onto the operator line spanned by the selected Pauli matrix. -/ def pauliLine (μ:Fin 4): Superoperator (Fin 2):=
  (2:ℂ)⁻¹ • rawOuter (pauli μ) (pauli μ)
/-- D032. Tensor product of the Pauli matrices selected by the history. -/ def Q:(k:ℕ) → Word k → Operator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => Q k j ⊗ₖ pauli μ
/-- D032. Unnormalized frame outer product |Q)(Q|. -/ def frameElement (k:ℕ) (j:Word k):= rawOuter (Q k j) (Q k j)
/-- D032. Normalized rank-one corner of the Pauli-history operator Q. -/ def frameCorner (k:ℕ) (j:Word k):= ((2:ℂ)^k)⁻¹ • frameElement k j
/-- D035. Extends an operator by tensoring with the zero-coordinate rank-one projector. -/ def zeroExtend (ι:Type) [Fintype ι] [DecidableEq ι] :
    Operator ι →ₗ[ℂ] Operator (ι × Fin 2) where
  toFun A:= A ⊗ₖ E (0:Fin 2) 0
  map_add':= by sorry
  map_smul':= by sorry
/-- D035. Span of the successive history operators after their zero extensions to the current grade. -/ def prefixHistory:(k:ℕ) → Word k → Submodule ℂ (Operator (FrameIndex k))
  | 0, j => ℂ ∙ Q 0 j
  | k+1, (j,μ) => (prefixHistory k j).map (zeroExtend (FrameIndex k)) ⊔ ℂ ∙ Q (k+1) (j,μ)
/-- D035. Orthogonal projection onto the prefix-history subspace. -/ def piHistory (k:ℕ) (j:Word k):= opProjection (prefixHistory k j)
/-- D036. Logarithm of the rank of the recorded-history projector. -/ def historyEntropy (k:ℕ) (j:Word k): ℝ:= Real.log (piHistory k j).rank
/-- C031. S.I.2(vi). History entropy increases at each step. -/ theorem history_entropy (k:ℕ) (j:Word k) (μ:Fin 4): historyEntropy k j = Real.log (k+1) ∧ historyEntropy (k+1) (j,μ) - historyEntropy k j = Real.log
  (((k:ℝ)+2) / ((k:ℝ)+1)) ∧ 0 < historyEntropy (k+1) (j,μ) - historyEntropy k j:= by sorry
/-- D038; C033. Matrix-unit coordinates of the four-dimensional boundary window. -/ abbrev WindowIndex:= Fin 2 × Fin 2
/-- D040. Operators on the four-dimensional one-step operator space. -/ abbrev WindowOperator:= Superoperator (Fin 2)
/-- C033. The complex four-dimensional Hilbert space in window coordinates. -/ abbrev WindowHilbert:= EuclideanSpace ℂ WindowIndex
/-- G006. A window operator for each parent history and stage. -/ abbrev ParentDirections:= (k:ℕ) → Word k → WindowOperator
/-- G006. Every parent window direction is unitary; a construction requirement. -/ def UnitaryDirections (V:ParentDirections): Prop:= ∀ k j, IsMatrixUnitary (V k j)
/-- D030; D040. Left multiplication by the selected Pauli matrix on one-step operator space. -/ def windowLeft (μ:Fin 4): WindowOperator:= leftAction (pauli μ)
/-- G008. Outcome recording block after removing that outcome's Pauli orientation. -/ def recordedBlock (V:WindowOperator) (μ:Fin 4): WindowOperator:=
  (windowLeft μ)ᴴ * pauliLine μ * V
/-- G008. Four-outcome dilation assembled from shifted Pauli-line recording blocks. -/ def closedDilation (V:WindowOperator): Operator (Fin 4 × WindowIndex):=
  fun (μ,a) (ν,b) => ((windowLeft μ)ᴴ * pauliLine (μ-ν) * V) a b
/-- G008. The μ,ν block of a dilation matrix in outcome coordinates. -/ def dilationBlock (D:Operator (Fin 4 × WindowIndex)) (μ ν:Fin 4): WindowOperator:= fun a b => D (μ,a) (ν,b)
/-- G008. S.I.1(vi). Unitary dilation of the recorded blocks. -/ theorem closed_dilation (V:WindowOperator) (hV:IsMatrixUnitary V): IsMatrixUnitary (closedDilation V) ∧ ∀ μ, dilationBlock (closedDilation V) μ 0 =
  recordedBlock V μ:= by sorry
/-- C028; D034. Positive measurement effect obtained from the recorded branch and its adjoint. -/ def measurementEffect (V:WindowOperator) (μ:Fin 4): WindowOperator:=
  (recordedBlock V μ)ᴴ * recordedBlock V μ
/-- C028. S.I.1(vi). The four effects are projections summing to one. -/
theorem measurement_completeness (V:WindowOperator) (hV:IsMatrixUnitary V): (∀ μ, measurementEffect V μ = Vᴴ * pauliLine μ * V ∧ (measurementEffect V
  μ).PosSemidef ∧ IsProjection (measurementEffect V μ)) ∧ (∑ μ, measurementEffect V μ) = 1:= by sorry
/-- D018. Concatenation of a current history and a continuation. -/ def appendWord {k:ℕ} (j:Word k): (n:ℕ) → Word n → Word (k+n)
  | 0, _ => j
  | n+1, (η,μ) => (appendWord j n η, μ)
/-- D033. Ordered product of recording blocks along a continuation of j. -/ def continuation (V:ParentDirections) (k:ℕ) (j:Word k) :
    (n:ℕ) → Word n → WindowOperator
  | 0, _ => 1
  | n+1, (η,μ) => recordedBlock (V (k+n) (appendWord j n η)) μ * continuation V k j n η
variable (V:ParentDirections) (k:ℕ) (j:Word k)
/-- D033. The η,ξ history block retaining the common initial window corner. -/ def omegaBlock (n:ℕ) (η ξ:Word n): WindowOperator:=
  continuation V k j n η * pauliLine 0 * (continuation V k j n ξ)ᴴ
/-- D033. Joint history/window operator retaining all diagonal and off-diagonal continuation blocks. -/ def Omega (n:ℕ): Operator (Word n × WindowIndex):= fun (η,a) (ξ,b) => omegaBlock V k j n η ξ a b
/-- C030. Real trace of the diagonal history block. -/ def historyWeight (n:ℕ) (η:Word n): ℝ:= (Matrix.trace (omegaBlock V k j n η η)).re
/-- D034. Trace-normalized diagonal history block, used at positive history weight. -/ def conditionalRecord (n:ℕ) (η:Word n): WindowOperator:=
  ((historyWeight V k j n η:ℂ)⁻¹) • omegaBlock V k j n η η
/-- D035; D037. A history operator carried by successive zero extensions into comparison grade K. -/ def historyGenerator:(K:ℕ) → Word K → Fin (K+1) → Operator (FrameIndex K)
  | 0, j, _ => Q 0 j
  | K+1, (j,μ), n => Fin.lastCases (Q (K+1) (j,μ)) (fun r => zeroExtend (FrameIndex K) (historyGenerator K j r)) n
/-- D037. Span of the history generators through level n in the common grade. -/ def historyFlag (K:ℕ) (j:Word K) (n:ℕ): Submodule ℂ (Operator (FrameIndex K)):=
  Submodule.span ℂ {X | ∃ r:Fin (K+1), r.val ≤ n ∧ X = historyGenerator K j r}
/-- D037. Orthogonal projection onto the represented history flag. -/ def piFlag (K:ℕ) (j:Word K) (n:ℕ):= opProjection (historyFlag K j n)
/-- D037. The initial flag projection and its successive projection differences. -/ def historyCorner (K:ℕ) (j:Word K): ℕ → Superoperator (FrameIndex K)
  | 0 => piFlag K j 0
  | n+1 => piFlag K j (n+1) - piFlag K j n
/-- G009. S.II.1(ii–iii). Unitary transport of history corners. -/ theorem history_frames (K:ℕ) (j:Word K): ∃ F:ℕ → Superoperator (FrameIndex K), F 0 = 1 ∧ ∀ n ≤ K, IsMatrixUnitary (F n) ∧ adjointAction (F n)
  (historyCorner K j 0) = historyCorner K j n:= by sorry
/-- G009. Chosen complete unitary comparisons carrying the initial corner to the history corners. -/ def historyFrame (K:ℕ) (j:Word K): ℕ → Superoperator (FrameIndex K):= Classical.choose (history_frames K j)
/-- D020. Comparison from one complete history frame to the next. -/ def branchFlow (K:ℕ) (j:Word K) (n:ℕ):=
  historyFrame K j (n+1) * (historyFrame K j n)ᴴ
/-- D020. Ordered product of branch comparisons through the selected stage. -/ def cumulativeFlow (K:ℕ) (j:Word K): ℕ → Superoperator (FrameIndex K)
  | 0 => 1
  | n+1 => branchFlow K j n * cumulativeFlow K j n
/-- D020. The complete cumulative comparison at the endpoint of the recorded history. -/ def historyEndpoint (K:ℕ) (j:Word K):= cumulativeFlow K j K
/-- D021. Conjugation action of the branch comparison on algebra elements. -/ def branchAdjointFlow (K:ℕ) (j:Word K) (n:ℕ):= adjointAction (branchFlow K j n)
/-- G012. Regroups inherited-support and new-factor row-column indices. -/ def operatorStepIndex (k:ℕ) :
    ((FrameIndex k × Fin 2) × (FrameIndex k × Fin 2)) ≃ ((FrameIndex k × FrameIndex k) × WindowIndex) where
  toFun p:= ((p.1.1,p.2.1),(p.1.2,p.2.2))
  invFun p:= ((p.1.1,p.2.1),(p.1.2,p.2.2))
  left_inv:= by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
  right_inv:= by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl
/-- G012. Star-algebra coordinate identification separating the inherited factor from the window. -/ def tensorCoordinates (k:ℕ): Superoperator (FrameIndex (k+1)) ≃⋆ₐ[ℂ] Operator ((FrameIndex k × FrameIndex k) × WindowIndex):=
  Matrix.reindexStarAlgEquiv ℂ ℂ (operatorStepIndex k)
/-- D040. Window operator amplified by the identity on the inherited operator factor. -/ def liftWindow (k:ℕ) (W:WindowOperator): Superoperator (FrameIndex (k+1)):=
  (tensorCoordinates k).symm ((1:Superoperator (FrameIndex k)) ⊗ₖ W)
/-- D039. Complete comparison extended by the identity on the new window factor. -/
def extendComparison (k:ℕ) (U:Superoperator (FrameIndex k)): Superoperator (FrameIndex (k+1)):= (tensorCoordinates k).symm (U ⊗ₖ (1:WindowOperator))
/-- D038. Sum of the four child-frame corner projections belonging to one parent. -/ def boundarySupport (k:ℕ) (j:Word k): Superoperator (FrameIndex (k+1)):=
  ∑ μ:Fin 4, frameCorner (k+1) (j,μ)
/-- C033. S.II.2(iv). Rank-four boundary support. -/ theorem boundary_window (k:ℕ) (j:Word k): IsProjection (boundarySupport k j) ∧ (boundarySupport k j).rank = 4 ∧ tensorCoordinates k (boundarySupport k
  j) = frameCorner k j ⊗ₖ (1:WindowOperator) ∧ (linearAct (boundarySupport k j)).range = Submodule.span ℂ {Y | ∃ X:Operator (Fin 2), Y = Q k j ⊗ₖ X}:= by sorry
/-- D040. Parent window direction conjugated by the chosen Pauli left action. -/ def childWindow (μ:Fin 4):=
  windowLeft μ * V k j * (windowLeft μ)ᴴ
/-- D039. The last realized child window, with identity at the root. -/ def precedingWindow (V:ParentDirections): (k:ℕ) → Word k → WindowOperator
  | 0, _ => 1
  | k+1, (j,μ) => childWindow V k j μ
/-- D039. Adjoint of the preceding window action lifted to the current grade. -/ def boundaryAlignment (V:ParentDirections) :
    (k:ℕ) → Word k → Superoperator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => liftWindow k (precedingWindow V (k+1) (j,μ))ᴴ
/-- G012. Recursive complete endpoint comparison incorporating alignment and the next child window. -/ def boundaryEndpoint (V:ParentDirections) :
    (k:ℕ) → Word k → Superoperator (FrameIndex k)
  | 0, _ => 1
  | k+1, (j,μ) => liftWindow k (childWindow V k j μ) * liftWindow k (windowLeft μ) * extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j)
/-- G012. S.II.2(iii). Recursive child-window factorization. -/ theorem recursive_factorization (V:ParentDirections) (hV:UnitaryDirections V) (k:ℕ) (j:Word k) (μ:Fin 4): IsMatrixUnitary (boundaryEndpoint V
  (k+1) (j,μ)) ∧ IsMatrixUnitary (childWindow V k j μ) ∧ act (childWindow V k j μ) = (fun X => pauli μ * act (V k j) ((pauli μ)ᴴ * X)) ∧ boundaryEndpoint V
  (k+1) (j,μ) * (liftWindow k (windowLeft μ) * extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j))ᴴ = liftWindow k (childWindow V k j μ):=
  by sorry
/-- D040. Lifted child-window operator restricted to its parent boundary support. -/ def windowFlow (μ:Fin 4):=
  boundarySupport k j * liftWindow k (childWindow V k j μ) * boundarySupport k j
/-- D040. Conjugation by the supported window flow. -/ def windowAdjointFlow (μ:Fin 4):=
  adjointAction (windowFlow V k j μ)
section CurvatureIdentities
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- D021. Matrix representing the conjugation map X ↦ UXUᴴ. -/ def barred (U:Operator ι): Superoperator ι:= twoSided U Uᴴ
/-- D041. Oriented product UVUᴴVᴴ. -/ def plaquette (U V:Operator ι): Operator ι:= U * V * Uᴴ * Vᴴ
/-- D042. Commutator of the two conjugation actions on operator space. -/ def curvature (U V:Operator ι): Superoperator ι:=
  barred U * barred V - barred V * barred U
/-- D043. Plaquette conjugation action minus the identity action. -/ def plaquetteDefect (U V:Operator ι): Superoperator ι:= barred (plaquette U V) - 1
/-- G013. S.II.5(ii). Loop defect from curvature. -/ theorem curvature_defect (U V:Operator ι) (hU:IsMatrixUnitary U) (hV:IsMatrixUnitary V): plaquetteDefect U V = curvature U V * (barred U)ᴴ * (barred
  V)ᴴ:= by sorry
end CurvatureIdentities
/-- D041. Oriented plaquette of the two realized child-window directions. -/ def windowPlaquette (μ ν:Fin 4):= plaquette (childWindow V k j μ) (childWindow V k j ν)
/-- D042. Commutator of the two child-window conjugation actions. -/ def windowCurvature (μ ν:Fin 4):=
  curvature (childWindow V k j μ) (childWindow V k j ν)
/-- D043. Plaquette defect of the two realized child-window directions. -/ def windowDefect (μ ν:Fin 4):=
  plaquetteDefect (childWindow V k j μ) (childWindow V k j ν)
/-- G012. Child endpoint comparison after removing the aligned parent comparison. -/ def alignedChild (μ:Fin 4):=
  boundaryEndpoint V (k+1) (j,μ) * (liftWindow k (windowLeft μ) * extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j))ᴴ
/-- G014. Applies a window superoperator to each inherited-index block. -/ def amplifyWindowAction (k:ℕ) (F:Superoperator WindowIndex) (Y:Operator ((FrameIndex k × FrameIndex k) × WindowIndex)):=
  fun (p,a) (q,b) => act F (fun c d => Y (p,c) (q,d)) a b
/-- G014. S.II.3(ii), S.II.5(iii). Curvature and defect act on the window. -/ theorem boundary_confinement (V:ParentDirections) (hV:UnitaryDirections V) (k:ℕ) (j:Word k) (μ ν:Fin 4): tensorCoordinates k (plaquette
  (alignedChild V k j μ) (alignedChild V k j ν)) = (1:Superoperator (FrameIndex k)) ⊗ₖ windowPlaquette V k j μ ν ∧ (∀ Y, act (curvature (tensorCoordinates k
  (alignedChild V k j μ)) (tensorCoordinates k (alignedChild V k j ν))) Y = amplifyWindowAction k (windowCurvature V k j μ ν) Y) ∧ (∀ Y, act (plaquetteDefect
  (tensorCoordinates k (alignedChild V k j μ)) (tensorCoordinates k (alignedChild V k j ν))) Y = amplifyWindowAction k (windowDefect V k j μ ν) Y):= by sorry
/-- D044. Ordered product of the actual child windows along a continuation. -/ def pathComparison (V:ParentDirections) (k:ℕ) (j:Word k) :
    (n:ℕ) → Word n → WindowOperator
  | 0, _ => 1
  | n+1, (η,σ) => childWindow V (k+n) (appendWord j n η) σ * pathComparison V k j n η
/-- D044. Adjoint comparison from the continuation frame back to the current frame. -/ def leafToRoot (n:ℕ) (η:Word n):=
  (pathComparison V k j n η)ᴴ
/-- D045; D064(a.ii). Full window curvature transported into the current frame's operator coordinates. -/ def representedCurvature (n:ℕ) (η:Word n) (μ ν:Fin 4): Superoperator WindowIndex:=
  barred (leafToRoot V k j n η) * windowCurvature V (k+n) (appendWord j n η) μ ν * barred (pathComparison V k j n η)
/-- D045; C036. Full window defect transported into the same current-frame coordinates. -/ def representedDefect (n:ℕ) (η:Word n) (μ ν:Fin 4): Superoperator WindowIndex:=
  barred (leafToRoot V k j n η) * windowDefect V (k+n) (appendWord j n η) μ ν * barred (pathComparison V k j n η)
/- S.III.2(iii–iv). Transport before taking components. The diagonal corners uniquely fix recordRestriction. -/
/-- D045. Complex matrix-unit component of the transported curvature superoperator. -/ def marginalComponent (n:ℕ) (η:Word n) (μ ν:Fin 4) (α β:WindowIndex × WindowIndex): ℂ:=
  pairing (E α.1 α.2) (act (representedCurvature V k j n η μ ν) (E β.1 β.2))
/-- D046. Complex span of the images of all positively oriented window defects. -/ def defectSeed:Submodule ℂ WindowOperator:=
  Submodule.span ℂ {Y | ∃ μ ν:Fin 4, μ < ν ∧
    ∃ X:WindowOperator, Y = act (windowDefect V k j μ ν) X}
/-- D047. Closure under the operator ternary product XYᴴZ. -/ def IsTernaryClosed (S:Submodule ℂ WindowOperator): Prop:=
  ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X * Yᴴ * Z ∈ S
/-- D047. Least complex subspace containing S and closed under XYᴴZ. -/ def ternaryHull (S:Submodule ℂ WindowOperator): Submodule ℂ WindowOperator:=
  sInf {R | S ≤ R ∧ IsTernaryClosed R}
/-- D047. Ternary-closed subspace generated by the actual window-defect images. -/ def defectSpace:=
  ternaryHull (defectSeed V k j)
/-- C038. Projection belonging to S and acting as identity on both sides of every element of S. -/ def IsSupportIdentity (S:Submodule ℂ WindowOperator) (P:WindowOperator): Prop:=
  P ∈ S ∧ IsProjection P ∧ ∀ A ∈ S, P * A = A ∧ A * P = A
/-- D050. Projection onto the three Pauli lines orthogonal to the temporal line. -/ def spatialProjection:WindowOperator:= 1 - pauliLine 0
/-- D050. Sum of the temporal and s Pauli-line projections; a projection when s≠0. -/ def plusProjection (s:Fin 4): WindowOperator:= pauliLine 0 + pauliLine s
/-- D051. Defect subspace compressed between the spatial and temporal-plus-s supports. -/ def markedCompression (S:Submodule ℂ WindowOperator) (s:Fin 4):=
  S.map (linearAct (twoSided spatialProjection (plusProjection s)))
/-- D051. Range of the full spatial-to-temporal-plus-s compression map. -/ def fullMarkedSpace (s:Fin 4):=
  (linearAct (twoSided spatialProjection (plusProjection s))).range
/-- G017. The compressed defect space equals the full marked compression space. -/ def MarkedComplete (s:Fin 4): Prop:=
  markedCompression (defectSpace V k j) s = fullMarkedSpace s
/-- G017. Complex 3-by-2 matrices representing the complete marked compression. -/ abbrev Matrix32:= Matrix (Fin 3) (Fin 2) ℂ
/-- G017. Product of the unitary groups in dimensions three and two. -/ abbrev Unit32:= Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
/-- D049; G017. Left-right unitary action X ↦ UXVᴴ on 3-by-2 matrices. -/ def action32 (G:Unit32) (X:Matrix32): Matrix32:=
  (G.1:Operator (Fin 3)) * X * (G.2:Operator (Fin 2))ᴴ
/-- G017. Hilbert–Schmidt inner product on complex 3-by-2 matrices. -/ def pairing32 (X Y:Matrix32): ℂ:= Matrix.trace (Xᴴ * Y)
theorem action32_one (X:Matrix32): action32 1 X = X:= by simp [action32, Matrix.one_mul, Matrix.mul_one]
theorem action32_mul (G H:Unit32) (X:Matrix32): action32 (G*H) X = action32 G (action32 H X):= by
  simp only [action32, Prod.fst_mul, Prod.snd_mul, Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul, Matrix.mul_assoc]
/-- G017. The left-right unitary action as a complex-linear equivalence. -/ def action32Equiv (G:Unit32): Matrix32 ≃ₗ[ℂ] Matrix32 where
  toFun:= action32 G
  map_add' X Y:= by simp [action32, Matrix.mul_add, Matrix.add_mul]
  map_smul' a X:= by simp [action32, Matrix.mul_smul, Matrix.smul_mul]
  invFun:= action32 G⁻¹
  left_inv X:= (action32_mul G⁻¹ G X).symm.trans (by rw [inv_mul_cancel, action32_one])
  right_inv X:= (action32_mul G G⁻¹ X).symm.trans (by rw [mul_inv_cancel, action32_one])
/-- G017. Group representation defined by the left-right action on 3-by-2 matrices. -/ def representation32:Unit32 →* (Matrix32 ≃ₗ[ℂ] Matrix32) where
  toFun:= action32Equiv
  map_one':= LinearEquiv.ext action32_one
  map_mul' G H:= LinearEquiv.ext (action32_mul G H)
/-- G017. Acting unitary product modulo the kernel of its matrix representation. -/ abbrev Faithful32:= Unit32 ⧸ representation32.ker
theorem marked_matrix_space (V:ParentDirections) (k:ℕ) (j:Word k) (s:Fin 4) (hs:s ≠ 0) (complete:MarkedComplete V k j s): ∃ e:/- G017. -/
  markedCompression (defectSpace V k j) s ≃ₗ[ℂ] Matrix32, ∀ X Y, pairing X.val Y.val = pairing32 (e X) (e Y):= by sorry
/-- G017. S.IV.2(v). Left and right actions on the marked block. -/ theorem marked_action (V:ParentDirections) (k:ℕ) (j:Word k) (s:Fin 4) (hs:s ≠ 0) (complete:MarkedComplete V k j s): ∃ (e:markedCompression
  (defectSpace V k j) s ≃ₗ[ℂ] Matrix32) (ρ:Unit32 →* (markedCompression (defectSpace V k j) s ≃ₗ[ℂ] markedCompression (defectSpace V k j) s)), ρ.ker =
  representation32.ker ∧ ∀ G X, e (ρ G X) = action32 G (e X):= by sorry
/-- G017. Product SU(3) × SU(2) × U(1) used to express the same matrix-group action. -/ abbrev SMProduct:= Matrix.specialUnitaryGroup (Fin 3) ℂ ×
  Matrix.specialUnitaryGroup (Fin 2) ℂ × unitary ℂ
/-- G017. Left-right special-unitary action multiplied by the U(1) phase. -/ def smAction (g:SMProduct) (X:Matrix32): Matrix32:=
  (g.2.2:ℂ) • ((g.1:Operator (Fin 3)) * X * (g.2.1:Operator (Fin 2))ᴴ)
/-- G017. The special-unitary and phase action as a complex-linear equivalence. -/ def smActionEquiv (g:SMProduct): Matrix32 ≃ₗ[ℂ] Matrix32 where
  toFun:= smAction g
  map_add':= by sorry
  map_smul':= by sorry
  invFun:= smAction g⁻¹
  left_inv:= by sorry
  right_inv:= by sorry
/-- G017. Group representation induced by the special-unitary and phase action. -/ def smRepresentation:SMProduct →* (Matrix32 ≃ₗ[ℂ] Matrix32) where
  toFun:= smActionEquiv
  map_one':= by sorry
  map_mul':= by sorry
/-- G017. S.IV.2(v). Cyclic kernel of order six. -/ theorem six_element_kernel:Nonempty (smRepresentation.ker ≃* Multiplicative (ZMod 6)):= by sorry
/-- G017. S.IV.2(v). Faithful quotient by the kernel. -/ theorem standard_group_form:Nonempty (Faithful32 ≃* (SMProduct ⧸ smRepresentation.ker)):= by sorry
/-- G017; G033. Pairs of Hermitian 3-by-3 and 2-by-2 infinitesimal generators. -/ abbrev Generators32:= selfAdjoint (Operator (Fin 3)) × selfAdjoint (Operator (Fin 2))
/-- G017; G033. Real line of equal scalar Hermitian generators in both factors. -/ def commonScalarGenerators:Submodule ℝ Generators32:=
  Submodule.span ℝ {h | ∃ r:ℝ,
    (h.1:Operator (Fin 3)) = (r:ℂ) • 1 ∧
    (h.2:Operator (Fin 2)) = (r:ℂ) • 1}
/-- G017; G033. Infinitesimal left-right action i(HX−XK). -/ def generatorAction32 (h:Generators32) (X:Matrix32): Matrix32:=
  Complex.I • ((h.1:Operator (Fin 3)) * X - X * (h.2:Operator (Fin 2)))
theorem infinitesimal_realization (h:Generators32): ∃ γ:Multiplicative ℝ →* Unit32, ∀ X:Matrix32, HasDerivAt (fun t:ℝ => action32 (γ /- G017. -/
  (Multiplicative.ofAdd t)) X) (generatorAction32 h X) 0:= by sorry
theorem generator_kernel (h:Generators32): (∀ X, generatorAction32 h X = 0) ↔ h ∈ commonScalarGenerators:= by sorry /- G017. -/
theorem twelve_generators:Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 12:= by sorry /- G017. -/
end
end PalomarChallenge
namespace PalomarChallenge.Part8Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
/-- D052. Matrix-unit labels for operators on the four-dimensional window. -/ abbrev SourceIndex:= WindowIndex × WindowIndex
/-- D052. Operators on the sixteen-dimensional Hilbert space of window matrices. -/ abbrev SourceOperator:= Operator SourceIndex
/-- D054. Four-symbol labels for the dilation record operator space. -/ abbrev RecordIndex:= (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
/-- D054(b). Change from matrix-unit coordinates to the normalized Pauli basis. -/ def pauliCoordinates:Matrix (Fin 4) WindowIndex ℂ:=
  fun μ a => (Real.sqrt 2:ℂ)⁻¹ * star (pauli μ a.1 a.2)
/-- D054(b). Pauli matrix divided by its Hilbert–Schmidt norm √2. -/ def normalizedPauli (μ:Fin 4): Operator (Fin 2):=
  (Real.sqrt 2:ℂ)⁻¹ • pauli μ
/-- D054(a). The initially blank outcome column of the closed dilation. -/ def closedColumn (V:WindowOperator): Matrix (Fin 4 × WindowIndex) WindowIndex ℂ:=
  fun (μ,a) b => closedDilation V (μ,a) (0,b)
/-- D054(a); D054(b). Selected dilation column expressed in normalized Pauli coordinates. -/ def pauliColumn (V:WindowOperator): Matrix (Fin 4 × Fin 4) WindowIndex ℂ:=
  ((1:Operator (Fin 4)) ⊗ₖ pauliCoordinates) * closedColumn V
/-- D054(a). Conjugation map induced by the selected Pauli-coordinate recording column. -/ def sourceInclusion (V:WindowOperator): Matrix RecordIndex SourceIndex ℂ:=
  pauliColumn V ⊗ₖ (pauliColumn V).map (starRingEnd ℂ)
variable (V:ParentDirections) (h:ℕ) (ell:Word h) (k:ℕ) (j:Word k)
/-- D052(a). Actual window defect applied to one window matrix unit. -/ def sample (μ ν:Fin 4) (a b:WindowIndex): WindowOperator:=
  act (windowDefect V h ell μ ν) (E a b)
/-- D052(b). Sum of sample times sample-adjoint over the complete matrix-unit basis. -/ def leftGram (μ ν:Fin 4):=
  ∑ a:WindowIndex, ∑ b:WindowIndex, sample V h ell μ ν a b * (sample V h ell μ ν a b)ᴴ
/-- D052(b). Sum of sample-adjoint times sample over the same basis. -/ def rightGram (μ ν:Fin 4):=
  ∑ a:WindowIndex, ∑ b:WindowIndex, (sample V h ell μ ν a b)ᴴ * sample V h ell μ ν a b
/-- D052(c). Unital star algebra generated by the left/right Gram actions and plaquette actions. -/ def typeAlgebra:StarSubalgebra ℂ SourceOperator:=
  StarAlgebra.adjoin ℂ {A | ∃ μ ν:Fin 4, μ < ν ∧ (A = leftAction (leftGram V h ell μ ν) ∨
     A = twoSided (1:WindowOperator) (rightGram V h ell μ ν) ∨ A = barred (windowPlaquette V h ell μ ν))}
/-- D052(d). An orthogonal projection in the algebra commuting with every algebra element. -/ def IsCentralProjection (A:StarSubalgebra ℂ SourceOperator) (P:SourceOperator): Prop:=
  P ∈ A ∧ IsProjection P ∧ ∀ X ∈ A, P * X = X * P
/-- D052(d). Nonzero central projection with no proper nonzero central subprojection. -/ def IsMinimalCentral (A:StarSubalgebra ℂ SourceOperator) (P:SourceOperator): Prop:=
  IsCentralProjection A P ∧ P ≠ 0 ∧
    ∀ Q, IsCentralProjection A Q → Q * P = Q → Q = 0 ∨ Q = P
/-- G018. S.IV.2(i). Unique set of minimal central projections. -/ theorem central_resolution_unique (A:StarSubalgebra ℂ SourceOperator): ∃! S:Finset SourceOperator, ∀ P, P ∈ S ↔ IsMinimalCentral A P:= by sorry
/-- G018. The unique finite set of nonzero minimal central projections of the represented algebra. -/ def allTypes:=
  Classical.choose (central_resolution_unique (typeAlgebra V h ell))
/-- D053(a). A central component responds nontrivially to at least one actual window defect. -/ def active (P:SourceOperator): Prop:=
  ∃ μ ν:Fin 4, μ < ν ∧ ∃ X:WindowOperator, act P (act (windowDefect V h ell μ ν) X) ≠ 0
/-- D053(a). Minimal central projections selected by the nonzero-defect criterion. -/ def retainedTypes:Finset SourceOperator:= by
  classical
  exact (allTypes V h ell).filter (active V h ell)
/-- D053(a). The retained central projections regarded as a label type. -/ abbrev TypeAt:= ↥(retainedTypes V h ell)
/-- D053(b). Sum of the retained central projections. -/ def typeSupport:SourceOperator:=
  ∑ P ∈ retainedTypes V h ell, P
/-- D054(c). Recording inclusion restricted to the retained defect support. -/ def retainedInclusion:=
  sourceInclusion (V h ell) * typeSupport V h ell
/-- C041(a). S.IV.2(i). Active sectors are orthogonal and their sum fixes every defect image. -/
theorem derived_type_resolution (V:ParentDirections) (hV:UnitaryDirections V) (h:ℕ) (ell:Word h): (∀ c:TypeAt V h ell, IsProjection c.val) ∧ (∀ c d:
  TypeAt V h ell, c ≠ d → c.val * d.val = 0) ∧ IsProjection (typeSupport V h ell) ∧ (retainedInclusion V h ell)ᴴ * retainedInclusion V h ell = typeSupport V h
  ell ∧ ∀ μ ν:Fin 4, μ < ν → ∀ X:WindowOperator, act (typeSupport V h ell) (act (windowDefect V h ell μ ν) X) = act (windowDefect V h ell μ ν) X:= by sorry
/-- D053(c). Index type for m tensor factors, with a singleton at m=0. -/ def Copies (ι:Type): ℕ → Type | 0 => Unit | m+1 => ι × Copies ι m
/-- D053(c). Finite coordinate structure on tensor-power indices. -/ instance copiesFinite (ι:Type) [Fintype ι]: (m:ℕ) → Fintype (Copies ι m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m+1 => letI:= copiesFinite ι m; inferInstanceAs (Fintype (ι × Copies ι m))
/-- D053(c). Decidable equality of tensor-power indices. -/ instance copiesEq (ι:Type) [DecidableEq ι]: (m:ℕ) → DecidableEq (Copies ι m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m+1 => letI:= copiesEq ι m; inferInstanceAs (DecidableEq (ι × Copies ι m))
/-- D054(c). Tensor power of a matrix, with the identity for zero factors. -/ def copyMap {ι κ:Type} [Fintype ι] [DecidableEq ι] (A:Matrix κ ι ℂ) :
    (m:ℕ) → Matrix (Copies κ m) (Copies ι m) ℂ
  | 0 => (1:Operator Unit)
  | m+1 => A ⊗ₖ copyMap A m
/-- D054(a). Four-symbol history associated with one record matrix-unit label. -/ def recordWord (p:RecordIndex): Word 4:= (((((),p.1.1),p.1.2),p.2.1),p.2.2)
/-- D054(c). Concatenates the four-symbol records of the m tensor factors. -/ def copyWord:(m:ℕ) → Copies RecordIndex m → Word (4*m)
  | 0, _ => ()
  | m+1, (p,r) => cast (congrArg Word ((Nat.add_comm 4 (4*m)).trans (Nat.mul_succ 4 m).symm)) (appendWord (recordWord p) (4*m) (copyWord m r))
/-- N000. Continuation beginning with μ and followed by η. -/ def firstWord (L:ℕ) (μ:Fin 4) (η:Word L): Word (L+1):=
  cast (congrArg Word (Nat.add_comm 1 L)) (appendWord (k:=1) ((),μ) L η)
/-- D055(a). Root-history matrix obtained by tracing the window blocks of Ω. -/ def historyMatrix (n:ℕ): Operator (Word n):=
  fun η ξ => Matrix.trace (omegaBlock V 0 () n η ξ)
/-- D055(a). Block of the root-history matrix with the fixed local prefix j. -/ def prefixMatrix (n:ℕ): Operator (Word n):=
  fun η ξ => historyMatrix V (k+n) (appendWord j n η) (appendWord j n ξ)
/-- D055(b). Prefix matrix regrouped into future histories and m four-symbol record factors. -/ def jointRecord (L m:ℕ): Operator (Word L × Copies RecordIndex m):= fun (η,a) (ξ,b) =>
  prefixMatrix V k j (L+4*m) (appendWord η (4*m) (copyWord m a)) (appendWord ξ (4*m) (copyWord m b))
/-- D055(b). Compression of the joint record by the tensor power of the retained inclusion. -/ def rawCarrierState (L m:ℕ): Operator (Word L × Copies SourceIndex m):=
  ((1:Operator (Word L)) ⊗ₖ copyMap (retainedInclusion V h ell) m)ᴴ * jointRecord V k j L m *
    ((1:Operator (Word L)) ⊗ₖ copyMap (retainedInclusion V h ell) m)
/-- D044. Ordered product of the realized child windows from the root to j. -/ def rootPath (V:ParentDirections): (k:ℕ) → Word k → WindowOperator
  | 0, _ => 1
  | k+1, (j,μ) => childWindow V k j μ * rootPath V k j
/-- D056(a). Tensor-power adjoint comparison from the represented history to the current history. -/ def carrierFrame (m:ℕ):= copyMap (barred (rootPath V k j * (rootPath V h ell)ᴴ)) m
/-- D056(b). Joint history/carrier operator expressed in the current local frame. -/ def jointState (L m:ℕ):=
  adjointAction ((1:Operator (Word L)) ⊗ₖ carrierFrame V h ell k j m) (rawCarrierState V h ell k j L m)
/-- G020. The μ-selected diagonal block of the incoming joint operator. -/ def selectedIncoming (L m:ℕ) (μ:Fin 4): Operator (Word L × Copies SourceIndex m):= fun (η,a) (ξ,b) =>
  jointState V h ell k j (L+1) m (firstWord L μ η,a) (firstWord L μ ξ,b)
/-- G020. Identity on future records tensored with the child-window comparisons on carrier factors. -/ def stepComparison (L m:ℕ) (μ:Fin 4):=
  (1:Operator (Word L)) ⊗ₖ copyMap (barred (childWindow V k j μ)) m
/-- D058(a). Sum of a type projection acting in each of the m tensor factors. -/ def count (P:SourceOperator): (m:ℕ) → Operator (Copies SourceIndex m)
  | 0 => 0
  | m+1 => P ⊗ₖ (1:Operator (Copies SourceIndex m)) +
      (1:SourceOperator) ⊗ₖ count P m
/-- D058(b). The type-count operator transported into the current frame. -/ def countInFrame (c:TypeAt V h ell) (k:ℕ) (j:Word k) (m:ℕ):=
  adjointAction (carrierFrame V h ell k j m) (count c.val m)
/-- D057(a). Real four-dimensional event-coordinate vectors. -/ abbrev EventPoint:= Fin 4 → ℝ
/-- D057(a). Event coordinates for each length-L continuation label. -/ abbrev EventQuery (L:ℕ):= Word L → EventPoint
/-- D057(b). Conjugation sign of a pair of Pauli labels. -/ def pauliCharacter (s η:Fin 4): ℝ:= if s=0 ∨ η=0 ∨ s=η then 1 else -1
/-- D057(b). Product of the Pauli conjugation signs along two histories. -/ def fourierKernel:(L:ℕ) → Word L → Word L → ℝ
  | 0, _, _ => 1
  | L+1, (s,σ), (η,μ) => fourierKernel L s η * pauliCharacter σ μ
/-- D057(c). Normalized Pauli–Fourier coefficient of one event-coordinate component. -/ def fourierCoefficient (L:ℕ) (x:EventQuery L) (α:Fin 4) (s:Word L): ℝ:=
  (4^L:ℝ)⁻¹ * ∑ η:Word L, x η α * fourierKernel L s η
/-- D057(c). Reconstruction of event coordinates from their Pauli–Fourier coefficients. -/ def fourierPosition (L:ℕ) (a:Fin 4 → Word L → ℝ): EventQuery L:=
  fun η α => ∑ s:Word L, a α s * fourierKernel L s η
/-- D057(b), G021. S.III.1. Fourier kernel as a normalized Pauli trace. -/
theorem kernel_is_pauli_trace (L:ℕ) (s η:Word L): (fourierKernel L s η:ℂ) = ((2:ℂ)^L)⁻¹ * Matrix.trace ((Q L η)ᴴ * Q L s * Q L η * (Q L s)ᴴ):= by sorry
/-- D057(a). Diagonal record operator containing one event-coordinate component. -/ def coordinateObservable (L:ℕ) (x:EventQuery L) (α:Fin 4): Operator (Word L):=
  Matrix.diagonal (fun η => (x η α:ℂ))
/-- D057(c). Diagonal projector selecting all records whose event coordinates belong to M. -/ def eventProjection (L:ℕ) (x:EventQuery L) (M:Set EventPoint): Operator (Word L):= by
  classical
  exact Matrix.diagonal (fun η => if x η ∈ M then 1 else 0)
/-- D058(c). Event-region selection on records tensored with the represented type count. -/ def regionalCount (c:TypeAt V h ell) (k:ℕ) (j:Word k) (L m:ℕ) (x:EventQuery L) (M:Set EventPoint):=
  eventProjection L x M ⊗ₖ countInFrame V h ell c k j m
/-- G021. S.III.1–2. Fourier inversion and commuting coordinates. -/ theorem fourier_trace_representation (L:ℕ) (x:EventQuery L): fourierPosition L (fourierCoefficient L x) = x ∧ (∀ α β, coordinateObservable L x α *
  coordinateObservable L x β = coordinateObservable L x β * coordinateObservable L x α) ∧ ∀ M, IsProjection (eventProjection L x M):= by sorry
/-- D058(c). Joint-state trace of the regional type-count operator. -/ def regionalValue (c:TypeAt V h ell) (k:ℕ) (j:Word k) (L m:ℕ) (x:EventQuery L) (M:Set EventPoint): ℂ:=
  Matrix.trace (jointState V h ell k j L m * regionalCount V h ell c k j L m x M)
/-- D059. Partial trace over the records and all carrier factors except the first. -/ def firstMarginal {L m:ℕ} (R:Operator (Word L × Copies SourceIndex (m+1))): SourceOperator:= fun a b => ∑ η:Word L, ∑ r:Copies SourceIndex m,
      R (η,(a,r)) (η,(b,r))
/-- D059. Operator on the first carrier factor with identities on records and remaining factors. -/ def firstObservable (L m:ℕ) (B:SourceOperator): Operator (Word L × Copies SourceIndex (m+1)):=
  fun (η,(a,r)) (ξ,(b,s)) => if η = ξ ∧ r = s then B a b else 0
/-- G023. S.V.1(ii–iii). Unique positive marginal. -/ theorem nonlocal_restriction {L m:ℕ} (R:Operator (Word L × Copies SourceIndex (m+1))) (hR:R.PosSemidef): (firstMarginal R).PosSemidef ∧ ∀ Y:
  SourceOperator, (∀ B:SourceOperator, Matrix.trace (Y * B) = Matrix.trace (R * firstObservable L m B)) ↔ Y = firstMarginal R:= by sorry
/-- G022. S.V.2(ii), S.V.4. Unique receiving state and regional counts. -/ theorem path_conditional_event_description (V:ParentDirections) (hV:UnitaryDirections V) (h:ℕ) (ell:Word h) (k:ℕ) (j:Word k) (L m:ℕ) (μ:Fin 4):
  ∃! R:Operator (Word L × Copies SourceIndex m), R.PosSemidef ∧ (∀ X, Matrix.trace (R * X) = Matrix.trace (selectedIncoming V h ell k j L m μ * adjointAction
  (stepComparison V k j L m μ)ᴴ X)) ∧ ∀ (c:TypeAt V h ell) (x:EventQuery L) (M:Set EventPoint), Matrix.trace (R * regionalCount V h ell c (k+1) (j,μ) L m
  (fourierPosition L (fourierCoefficient L x)) M) = regionalValue V h ell c (k+1) (j,μ) L m x M:= by sorry
end
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable
/-- D062(c). Real 4-by-4 matrices for event bases, metrics and transports. -/ abbrev EventMatrix:= Matrix (Fin 4) (Fin 4) ℝ
/-- D062(a). Hermitian Pauli matrix representing the real four-vector v. -/ def pauliCarrier (v:EventPoint): Operator (Fin 2):=
  ∑ α:Fin 4, (v α:ℂ) • pauli α
/-- G024(a). Signed quadratic form with one positive temporal and three negative spatial squares. -/ def minkowskiInterval (v:EventPoint): ℝ:=
  (v 0)^2 - (v 1)^2 - (v 2)^2 - (v 3)^2
/-- N002(b). Coefficient matrix diag(1,−1,−1,−1) of the Pauli determinant. -/ def minkowskiForm:EventMatrix:= Matrix.diagonal ![1,-1,-1,-1]
/-- N004. A real matrix congruent to the Minkowski form by an invertible real basis change. -/ def IsLorentzMetric (g:EventMatrix): Prop:=
  ∃ B:EventMatrix, Matrix.det B ≠ 0 ∧ g = Bᵀ * minkowskiForm * B
/-- G024(a). S.III.3(ii). Pauli determinant as squared interval. -/ theorem pauli_interval (v:EventPoint): (pauliCarrier v)ᴴ = pauliCarrier v ∧ Matrix.det (pauliCarrier v) = (minkowskiInterval v:ℂ):= by sorry
section Polar
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- D062(b.ii). Spectral square root of the positive part of Hermitian A; zero for non-Hermitian A. -/ def positiveSqrt (A:Operator ι): Operator ι:=
  if h:A.IsHermitian then
    let U:Operator ι:= h.eigenvectorUnitary
    U * Matrix.diagonal (fun i => (Real.sqrt (h.eigenvalues i): ℂ)) * Uᴴ
  else 0
/-- D062(b.ii). Polar partial isometry of A, using zero inverse on its kernel. -/ def Pol (A:Operator ι): Operator ι:=
  let h:= Matrix.isHermitian_conjTranspose_mul_self A
  let U:Operator ι:= h.eigenvectorUnitary
  A * U * Matrix.diagonal (fun i => ((Real.sqrt (h.eigenvalues i))⁻¹:ℂ)) * Uᴴ
/-- D062(b.i). Hilbert–Schmidt norm of A. -/ def hsLength (A:Operator ι): ℝ:= Real.sqrt (pairing A A).re
/-- D062(b.i). Hilbert–Schmidt normalization of A; zero when A is zero. -/ def normalizedQ (A:Operator ι): Operator ι:= (hsLength A:ℂ)⁻¹ • A
/-- D062(b.i). Outer product of the normalized operator with itself; zero when A is zero. -/ def normalizedCorner (A:Operator ι): Superoperator ι:=
  rawOuter (normalizedQ A) (normalizedQ A)
end Polar
variable (V:ParentDirections) (k:ℕ) (j:Word k)
/-- N003(a). Predecessor operator embedded in the child grade by the parent direction. -/ def predecessorQ:Operator (FrameIndex (k+1)):= Q k j ⊗ₖ act (V k j) 1
/-- N003(a); G024(b). The selected Pauli-line component of the predecessor in the child grade. -/ def selectedQ (μ:Fin 4): Operator (FrameIndex (k+1)):= Q k j ⊗ₖ act (pauliLine μ) (act (V k j) 1)
/-- G024(b). Polar comparison obtained from the selected and predecessor corner square roots. -/ def polarStep (μ:Fin 4):=
  Pol (positiveSqrt (normalizedCorner (selectedQ V k j μ)) * positiveSqrt (normalizedCorner (predecessorQ V k j)))
theorem bures_temporal_ray (V:ParentDirections) (hV:UnitaryDirections V) (k:ℕ) (j:Word k) (μ:Fin 4) (hμ:selectedQ V k j μ ≠ 0): pairing /- G024(b). -/
  (selectedQ V k j μ) (predecessorQ V k j) = pairing (selectedQ V k j μ) (selectedQ V k j μ) ∧ 0 < (pairing (selectedQ V k j μ) (predecessorQ V k j)).re ∧
  polarStep V k j μ = (((hsLength (selectedQ V k j μ) * hsLength (predecessorQ V k j): ℝ): ℂ)⁻¹) • rawOuter (selectedQ V k j μ) (predecessorQ V k j) ∧
  (polarStep V k j μ)ᴴ * polarStep V k j μ = normalizedCorner (predecessorQ V k j) ∧ polarStep V k j μ * (polarStep V k j μ)ᴴ = normalizedCorner (selectedQ V k
  j μ) ∧ adjointAction (polarStep V k j μ) (normalizedCorner (predecessorQ V k j)) = normalizedCorner (selectedQ V k j μ):= by sorry
theorem receiving_temporal_line (V:ParentDirections) (hV:UnitaryDirections V) (k:ℕ) (j:Word k) (μ:Fin 4) (hμ:selectedQ V k j μ ≠ 0): /- G024(b). -/
  normalizedCorner (selectedQ V k j μ) = frameCorner (k+1) (j,μ) ∧ adjointAction (liftWindow k (windowLeft μ))ᴴ (normalizedCorner (selectedQ V k j μ)) =
  frameCorner (k+1) (j,0) ∧ adjointAction (windowLeft μ)ᴴ (pauliLine μ) = pauliLine 0:= by sorry
/-- D064(a.ii). Diagonal restriction of S in the matrix-unit basis of window operator space. -/ def recordRestriction (S:Superoperator WindowIndex): Superoperator WindowIndex:=
  ∑ α:WindowIndex × WindowIndex, T α α * S * T α α
/-- G028(c). S.III.2(iv). Diagonal corners fix the restriction. -/ theorem record_restriction_unique (S Y:Superoperator WindowIndex): (Y ∈ Submodule.span ℂ (Set.range (fun α:WindowIndex × WindowIndex => (T α α:
  Superoperator WindowIndex))) ∧ ∀ α, T α α * Y * T α α = T α α * S * T α α) ↔ Y = recordRestriction S:= by sorry
/-- G028(c). S.III.2(iii–iv). Restrict the transported curvature. -/ theorem record_curvature (V:ParentDirections) (k:ℕ) (j:Word k) (L:ℕ) (η:Word L) (μ ν:Fin 4) (α:WindowIndex × WindowIndex): act
  (recordRestriction (representedCurvature V k j L η μ ν)) (E α.1 α.2) = marginalComponent V k j L η μ ν α α • E α.1 α.2:= by sorry
/-- D064(a.iii). Sums w over histories whose event coordinates lie in the selected region M. -/ def eventPushforward (L:ℕ) (x:EventQuery L) (w:Word L → ℂ) (M:Set EventPoint): ℂ:= ∑ η:Word L, if x η ∈ M then w η else 0
/-- G028(c), D057(c). S.III.2(i). Unique projection onto all histories in a region. -/
theorem event_projector (L:ℕ) (x:EventQuery L) (M:Set EventPoint): eventProjection L x M = (∑ η:Word L, if x η ∈ M then E η η else 0) ∧ ∀ P:
  Operator (Word L), (∀ η, P * E η η = if x η ∈ M then E η η else 0) ↔ P = eventProjection L x M:= by sorry
/-- D061(a). Diagonal record operator with scalar component o at each continuation label. -/ def recordObservable (L:ℕ) (o:Word L → ℂ): Operator (Word L):= Matrix.diagonal o
/-- D061(a). Record operator tensored with the identity on all carrier factors. -/ def recordLift (L m:ℕ) (A:Operator (Word L)):=
  A ⊗ₖ (1:Operator (Copies SourceIndex m))
/-- D061(c). Joint-state trace of a record component selected by event region M. -/ def eventNumerator (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (x:EventQuery L) (o:Word L → ℂ) (M:Set EventPoint): ℂ:=
  Matrix.trace (R * recordLift L m (eventProjection L x M * recordObservable L o))
/-- D061(b). Joint-state trace of the event-region projector lifted to all carrier factors. -/ def eventWeight (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (x:EventQuery L) (M:Set EventPoint): ℂ:=
  eventNumerator L m R x (fun _ => 1) M
/-- D061(c). Singleton-event numerator divided by its weight, used at positive event weight. -/ def snapshotValue (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (x:EventQuery L) (o:Word L → ℂ) (p:EventPoint): ℂ:=
  eventNumerator L m R x o {p} / eventWeight L m R x {p}
/-- C043(a). S.III.2(v). Regional trace as a sum over histories. -/ theorem snapshot_reduction (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (x:EventQuery L) (o:Word L → ℂ) (M:Set EventPoint):
  eventNumerator L m R x o M = ∑ η:Word L, if x η ∈ M then o η * Matrix.trace (R * recordLift L m (E η η)) else 0:= by sorry
/-- G028(c). S.III.2(v). Pushforward of the weighted history sum. -/ theorem event_pushforward (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (x:EventQuery L) (o:Word L → ℂ) (M:Set EventPoint):
  eventNumerator L m R x o M = eventPushforward L x (fun η => Matrix.trace (R * recordLift L m (E η η)) * o η) M:= by sorry
/-- C043(a), G028(c). S.III.2(vi). Unique conditional value at positive weight. -/ theorem snapshot_unique (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (x:EventQuery L) (o:Word L → ℂ) (p:EventPoint) (hp:0 <
  (eventWeight L m R x {p}).re): eventWeight L m R x {p} * snapshotValue L m R x o p = eventNumerator L m R x o {p} ∧ ∃! z:ℂ, eventWeight L m R x {p} * z =
  eventNumerator L m R x o {p}:= by sorry
/-- D062(b.iii). Prefix record normalized by its trace, with the state interpretation at positive trace. -/ def futureRecord (L:ℕ):=
  (Matrix.trace (prefixMatrix V k j L))⁻¹ • prefixMatrix V k j L
/-- D062(b.iii). Future-grade operator coordinates together with their continuation labels. -/ abbrev FutureIndex (k L:ℕ):= (FrameIndex (k+L) × FrameIndex (k+L)) × Word L
/-- D062(b.iii). Maps each continuation label to its normalized future-frame vector with the same record. -/ def futureInclusion (k:ℕ) (j:Word k) (L:ℕ): Matrix (FutureIndex k L) (Word L) ℂ:= fun (a,η) ξ =>
  if η = ξ then vec (normalizedQ (Q (k+L) (appendWord j L η))) a else 0
/-- D062(b.iii). Conjugates the record matrix into the coherent future-frame representation. -/ def futureAssembly (k:ℕ) (j:Word k) (L:ℕ) (R:Operator (Word L)):=
  futureInclusion k j L * R * (futureInclusion k j L)ᴴ
/-- D062(b.iii). Future-frame representation of the trace-normalized prefix record. -/ def futureState (L:ℕ):=
  futureAssembly k j L (futureRecord V k j L)
theorem future_rank (k:ℕ) (j:Word k) (L:ℕ) (R:Operator (Word L)): (futureAssembly k j L R).rank = R.rank ∧ (R.PosSemidef → (futureAssembly k j L /- C043(b). -/
  R).PosSemidef) ∧ Matrix.trace (futureAssembly k j L R) = Matrix.trace R:= by sorry
/-- C043(c). Separates the first branch symbol from the rest of a continuation. -/ def splitFirst:(n:ℕ) → Word (n+1) → Fin 4 × Word n | 0, ((),μ) => (μ,()) | n+1, (η,ν) => let (μ,ξ):= splitFirst n η; (μ,(ξ,ν))
/-- C043(c). Regroups one future symbol into the current history at fixed total length. -/ def recordRegroup (k n:ℕ): Word k × Word (n+1) ≃ Word (k+1) × Word n where
  toFun:= fun (j,η) => let (μ,ξ):= splitFirst n η; ((j,μ),ξ)
  invFun:= fun ((j,μ),ξ) => (j,firstWord n μ ξ)
  left_inv:= by sorry
  right_inv:= by sorry
/-- C043(c). Permutation matrix implementing the history/future regrouping. -/ def regroupMatrix (k n:ℕ): Matrix (Word (k+1) × Word n) (Word k × Word (n+1)) ℂ:=
  fun b a => if recordRegroup k n a = b then 1 else 0
theorem record_regroup (k n:ℕ): (∀ j μ η, recordRegroup k n (j,firstWord n μ η) = ((j,μ),η)) ∧ (regroupMatrix k n)ᴴ * regroupMatrix k n = 1 ∧ /- C043(c). -/
  regroupMatrix k n * (regroupMatrix k n)ᴴ = 1 ∧ Fintype.card (Word k × Word (n+1)) = 4^(k+n+1) ∧ Fintype.card (Word (k+1) × Word n) = 4^(k+n+1):= by sorry
/-- D062(c). Event coordinates, an embedding of real directions and real branch transports to be realized. -/ structure EventRepresentation where
  events:(k:ℕ) → Word k → (L:ℕ) → EventQuery L
  tangent:(k:ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator
  transport:(k:ℕ) → Word k → Fin 4 → EventMatrix
variable (g:EventRepresentation) (k:ℕ) (j:Word k) (L:ℕ) (η:Word L)
/-- D062(f). Selects the μ block, subtracts its one-hop origin and applies the branch transport. -/ def advanceEventObservable (n:ℕ) (μ:Fin 4) (A:Fin 4 → Operator (Word (n+1))): Fin 4 → Operator (Word n):=
  fun α => ∑ β:Fin 4, (g.transport k j μ α β:ℂ) • ((A β).submatrix (firstWord n μ) (firstWord n μ) -
      (g.events k j 1 ((),μ) β:ℂ) • (1:Operator (Word n)))
/-- D062(f). Selected μ block of a lifted coordinate observable before rebasing. -/ def selectedCoordinate (n m:ℕ) (μ α:Fin 4): Operator (Word n × Copies SourceIndex m):=
  fun (η,a) (ξ,b) => recordLift (n+1) m (coordinateObservable (n+1) (g.events k j (n+1)) α) (firstWord n μ η,a) (firstWord n μ ξ,b)
/-- G021, G025(a). S.III.3(vi)(b). Coordinate operator in the Fourier basis. -/ theorem coordinate_fourier (g:EventRepresentation) (k:ℕ) (j:Word k) (L:ℕ) (α:Fin 4): coordinateObservable L (g.events k j L) α = ∑ s:Word L,
  (fourierCoefficient L (g.events k j L) α s:ℂ) • Matrix.diagonal (fun η => (fourierKernel L s η:ℂ)):= by sorry
/-- D062(d). Matrix whose columns are the four one-hop event displacement vectors. -/ def eventBasis:EventMatrix:= fun α μ => g.events k j (L+1) (η,μ) α - g.events k j L η α
/-- D062(d). Minkowski form represented through the inverse event-basis matrix. -/ def leafMetric:=
  ((eventBasis g k j L η)⁻¹)ᵀ * minkowskiForm * (eventBasis g k j L η)⁻¹
/-- D063(a). Commutator of the two real event-direction transports. -/ def tangentCurvature (μ ν:Fin 4):=
  g.transport k j μ * g.transport k j ν - g.transport k j ν * g.transport k j μ
/-- D063(a). Closed product of two real transports and their inverses. -/ def tangentLoop (μ ν:Fin 4):=
  g.transport k j μ * g.transport k j ν * (g.transport k j μ)⁻¹ * (g.transport k j ν)⁻¹
/-- D063(a). Comparison of the two successive-advance orders μν and νμ. -/ def successiveWindowLoop (μ ν:Fin 4):=
  pathComparison V k j 2 (((),ν),μ) * (pathComparison V k j 2 (((),μ),ν))ᴴ
/-- D062(e). Squared interval to a reference event in the represented displacement basis. -/ def geometricIntervalComponents (reference:EventPoint): Word L → ℂ:= fun η =>
  (minkowskiInterval ((eventBasis g k j L η)⁻¹ *ᵥ (g.events k j L η - reference)): ℂ)
/-- D063(b). Curvature components after transforming both endomorphism and both plane indices. -/ def leafRiemann (α β γ δ:Fin 4): ℝ:=
  ∑ μ:Fin 4, ∑ ν:Fin 4, ∑ a:Fin 4, ∑ b:Fin 4, eventBasis g k j L η α a * tangentCurvature g (k+L) (appendWord j L η) μ ν a b *
    (eventBasis g k j L η)⁻¹ b β * (eventBasis g k j L η)⁻¹ μ γ * (eventBasis g k j L η)⁻¹ ν δ
/-- D063(b). Ricci contraction of the represented curvature components. -/ def leafRicci:EventMatrix:= fun α β => ∑ γ:Fin 4, leafRiemann g k j L η γ α γ β
/-- D063(b). Contraction of the represented Ricci matrix with the inverse represented metric. -/ def leafScalar:ℝ:=
  ∑ α:Fin 4, ∑ β:Fin 4, (leafMetric g k j L η)⁻¹ α β * leafRicci g k j L η α β
/-- D063(b). Represented Ricci matrix minus half its scalar contraction times the represented metric. -/ def leafEinstein:=
  leafRicci g k j L η - (leafScalar g k j L η / 2) • leafMetric g k j L η
/-- G027(a). Represented curvature with the first index lowered by the represented metric. -/ def loweredRiemann (α β γ δ:Fin 4): ℝ:=
  ∑ a:Fin 4, leafMetric g k j L η α a * leafRiemann g k j L η a β γ δ
/-- G027(a). Algebraic curvature symmetries: pair antisymmetry, pair interchange and the cyclic identity. -/ def RiemannSymmetries (R:Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ): Prop:=
  (∀ a b c d, R a b c d = -R b a c d) ∧
  (∀ a b c d, R a b c d = -R a b d c) ∧
  (∀ a b c d, R a b c d = R c d a b) ∧
  (∀ a b c d, R a b c d + R a c d b + R a d b c = 0)
/-- G028(a). S.III.3(iv). Real source coefficients to be constructed independently from the window defects. -/ abbrev sourceCoefficients (D:Fin 4 → Fin 4 → Superoperator WindowIndex): EventMatrix:= by sorry
/-- G028(a). S.III.3(iv). Derived common normalization required by the source identity. -/ abbrev sourceNormalization:ℝ:= by sorry
/-- N005. Independent source coefficients of the actual defect family in its intrinsic Pauli basis. -/ def intrinsicSource:EventMatrix:=
  sourceCoefficients (windowDefect V k j)
/-- D064(a). Intrinsic source matrix transformed covariantly into the event-coordinate basis. -/ def leafSource:=
  ((eventBasis g k j L η)⁻¹)ᵀ * intrinsicSource V (k+L) (appendWord j L η) * (eventBasis g k j L η)⁻¹
/-- D064(a). Diagonal record of one represented source component. -/ def sourceRecord (α β:Fin 4):=
  recordObservable L (fun η => (leafSource V g k j L η α β:ℂ))
/-- D063(c). Diagonal record of one represented temporal-direction component. -/ def temporalRecord (α:Fin 4):=
  recordObservable L (fun η => (eventBasis g k j L η α 0:ℂ))
/-- D063(c). Diagonal record of one event-coordinate component of the closed transport loop. -/ def holonomyRecord (μ ν α β:Fin 4):= recordObservable L (fun η =>
  ((eventBasis g k j L η * tangentLoop g (k+L) (appendWord j L η) μ ν * (eventBasis g k j L η)⁻¹) α β:ℂ))
/-- D064(a). Diagonal record of one represented Einstein component. -/ def einsteinRecord (α β:Fin 4):=
  recordObservable L (fun η => (leafEinstein g k j L η α β:ℂ))
/-- G025(a); G026(a); G026(b); G027(a). Requirements for generated coordinates, Lorentz transports, loop agreement and curvature symmetries. -/ structure RealizesGeometry (V:ParentDirections) (g:EventRepresentation): Prop where
  origin:∀ k j, g.events k j 0 () = 0
  update:∀ k j n μ α, coordinateObservable n (g.events (k+1) (j,μ) n) α = advanceEventObservable g k j n μ
        (fun β => coordinateObservable (n+1) (g.events k j (n+1)) β) α
  nondegenerate:∀ k j L η, Matrix.det (eventBasis g k j L η) ≠ 0
  tangent_injective:∀ k j, Function.Injective (g.tangent k j)
  temporal_line:∀ k j, g.tangent k j ![1,0,0,0] = pauliLine 0
  step_action:∀ k j μ v, act (barred (childWindow V k j μ)) (g.tangent k j v) = g.tangent k j (g.transport k j μ *ᵥ v)
  step_invertible:∀ k j μ, Matrix.det (g.transport k j μ) ≠ 0
  metric_compatible:∀ k j μ, (g.transport k j μ)ᵀ * minkowskiForm * g.transport k j μ = minkowskiForm
  successive_loop:∀ k j μ ν v, act (barred (successiveWindowLoop V k j μ ν)) (g.tangent k j v) = g.tangent k j (tangentLoop g k j μ ν *ᵥ v)
  common_event_metric:∀ k j L η ξ, g.events k j L η = g.events k j L ξ → leafMetric g k j L η = leafMetric g k j L ξ
  riemann_symmetries:∀ k j L η, RiemannSymmetries (loweredRiemann g k j L η)
/-- G026(c). S.III.3(iii). Tangent and window actions agree under the embedding. -/
theorem geometric_common_action (V:ParentDirections) (hV:UnitaryDirections V) (g:EventRepresentation) (hg:RealizesGeometry V g) (k:ℕ) (j:Word
  k) (μ ν:Fin 4) (v:EventPoint): act (windowCurvature V k j μ ν) (g.tangent k j v) = g.tangent k j (tangentCurvature g k j μ ν *ᵥ v) ∧ act (windowDefect V
  k j μ ν) (g.tangent k j v) = g.tangent k j ((tangentLoop g k j μ ν - 1) *ᵥ v):= by sorry
/-- G026(d). S.III.3(iii), S.IV.2(i). An active sector detects nonzero tangent curvature on the same face. -/
theorem defect_type_detects_geometry (V:ParentDirections) (hV:UnitaryDirections V) (g:EventRepresentation) (hg:RealizesGeometry V g) (k:ℕ) (j:
  Word k) (μ ν:Fin 4) (hμν:μ < ν) (v:EventPoint) (hv:tangentCurvature g k j μ ν *ᵥ v ≠ 0): ∃ c:TypeAt V k j, ∃ X:WindowOperator, act c.val (act
  (windowDefect V k j μ ν) X) ≠ 0:= by sorry
/-- D063(c). Event-conditioned componentwise average of the represented metric, at positive weight. -/ def reducedMetric (k:ℕ) (j:Word k) (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (p:EventPoint): EventMatrix:=
  fun α β => (snapshotValue L m R (g.events k j L) (fun η => (leafMetric g k j L η α β:ℂ)) p).re
/-- D063(c). Event-conditioned componentwise average of the represented Ricci matrix, at positive weight. -/ def reducedRicci (k:ℕ) (j:Word k) (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (p:EventPoint): EventMatrix:=
  fun α β => (snapshotValue L m R (g.events k j L) (fun η => (leafRicci g k j L η α β:ℂ)) p).re
/-- D063(d). Contraction of reduced Ricci with the inverse reduced metric. -/ def reducedScalar (k:ℕ) (j:Word k) (L m:ℕ) (R:Operator (Word L × Copies SourceIndex m)) (p:EventPoint): ℝ:=
  ∑ α:Fin 4, ∑ β:Fin 4, (reducedMetric g k j L m R p)⁻¹ α β * reducedRicci g k j L m R p α β
/-- G027(b). S.III.3(iii,vi). Reduced Lorentz metric and Einstein contraction. -/
theorem reduced_geometry (V:ParentDirections) (g:EventRepresentation) (hg:RealizesGeometry V g) (k:ℕ) (j:Word k) (L m:ℕ) (R:Operator (Word L
  × Copies SourceIndex m)) (hR:R.PosSemidef) (p:EventPoint) (hp:0 < (eventWeight L m R (g.events k j L) {p}).re): IsLorentzMetric (reducedMetric g k j L
  m R p) ∧ ∀ α β, (snapshotValue L m R (g.events k j L) (fun η => (leafEinstein g k j L η α β:ℂ)) p).re = reducedRicci g k j L m R p α β - reducedScalar g k j
  L m R p / 2 * reducedMetric g k j L m R p α β:= by sorry
/-- G028(b). Nonzero derived normalization and the Einstein–source identity at every represented frame. -/ def FieldIdentity:Prop:=
  sourceNormalization ≠ 0 ∧ ∀ k j L η, leafEinstein g k j L η = sourceNormalization • leafSource V g k j L η
/-- G028(c). S.III.3(iv). Reduction preserves the assumed field identity. -/ theorem field_pushforward (V:ParentDirections) (g:EventRepresentation) (hfield:FieldIdentity V g) (k:ℕ) (j:Word k) (L m:ℕ) (R:Operator (Word
  L × Copies SourceIndex m)) (α β:Fin 4): einsteinRecord g k j L α β = (sourceNormalization:ℂ) • sourceRecord V g k j L α β ∧ (∀ M:Set EventPoint,
  eventNumerator L m R (g.events k j L) (fun η => (leafEinstein g k j L η α β:ℂ)) M = (sourceNormalization:ℂ) * eventNumerator L m R (g.events k j L) (fun η
  => (leafSource V g k j L η α β:ℂ)) M) ∧ ∀ p:EventPoint, snapshotValue L m R (g.events k j L) (fun η => (leafEinstein g k j L η α β:ℂ)) p =
  (sourceNormalization:ℂ) * snapshotValue L m R (g.events k j L) (fun η => (leafSource V g k j L η α β:ℂ)) p:= by sorry
/-- G029. Realizes parent directions by complete ambient comparisons with unchanged local compression. -/ def AmbientWindowRealization (I:Type) (S:ℕ → FiniteSupport I) (V:ParentDirections): Prop:= ∀ k j,
  ∃ (e:WindowHilbert →ₗᵢ[ℂ] HSColumns I)
    (W:WindowHilbert ≃ₗᵢ[ℂ] WindowHilbert)
    (U:HSColumns I ≃ₗᵢ[ℂ] HSColumns I), (∀ x, compression (S k).space (e x) = 0) ∧ U ∈ completionEnsemble (S k).space (LinearIsometryEquiv.refl ℂ _) ∧
    (∀ x a, W x a = (V k j *ᵥ fun b => x b) a) ∧ ∀ x, U (e x) = e (W x)
/-- G029; G022. Unique positive receiving joint operator reproducing every selected trace and regional count. -/ def PathSnapshotContract:Prop:=
  ∀ h (ell:Word h) k (j:Word k) n m μ,
    ∃! R:Operator (Word n × Copies SourceIndex m), R.PosSemidef ∧
      (∀ X, Matrix.trace (R * X) = Matrix.trace (selectedIncoming V h ell k j n m μ * adjointAction (stepComparison V k j n m μ)ᴴ X)) ∧
      ∀ (c:TypeAt V h ell) (M:Set EventPoint), Matrix.trace (R * regionalCount V h ell c (k+1) (j,μ) n m (g.events (k+1) (j,μ) n) M) =
        regionalValue V h ell c (k+1) (j,μ) n m (g.events (k+1) (j,μ) n) M
/-- G028(d); G029. One family realizes support advances, window flows and event geometry with unique curvature and source coefficients. -/ def RealizesStartingRules (I:Type) [Infinite I] (S:ℕ → FiniteSupport I) (r:∀ k, SupportAdvance (S k)) (V:ParentDirections) (g :
  EventRepresentation): Prop:= (S 0).space = initialSupport I ∧
      (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) ∧
      (∀ k, Nonempty (EuclideanSpace ℂ (FrameIndex k) ≃ₗᵢ[ℂ] (S k).space)) ∧ UnitaryDirections V ∧ AmbientWindowRealization I S V ∧
      RealizesGeometry V g ∧ FieldIdentity V g ∧ PathSnapshotContract V g ∧
      (∀ a κ:ℝ, (∀ k j L η, leafRicci g k j L η - (a * leafScalar g k j L η) • leafMetric g k j L η = κ • leafSource V g k j L η) ↔ a = 1/2 ∧ κ = 1) ∧
      (∃ k j μ ν, μ < ν ∧ ∃ v:EventPoint, tangentCurvature g k j μ ν *ᵥ v ≠ 0) ∧
      (∀ k j μ ν, (linearAct (windowDefect V k j μ ν)).range = (linearAct (windowCurvature V k j μ ν)).range)
/-- C044. S.III.3(vi), S.V.4(iii). Interval snapshot after one step. -/ theorem interval_snapshot_advance (V:ParentDirections) (hV:UnitaryDirections V) (g:EventRepresentation) (hg:RealizesGeometry V g) (h:ℕ) (ell:
  Word h) (k:ℕ) (j:Word k) (n m:ℕ) (μ:Fin 4) (reference p:EventPoint): coordinateObservable n (g.events (k+1) (j,μ) n) = advanceEventObservable g k j
  n μ (coordinateObservable (n+1) (g.events k j (n+1))) ∧ snapshotValue n m (jointState V h ell (k+1) (j,μ) n m) (g.events (k+1) (j,μ) n)
  (geometricIntervalComponents g (k+1) (j,μ) n reference) p = Matrix.trace (selectedIncoming V h ell k j n m μ * adjointAction (stepComparison V k j n m μ)ᴴ
  (recordLift n m (eventProjection n (g.events (k+1) (j,μ) n) {p} * recordObservable n (geometricIntervalComponents g (k+1) (j,μ) n reference)))) / Matrix.trace
  (selectedIncoming V h ell k j n m μ * adjointAction (stepComparison V k j n m μ)ᴴ (recordLift n m (eventProjection n (g.events (k+1) (j,μ) n) {p}))):= by sorry
end
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part10Draft
open Part8Draft Part9Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
attribute [local instance] Classical.propDecidable
variable (V:ParentDirections) (k:ℕ) (j:Word k)
/-- D066(a). Labels for a direction pair and a window matrix unit in the defect sample family. -/ abbrev SampleIndex:= (Fin 4 × Fin 4) × SourceIndex
/-- D066(a). Sector projections of the actual μ<ν defect samples; zero for the other ordered pairs. -/ def sectorSamples (c:TypeAt V k j) (q:SampleIndex): WindowOperator:=
  if q.1.1 < q.1.2 then act c.val (sample V k j q.1.1 q.1.2 q.2.1 q.2.2) else 0
/-- D066(b). Positive operator summing both left and right Gram contributions of a finite sample family. -/
def sampleQuadratic {ι τ:Type} [Fintype ι] [DecidableEq ι] [Fintype τ] (X:τ → Operator ι): Operator ι:= ∑ q, ((X q)ᴴ * X q + X q * (X q)ᴴ)
/-- D066(b). Inclusion of the three normalized spatial Pauli directions into the window matrix coordinates. -/ def spatialEmbedding:Matrix WindowIndex (Fin 3) ℂ:=
  fun a s => normalizedPauli s.succ a.1 a.2
/-- D066(b). Defect-sample quadratic operator restricted to the three spatial Pauli directions. -/ def sectorQuadratic (c:TypeAt V k j): Operator (Fin 3):=
  spatialEmbeddingᴴ * sampleQuadratic (sectorSamples V k j c) * spatialEmbedding
theorem spatialEmbedding_spec:spatialEmbeddingᴴ * spatialEmbedding = 1 ∧ spatialEmbedding * spatialEmbeddingᴴ = spatialProjection:= by sorry
theorem sampleQuadratic_basis_independent {ι τ:Type} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ] (X:τ → Operator ι) (U:Operator τ) (hU :
  IsMatrixUnitary U): sampleQuadratic (fun q => ∑ r, U r q • X r) = sampleQuadratic X:= by sorry
/-- G031. Specifies the spatial quadratic form as the sum of squared sample and adjoint-sample responses. -/ def RepresentsDefectQuadratic (c:TypeAt V k j) (A:Operator (Fin 3)): Prop:= ∀ v:Fin 3 → ℂ,
    dotProduct (star v) (A *ᵥ v) = ∑ q:SampleIndex, (dotProduct (star (sectorSamples V k j c q *ᵥ (spatialEmbedding *ᵥ v)))
        (sectorSamples V k j c q *ᵥ (spatialEmbedding *ᵥ v)) + dotProduct (star ((sectorSamples V k j c q)ᴴ *ᵥ (spatialEmbedding *ᵥ v)))
        ((sectorSamples V k j c q)ᴴ *ᵥ (spatialEmbedding *ᵥ v)))
/-- G031. S.IV.3(iii). Samples fix the sector quadratic. -/ theorem sectorQuadratic_characterization (V:ParentDirections) (k:ℕ) (j:Word k) (c:TypeAt V k j): RepresentsDefectQuadratic V k j c (sectorQuadratic V k
  j c) ∧ ∀ A, RepresentsDefectQuadratic V k j c A → A = sectorQuadratic V k j c:= by sorry
/-- G031. S.IV.3(iii). Positive semidefinite sector quadratic. -/ theorem sectorQuadratic_pos (V:ParentDirections) (k:ℕ) (j:Word k) (c:TypeAt V k j): (sectorQuadratic V k j c).PosSemidef:= by sorry
section Spectral
variable {ι:Type} [Fintype ι] [DecidableEq ι]
/-- G031. Orthogonal projection whose fixed space is the level eigenspace of A. -/ def IsEigenProjection (A:Operator ι) (level:ℝ) (P:Operator ι): Prop:=
  IsProjection P ∧ ∀ v:ι → ℂ, P *ᵥ v = v ↔ A *ᵥ v = (level:ℂ) • v
end Spectral
/-- G031. Three nonnegative eigenvalues of the sector quadratic, counted with multiplicity. -/ def spectralLevels (c:TypeAt V k j): Fin 3 → ℝ:=
  (sectorQuadratic_pos V k j c).isHermitian.eigenvalues
/-- G031. S.IV.3(v). Three nonnegative roots with multiplicity. -/ theorem three_root_spectrum (V:ParentDirections) (k:ℕ) (j:Word k) (c:TypeAt V k j): (∀ g, 0 ≤ spectralLevels V k j c g) ∧ (sectorQuadratic V k j
  c).charpoly = ∏ g:Fin 3, (Polynomial.X - Polynomial.C (spectralLevels V k j c g:ℂ)):= by sorry
/-- G034. Superoperator obtained by transporting a type projection through matrix adjunction. -/ def conjugateProjection (P:SourceOperator): SourceOperator:=
  fun a b => star (P (a.2,a.1) (b.2,b.1))
theorem conjugate_sectors (V:ParentDirections) (k:ℕ) (j:Word k) (c:TypeAt V k j): ∃! d:TypeAt V k j, d.val = conjugateProjection c.val ∧ /- G034. -/
  sectorQuadratic V k j d = sectorQuadratic V k j c:= by sorry
/-- G033. Real trace as a real-linear functional on Hermitian matrices. -/ def hermitianTrace {ι:Type} [Fintype ι] [DecidableEq ι] :
    selfAdjoint (Operator ι) →ₗ[ℝ] ℝ where
  toFun H:= (Matrix.trace (H:Operator ι)).re
  map_add':= by intros; simp
  map_smul':= by intros; simp
theorem generator_counts:Module.finrank ℝ (hermitianTrace (ι:= Fin 3)).ker = 8 ∧ Module.finrank ℝ (hermitianTrace (ι:= Fin 2)).ker = 3 ∧ Module.finrank /- G033. -/
  ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1:= by sorry
theorem generator_covariance (G:Unit32) (h:Generators32) (X:Matrix32): action32 G (generatorAction32 h X) = Complex.I • (((G.1:Operator (Fin 3)) * /- G033. -/
  (h.1:Operator (Fin 3)) * (G.1:Operator (Fin 3))ᴴ) * action32 G X - action32 G X * ((G.2:Operator (Fin 2)) * (h.2:Operator (Fin 2)) * (G.2:Operator
  (Fin 2))ᴴ)):= by sorry
/-- G029; G031; G034; C041(c). Canonical active central sectors, positive quadratics, unique spectral projections and conjugate sectors. -/ def CanonicalDefectDecomposition:Prop:= ∀ k j,
  (∃! S:Finset SourceOperator, ∀ P, P ∈ S ↔ IsMinimalCentral (typeAlgebra V k j) P ∧ active V k j P) ∧
  ∀ c:TypeAt V k j, (sectorQuadratic V k j c).PosSemidef ∧
    (∀ level:ℝ, ∃! P:Operator (Fin 3), IsEigenProjection (sectorQuadratic V k j c) level P) ∧
    ∃! d:TypeAt V k j, d.val = conjugateProjection c.val ∧ sectorQuadratic V k j d = sectorQuadratic V k j c
end
end PalomarChallenge.Part10Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder
attribute [local instance] Classical.propDecidable
variable (V:ParentDirections) (k:ℕ) (j:Word k)
/-- G030. Two copies of the window coordinate space for the two linking orientations. -/ abbrev LinkIndex:= WindowIndex ⊕ WindowIndex
/-- G030. Operators on the direct sum of the two window copies. -/ abbrev LinkOperator:= Operator LinkIndex
/-- G030. Superoperators on the linking operator space. -/ abbrev LinkAction:= Superoperator LinkIndex
/-- G030. Embeds a window operator in the upper off-diagonal block, with other blocks zero. -/ def linkUpper (X:WindowOperator): LinkOperator:= Matrix.fromBlocks 0 X 0 0
/-- G030. Embeds a window operator in the lower off-diagonal block, with other blocks zero. -/ def linkLower (X:WindowOperator): LinkOperator:= Matrix.fromBlocks 0 0 X 0
/-- G030; G034. Applies the type action to each off-diagonal block and annihilates both diagonal blocks. -/ def linkedTypeApply (P:SourceOperator) (X:LinkOperator): LinkOperator:=
  Matrix.fromBlocks 0 (act P (X.submatrix Sum.inl Sum.inr)) (act P (X.submatrix Sum.inr Sum.inl)) 0
/-- G030. Matrix of the represented type action on linking operators. -/ def linkedType (P:SourceOperator): LinkAction:=
  fun a b => linkedTypeApply P (E b.1 b.2) a.1 a.2
/-- G030. The blank and next outcome columns of the same closed dilation. -/ def linkColumn (V:WindowOperator): Matrix (Fin 4 × WindowIndex) LinkIndex ℂ:=
  fun a b => b.elim (fun x => closedDilation V a (0,x)) (fun x => closedDilation V a (1,x))
/-- G030. Both selected dilation columns expressed in normalized Pauli coordinates. -/ def linkPauliColumn (V:WindowOperator): Matrix (Fin 4 × Fin 4) LinkIndex ℂ:=
  ((1:Operator (Fin 4)) ⊗ₖ pauliCoordinates) * linkColumn V
/-- G030. Conjugation map from the two-orientation operator space into the closed record space. -/
def linkRecordInclusion (V:WindowOperator): Matrix RecordIndex (LinkIndex × LinkIndex) ℂ:= linkPauliColumn V ⊗ₖ (linkPauliColumn V).map (starRingEnd ℂ)
/-- G030. Matrix of the selected upper or lower off-diagonal embedding. -/ def linkInsertion (forward:Bool): Matrix (LinkIndex × LinkIndex) SourceIndex ℂ:=
  fun a b => (if forward then linkUpper (E b.1 b.2) else linkLower (E b.1 b.2)) a.1 a.2
/-- G030. Permutation exchanging closed-record outcomes zero and one. -/ def recordSwap:Operator (Fin 4):= !![0,1,0,0; 1,0,0,0; 0,0,1,0; 0,0,0,1]
/-- G030. Complete closed dilation expressed in Pauli coordinates on the window factor. -/ def fullRecordFrame (V:WindowOperator):=
  ((1:Operator (Fin 4)) ⊗ₖ pauliCoordinates) * closedDilation V
/-- G030. Conjugates the outcome swap into the complete Pauli-record coordinates. -/ def recordBridge (V:WindowOperator): Operator (Fin 4 × Fin 4):=
  fullRecordFrame V * (recordSwap ⊗ₖ (1:WindowOperator)) * (fullRecordFrame V)ᴴ
/-- G030. Right multiplication by the record-coordinate bridge. -/ def recordRightBridge (V:WindowOperator): Operator RecordIndex:= twoSided 1 (recordBridge V)
/-- G030. Left multiplication by the record-coordinate bridge. -/ def recordLeftBridge (V:WindowOperator): Operator RecordIndex:= twoSided (recordBridge V) 1
/-- G030. Adjoint branch comparison acting on both window orientations. -/ def linkStep (μ:Fin 4): LinkAction:=
  barred (Matrix.fromBlocks (childWindow V k j μ) 0 0 (childWindow V k j μ))
/-- G030. Projection onto the selected off-diagonal orientation in linking operator space. -/ def linkOrientation (forward:Bool): LinkAction:=
  if forward then twoSided (Matrix.fromBlocks 1 0 0 0) (Matrix.fromBlocks 0 0 0 1)
  else twoSided (Matrix.fromBlocks 0 0 0 1) (Matrix.fromBlocks 1 0 0 0)
/-- G030. Unital star algebra generated by represented type actions and the two orientation projections. -/ def neutralAlgebra:StarSubalgebra ℂ LinkAction:=
  StarAlgebra.adjoin ℂ {A | (∃ B ∈ typeAlgebra V k j, A = linkedType B) ∨ A = linkOrientation true ∨ A = linkOrientation false}
/-- G030. A unitary in the commutant of the represented type-and-orientation algebra. -/ def IsNeutral (N:LinkAction): Prop:=
  IsMatrixUnitary N ∧ ∀ A ∈ neutralAlgebra V k j, Commute N A
/-- G017; G030. Two columns given by the normalized temporal and selected Pauli directions. -/ def markedRight (s:Fin 4): Matrix WindowIndex (Fin 2) ℂ:=
  fun a b => normalizedPauli (if b = 0 then 0 else s) a.1 a.2
/-- G017; G030. Represents a 3-by-2 matrix between the marked window supports. -/ def markedMatrix (s:Fin 4) (X:Matrix32): WindowOperator:=
  spatialEmbedding * X * (markedRight s)ᴴ
/-- G030. Scalar phase acting on the three-dimensional factor. -/ def scalarPhaseUnitary (u:unitary ℂ): Matrix.unitaryGroup (Fin 3) ℂ:=
  ⟨(u:ℂ) • 1, by
    obtain ⟨hu,hv⟩:= Unitary.mem_iff.mp u.property
    apply Unitary.mem_iff.mpr
    constructor <;> simp only [star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, hu, hv, one_smul]⟩
/-- G030. Relative phase on the three-dimensional factor, with identity on the two-dimensional factor. -/ def relativeElement (u:unitary ℂ): Unit32:=
  (scalarPhaseUnitary u, 1)
/-- G030. Unit complex phase exp(i t), regarded as an element of U(1). -/ def phase (t:ℝ): unitary ℂ:= ⟨Complex.exp ((t:ℂ) * Complex.I), by
  apply Unitary.mem_iff_star_mul_self.mpr
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp⟩
namespace Matched
/-- G030. Unitaries on the linking operator space. -/ abbrev LinkedGroup:= Matrix.unitaryGroup (LinkIndex × LinkIndex) ℂ
/-- G030. Unitaries on the complete record. -/ abbrev RecordGroup:= Matrix.unitaryGroup RecordIndex ℂ
/-- G030. Express both orientations in the same window coordinates. -/ def basis (U:WindowOperator): LinkAction:= barred (Matrix.fromBlocks U 0 0 U)
/-- G030. Compare along the ordered continuation. -/ def route (V:ParentDirections) (k:ℕ) (j:Word k) (n:ℕ) (η:Word n):= basis (pathComparison V k j n η)
/-- G030. Express an action in path coordinates. -/ def inCoordinates (F A:LinkAction):= Fᴴ * A * F
/-- G030. Include the two orientations in the record after changing coordinates. -/ def inclusion (P:WindowOperator) (F:LinkAction):= linkRecordInclusion P * F
/-- G029; G030. A common embedding extends every record unitary while fixing the local compression. -/ def AllRecordUnitaries (I:Type) (S:ℕ → FiniteSupport I): Prop:= ∀ k,
  ∃ e:EuclideanSpace ℂ RecordIndex →ₗᵢ[ℂ] HSColumns I, (∀ x, compression (S k).space (e x) = 0) ∧ ∀ G:RecordGroup,
  ∃ (W:EuclideanSpace ℂ RecordIndex ≃ₗᵢ[ℂ] EuclideanSpace ℂ RecordIndex) (U:HSColumns I ≃ₗᵢ[ℂ] HSColumns I),
    (∀ x i, W x i = ((G:Operator RecordIndex) *ᵥ fun b => x b) i) ∧ U ∈ completionEnsemble (S k).space (LinearIsometryEquiv.refl ℂ _) ∧ ∀ x, U (e x) = e (W x)
/-- G030. The same continuation is described before and after its first symbol joins the history. -/ def MatchedRecords (V:ParentDirections) (C:Operator RecordIndex) (A:LinkAction): Prop:=
  ∀ k (j:Word k) (μ:Fin 4) n (η:Word n),
    let ℓ:= appendWord (k:=k+1) (j,μ) n η
    let P:= V (k+1+n) ℓ
    let F:= route V k j (1+n) (appendWord (k:=1) ((),μ) n η)
    let H:= route V (k+1) (j,μ) n η
    let T:= linkStep V k j μ
    (inclusion P H)ᴴ * inclusion P F = T ∧ C * inclusion P F = inclusion P F * inCoordinates F A ∧ C * inclusion P H = inclusion P H * inCoordinates H A ∧
    inCoordinates H A * T = T * inCoordinates F A ∧ ∀ c:TypeAt V (k+1+n) ℓ, inCoordinates H (linkedType c.val) * T = T * inCoordinates F (linkedType c.val) ∧
    (Commute (inCoordinates H A) (inCoordinates H (linkedType c.val)) ↔ Commute (inCoordinates F A) (inCoordinates F (linkedType c.val)))
/-- G030. Only the common scalars fix every selected marked input. -/ def DetectsAction (V:ParentDirections): Prop:= ∀ k j (s:Fin 4), s ≠ 0 → ∀ G:Unit32,
  (∀ X, act (typeSupport V k j) (markedMatrix s X) = markedMatrix s X → action32 G X = X) ↔ G ∈ representation32.ker
/-- G030. The left and right action on the complete marked compression in the ternary bimodule. -/ structure MarkedComparison (V:ParentDirections) (s:Fin 4) where
  spatial:s ≠ 0
  complete:∀ k j, MarkedComplete V k j s
  closed:Unit32 →* RecordGroup
  action:Unit32 →* LinkedGroup
  recording:∀ k j G, (closed G).val * linkRecordInclusion (V k j) = linkRecordInclusion (V k j) * (action G).val
  transition:∀ G, MatchedRecords V (closed G).val (action G).val
  matrix_action:∀ G X, act (action G).val (linkUpper (markedMatrix s X)) = linkUpper (markedMatrix s (action32 G X))
  matrix_adjoint:∀ G X, act (action G).val (linkLower (markedMatrix s X)ᴴ) = linkLower (markedMatrix s (action32 G X))ᴴ
  scalar_kernel:∀ G, closed G = 1 ↔ ∃ u:unitary ℂ, G.1.val = (u:ℂ) • 1 ∧ G.2.val = (u:ℂ) • 1
  adjunction:∀ G X, act (action G).val Xᴴ = (act (action G).val X)ᴴ
/-- G030; G034. The central circle on selected sectors agrees with the relative action on both marked orientations. -/ structure RetainedComparison {V:ParentDirections} {s:Fin 4} (M:MarkedComparison V s) where
  closed:unitary ℂ →* RecordGroup
  action:unitary ℂ →* LinkedGroup
  charge:LinkAction
  inclusion:∀ k j, (linkRecordInclusion (V k j))ᴴ * linkRecordInclusion (V k j) = 1
  forward_record:∀ k j, linkRecordInclusion (V k j) * linkInsertion true = recordRightBridge (V k j) * sourceInclusion (V k j)
  reverse_record:∀ k j, linkRecordInclusion (V k j) * linkInsertion false = recordLeftBridge (V k j) * sourceInclusion (V k j)
  recording:∀ k j u, (closed u).val * linkRecordInclusion (V k j) = linkRecordInclusion (V k j) * (action u).val
  transition:∀ k j μ u, (action u).val * linkStep V k j μ = linkStep V k j μ * (action u).val
  histories:∀ u, MatchedRecords V (closed u).val (action u).val
  retained:∀ k j u, Commute (action u).val (linkedType (typeSupport V k j))
  normalize_upper:∀ u X, act (action u).val (linkUpper (markedMatrix s X)) = act (M.action (relativeElement u)).val (linkUpper (markedMatrix s X))
  normalize_lower:∀ u X, act (action u).val (linkLower (markedMatrix s X)ᴴ) = act (M.action (relativeElement u)).val (linkLower (markedMatrix s X)ᴴ)
  forward:∀ u X, act (action u).val (linkUpper X) = linkUpper ((u:ℂ) • X)
  reverse:∀ u X, act (action u).val (linkLower Xᴴ) = linkLower (((u:ℂ) • X)ᴴ)
  neutral:∀ k j u, IsNeutral V k j (action u).val
  neutral_center:∀ k j u N, IsNeutral V k j N → Commute (action u).val N
  generator:HasDerivAt (fun t:ℝ => (action (phase t)).val) (Complex.I • charge) 0
  hermitian:charge.IsHermitian
  sectors:∀ k j (c:TypeAt V k j), Commute charge (linkedType c.val)
  charge_resolution:∀ k j (c:TypeAt V k j) (y:ℝ), ∃! P:LinkAction, IsProjection P ∧ ∀ x:(LinkIndex × LinkIndex) → ℂ, P *ᵥ x = x ↔ linkedType c.val *ᵥ x = x ∧ charge *ᵥ x = (y:ℂ) • x
  conjugate_charge:∀ X (y:ℝ), act charge X = (y:ℂ) • X → act charge Xᴴ = (-y:ℂ) • Xᴴ
/-- G030; G033. The same unitary representations act on both orientations and on the Pauli record. Recompute each defect in the transformed windows. -/ def Recorded {V:ParentDirections} {s:Fin 4} (M:MarkedComparison V s): Prop:=
  ∃ (T:Unit32 →* Matrix.unitaryGroup LinkIndex ℂ) (U:Unit32 →* Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ),
  let ρ:= fun k j X => linkRecordInclusion (V k j) *ᵥ vec (linkUpper (markedMatrix s X))
  (∀ h:Generators32, ∃ γ:Multiplicative ℝ →* Unit32, ∀ k j X,
    HasDerivAt (fun t:ℝ => barred (U (γ (Multiplicative.ofAdd t))).val *ᵥ ρ k j X) (ρ k j (generatorAction32 h X)) 0) ∧
  (∀ k j (h:Generators32), (∀ X, act (typeSupport V k j) (markedMatrix s X) = markedMatrix s X →
    ρ k j (generatorAction32 h X) = 0) ↔ h ∈ commonScalarGenerators) ∧ ∀ G, MatchedRecords V (barred (U G).val) (barred (T G).val) ∧
  (∀ X, act (barred (T G).val) (linkUpper (markedMatrix s X)) = act (M.action G).val (linkUpper (markedMatrix s X))) ∧
  (∀ X, act (barred (T G).val) (linkLower (markedMatrix s X)ᴴ) = act (M.action G).val (linkLower (markedMatrix s X)ᴴ)) ∧
  ∀ k j, let C:= linkRecordInclusion (V k j)
  barred (U G).val * C = C * barred (T G).val ∧ ∀ μ ν X,
  let B:= fun i => let W:= childWindow V k j i; adjointAction (T G).val (Matrix.fromBlocks W 0 0 W)
  C *ᵥ vec (act (plaquetteDefect (B μ) (B ν)) (linkUpper (markedMatrix s (action32 G X)))) =
    barred (U G).val *ᵥ (C *ᵥ vec (linkUpper (act (windowDefect V k j μ ν) (markedMatrix s X))))
end Matched
theorem linked_conjugation (P:SourceOperator) (X:LinkOperator): act (linkedType (conjugateProjection P)) X = (act (linkedType P) Xᴴ)ᴴ:= by sorry /- G034. -/
/-- C028 and S.III.3(ii,vi). Reproduce all four effects on the input space. In fixed Pauli
representatives, read the ordered tangent axes from the parent matrix entry (y,x). -/
def EventReading (V : ParentDirections) (g : EventRepresentation) : Prop:=
  (∀ k j i, (∑ μ, (g.events k j 1 ((),μ) i : ℂ) • measurementEffect (V k j) μ) = measurementEffect (V k j) i) ∧
  ∀ k j v, let P:= fun i l => ((windowLeft i)ᴴ * pauliLine i)ᴴ * ((windowLeft l)ᴴ * pauliLine l)
           let z:= Matrix.trace (P ⟨1,by decide⟩ ⟨2,by decide⟩ * V k j)
           let B:= ![pauliLine ⟨0,by decide⟩, P ⟨0,by decide⟩ ⟨3,by decide⟩ + P ⟨3,by decide⟩ ⟨0,by decide⟩, (-Complex.I) • P ⟨0,by decide⟩ ⟨3,by decide⟩ + Complex.I • P ⟨3,by decide⟩ ⟨0,by decide⟩,
             (-1/(z.im : ℂ)) • pauliLine ⟨0,by decide⟩ + ((z.re : ℂ)/z.im) • pauliLine ⟨3,by decide⟩]
           g.tangent k j v = ∑ i, (v i : ℂ) • B i
/-- G025–G029. The same coherent columns determine the labelled intervals under EventReading.
The event map identifies distinct labels. Its pushforward uses the given state, including at zero weight. -/
def DeterminesEvents (V : ParentDirections) (g : EventRepresentation) : Prop:=
  EventReading V g ∧
  (∀ k j μ, g.events k j 1 ((),μ) = Pi.single μ 1) ∧
  (∀ k j n μ (η : Word n), g.events k j (n+1) (firstWord n μ η) = Pi.single μ 1 + (g.transport k j μ)⁻¹ *ᵥ g.events (k+1) (j,μ) n η) ∧
  (∀ W h, UnitaryDirections W → (∀ k j, closedColumn (W k j) = closedColumn (V k j)) → RealizesGeometry W h → EventReading W h →
    W = V ∧ h = g ∧ geometricIntervalComponents h = geometricIntervalComponents g) ∧
  (g.events 0 () 2 (((),⟨0,by decide⟩),⟨3,by decide⟩) = g.events 0 () 2 (((),⟨3,by decide⟩),⟨0,by decide⟩)) ∧
  ∀ k j L m (ρ : Operator (Word L × Copies SourceIndex m)),
    let x:= g.events k j L
    (∀ M, eventProjection L x M = ∑ η : Word L, if x η ∈ M then E η η else 0) ∧
    (∀ o M, eventNumerator L m ρ x o M = eventPushforward L x (fun η => Matrix.trace (ρ * Part9Draft.recordLift L m (E η η)) * o η) M) ∧
    ∀ p, ρ.PosSemidef → 0 < (eventWeight L m ρ x {p}).re →
      (∀ o, ∃! z : ℂ, eventWeight L m ρ x {p} * z = eventNumerator L m ρ x o {p}) ∧
      ∀ α β, reducedRicci g k j L m ρ p α β - reducedScalar g k j L m ρ p / ((2 : ℕ) : ℝ) * reducedMetric g k j L m ρ p α β =
        ((sourceNormalization : ℂ) * snapshotValue L m ρ x (fun η => (leafSource V g k j L η α β : ℂ)) p).re
/-- C045, G029–G031, G033–G034. S.I.1, S.II.2, S.III.3, S.IV.2–3, S.V. A single family realizes geometry and marked symmetry for each R in (0,4], with source tt = -R/2. -/
theorem palomar_challenge : (∃ I : Type, Infinite I) ∧ ∀ (I : Type) [Infinite I], ¬ FiniteDimensional ℂ (positionHilbert I) ∧
    ∀ R : ℝ, 0 < R → R ≤ 4 → ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g : EventRepresentation),
      (∀ k j L η, leafScalar g k j L η = R) ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧
      RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧
      (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧
      ∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M := by sorry
/-- G029, D032, S.III.3(ii,vi). With the same windows and ordered axes, reconstructing the labelled children characterizes the joint event map. -/
theorem joint_child_recovery (I : Type) [Infinite I] (R : ℝ) (hR : 0 < R) (hmax : R ≤ 4) :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g : EventRepresentation),
      (∀ k j L η, leafScalar g k j L η = R) ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧
      RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧ (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧
      (∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M) ∧
      ∀ h : EventRepresentation, RealizesGeometry V h → h.tangent = g.tangent → ((∀ k j μ, Q k j ⊗ₖ pauliCarrier (h.events k j 1 ((),μ)) = Q (k+1) (j,μ)) ↔ h = g) := by sorry
end
end PalomarChallenge.GaugeStatements
/-! ## Additional results established in the Solution

The following declarations record additional mathematical consequences established in the Solution. They are included here for ease of inspection and reference. -/
noncomputable section
open scoped Matrix BigOperators
namespace BoundaryV2
/-- S.V.5. Comparison matrix space. -/ abbrev Operator (ι:Type*):= Matrix ι ι ℂ
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
/-- S.V.5. Two-sided action of U. -/ def adjointAction (U X:Matrix ι ι ℂ): Matrix ι ι ℂ:= U * X * Uᴴ
end BoundaryV2
open BoundaryV2
namespace ChallengeIV
/-- S.V.5(ii). Orthogonal resolution of a support. -/ structure ProjectionResolution (κ ι:Type*) [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] where
  proj:κ → Operator ι
  support:Operator ι
  selfadjoint:∀ a, (proj a)ᴴ = proj a
  orthogonal:∀ a b, proj a * proj b = if a = b then proj a else 0
  sum_eq:∑ a, proj a = support
end ChallengeIV
namespace PartVOccurrenceProducts
/-- S.V.5(vi). Words of sector labels. -/ def Copies (ι:Type): ℕ → Type | 0 => Unit | n+1 => ι × Copies ι n
/-- S.V.5(vi). Finite sector words. -/ instance copiesFintype (ι:Type) [Fintype ι] (n:ℕ): Fintype (Copies ι n):= by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => letI:= ih; exact inferInstanceAs (Fintype (ι × Copies ι n))
end PartVOccurrenceProducts
namespace PartVInteractionSequence
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
/-- S.V.5(v). Later factors act on the left. -/ def chronological (U:ℕ → Operator ι): ℕ → Operator ι | 0 => 1 | n+1 => U n*chronological U n
end PartVInteractionSequence
namespace PartVResolvedDyson
open ChallengeIV PartVOccurrenceProducts PartVInteractionSequence
variable {ι α:Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
/-- S.V.5(vi). Project after each step along a path. -/ def component (P:ℕ → ProjectionResolution α ι) (U:ℕ → Operator ι): (n:ℕ) → Copies α n → Operator ι
  | 0,_ => 1
  | n+1,q => (P (n+1)).proj q.1*U n*component P U n q.2
/-- S.V.5(vi). Sum over all sector paths to recover the product. -/ theorem reconstruct (P:ℕ → ProjectionResolution α ι) (hP:∀ n,(P n).support=1) (U:ℕ → Operator ι) (n:ℕ) :
    (∑ q:Copies α n,component P U n q)=chronological U n:= by sorry
/-- S.V.5(vi). Density reconstruction retains all cross terms. -/ theorem density_reconstruct (P:ℕ → ProjectionResolution α ι) (hP:∀ n,(P n).support=1) (U:ℕ → Operator ι) (n:ℕ) (R:Operator ι): adjointAction (chronological U n) R=
      ∑ q:Copies α n,∑ r:Copies α n,component P U n q*R*(component P U n r)ᴴ:= by sorry
/-- S.V.5(vi). Event counts include interference between paths. -/ theorem event_count_reconstruct (P:ℕ → ProjectionResolution α ι) (hP:∀ n,(P n).support=1) (U:ℕ → Operator ι) (n:ℕ) (R N E:Operator ι) :
    (E*adjointAction (chronological U n) R*Eᴴ*N).trace= ∑ q:Copies α n,∑ r:Copies α n, (E*component P U n q*R*(component P U n r)ᴴ*Eᴴ*N).trace:= by sorry
end PartVResolvedDyson
namespace PartVInteractionBalance
open ChallengeIV
variable {ι α β:Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
/-- S.V.5(iv). Transition from a to b. -/ def block (P:ProjectionResolution α ι) (Q:ProjectionResolution β ι) (U:Operator ι) (b:β) (a:α): Operator ι:= Q.proj b*U*P.proj a
/-- S.V.5(iv). Weighted sum of projections. -/ def weighted (P:ProjectionResolution α ι) (n:α → ℂ): Operator ι:= ∑ a,n a • P.proj a
/-- S.V.5(iv). Conservation iff weights agree on each nonzero block. -/ theorem conserved_iff_block_selection (P:ProjectionResolution α ι) (Q:ProjectionResolution β ι) (hP:P.support=1) (hQ:Q.support=1) (U:Matrix.unitaryGroup ι ℂ)
    (nMinus:α → ℂ) (nPlus:β → ℂ): adjointAction (U:Operator ι)ᴴ (weighted Q nPlus)=weighted P nMinus ↔
      ∀ b a,(nPlus b-nMinus a) • block P Q (U:Operator ι) b a=0:= by sorry
end PartVInteractionBalance
namespace PartV6CouplingEvaluationCases
variable {ι:Type*} [Fintype ι]
/-- S.IV.4(viii)(h). Trace quotient along H. -/ def coefficient (H B:Operator ι): ℂ:= (H*B).trace/(H*H).trace
/-- S.IV.4(viii)(h). Remainder after subtracting the H component. -/ def residual (H B:Operator ι): Operator ι:= B-coefficient H B • H
/-- S.IV.4(viii)(h). Squared norm of the residual. -/ def residualSquare (H B:Operator ι): ℂ:= ((residual H B)ᴴ*residual H B).trace
/-- S.IV.4(viii)(h). Recover a given factor by trace division. -/ theorem coefficient_of_factorization (H B:Operator ι) (hH:H.IsHermitian) (hn:H≠0) (g:ℂ) (he:B=g • H): coefficient H B=g:= by sorry
/-- S.IV.4(viii)(h). Zero residual iff B is a real multiple of H. -/ theorem real_scalar_factorization_iff (H B:Operator ι) (hH:H.IsHermitian) (hB:B.IsHermitian): (∃ g:ℝ,B=(g:ℂ) • H) ↔ residualSquare H B=0:= by sorry
end PartV6CouplingEvaluationCases
end
namespace PalomarChallenge.WindowExhaustion
/-- S.II.2. Matrix-unit index. -/ abbrev Address (k:ℕ):= FrameIndex k × FrameIndex k
/-- S.II.2. Commutes with inherited transitions. -/ def Preserves (k:ℕ) (M:Superoperator (FrameIndex (k+1))): Prop:= ∀ i j:Address k, M * extendComparison k (T i j) = extendComparison k (T i j) * M
/-- S.II.2, Significance §4. A unitary preserving inherited transitions has a unique unitary window, and conversely. -/ theorem unique_window_iff (k:ℕ) (M:Superoperator (FrameIndex (k+1))): IsMatrixUnitary M ∧ Preserves k M ↔
      ∃! W:WindowOperator, IsMatrixUnitary W ∧ M = liftWindow k W:= by sorry
end PalomarChallenge.WindowExhaustion
namespace PalomarChallenge.AdmissionAudit
open Part8Draft Part9Draft Part10Draft GaugeStatements
/-- S.I.1. Fixed windows and geometry for all admissible chains. -/ def OnEveryChain (V:ParentDirections) (g:EventRepresentation) (R:ℝ): Prop:= (∀ k j L η, leafScalar g k j L η = R) ∧ (∀ k j, intrinsicSource V k j 0 0 = -R / 2) ∧
  (∀ (I:Type) [Infinite I] (S:ℕ → FiniteSupport I) (r:∀ k, SupportAdvance (S k)), (S 0).space = initialSupport I →
    (∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction) → RealizesStartingRules I S r V g ∧ Matched.AllRecordUnitaries I S) ∧
  CanonicalDefectDecomposition V ∧ (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧ ∀ s:Fin 4, s ≠ 0 → ∃ M:Matched.MarkedComparison V s,
    Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M
/-- S.I.1, README on support choice. One family works on all admissible chains exactly for 0 < R ≤ 4. -/ theorem sharp_range_on_every_chain (R:ℝ): (0 < R ∧ ∃ V g, OnEveryChain V g R) ↔ R ∈ Set.Ioc (0:ℝ) 4:= by sorry
end PalomarChallenge.AdmissionAudit
namespace PalomarChallenge.Part9Draft
open Part8Draft
open scoped Matrix
/-- Solution/WindowRigidity.lean. Active type count for positive R. -/ theorem Necessity.active_type_card (V:ParentDirections) (hV:UnitaryDirections V) (g:EventRepresentation)
    (hg:RealizesGeometry V g) (hf:FieldIdentity V g) (k:ℕ) (j:Word k) (R:ℝ) (hp:0 < R) (hr:leafScalar g k j 0 () = R) :
    Fintype.card (TypeAt V k j) = if R = 4 then 10 else 12:= by sorry
/-- Matrix unit in the Pauli basis. -/ noncomputable def MeasurementRecovery.pauliUnit (i j:Fin 4): WindowOperator:= ((windowLeft i)ᴴ * pauliLine i)ᴴ * ((windowLeft j)ᴴ * pauliLine j)
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Examples
open Part8Draft Part9Draft Part9Draft.MeasurementRecovery GaugeStatements
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
/-- Parent window on the positive phase arc. -/ def arcWindow (a b:ℝ): ParentDirections:= fun _ _ => pauliLine 0 + pauliUnit 1 2 + ((a:ℂ) + b * Complex.I) • pauliUnit 2 1 + pauliLine 3
/-- Squared response in sector c. -/ def response (V:ParentDirections) (k:ℕ) (j:Word k) (c:TypeAt V k j):= (hsLength (act c.val (act (windowDefect V k j 1 2) (pauliUnit 0 3))))^2
/-- Solution/SectorIdentity.lean. The squared responses sum to R²/4. -/ theorem source_sector_identity (a b:ℝ) (ha:0 < a) (hb:0 < b) (h:a^2+b^2=1) :
  let V:= arcWindow a b
  ∃ g, RealizesGeometry V g ∧ FieldIdentity V g ∧ DeterminesEvents V g ∧ ∀ k j L (η:Word L),
    let s:= ∑ c:TypeAt V k j, response V k j c
    (intrinsicSource V k j 0 0)^2 = s ∧ s = (leafScalar g k j L η)^2/4 ∧ 0 < s:= by sorry
/-- Solution/SectorIdentity.lean. One sector responds to this excitation. -/ theorem unique_contributor (a b:ℝ) (ha:0 < a) (hb:0 < b) (h:a^2+b^2=1) (k:ℕ) (j:Word k) :
  ∃! c:TypeAt (arcWindow a b) k j, 0 < response (arcWindow a b) k j c:= by sorry
/-- S.V.5(vi). Central projection preserves the product of one parent's plaquette actions on its range. -/ theorem actual_type_dyson (V:ParentDirections) (k:ℕ) (j:Word k) (P:SourceOperator)
    (h:IsCentralProjection (typeAlgebra V k j) P) (ps:List {q:Fin 4 × Fin 4 // q.1 < q.2}) :
  let U:= ps.map fun q => barred (windowPlaquette V k j q.val.1 q.val.2)
  (U.map fun A => 1 + P*(A-1)*P).prod * P = U.prod * P:= by sorry
/-- S.V.3(v). Partner trace at the origin with arrival weight. -/ theorem partner_at_origin (L m:ℕ) (x:EventQuery L) (R U A:Operator (Word L × Copies SourceIndex m)) :
  let P:= Part9Draft.recordLift L m (eventProjection L x {0})
  (P * adjointAction U R * P * A).trace = (R * adjointAction Uᴴ (P * A * P)).trace:= by sorry
/-- S.V.3(i). Transport preserves sector orthogonality. -/ theorem sector_transport (V:ParentDirections) (hV:UnitaryDirections V) (h:ℕ) (ℓ:Word h) (k:ℕ) (j:Word k) :
  let U:= barred (rootPath V k j * (rootPath V h ℓ)ᴴ)
  IsMatrixUnitary U ∧ ∀ c d:TypeAt V h ℓ, c ≠ d → adjointAction U c.val * adjointAction U d.val = 0:= by sorry
/-- S.IV.3(vi). Mass ratio for a positive reference level. -/ theorem spectral_mass_ratio (V:ParentDirections) (k:ℕ) (j:Word k) (c:TypeAt V k j) (i t:Fin 3) :
  let levels:= Part10Draft.spectralLevels V k j c
  0 < levels t → Real.sqrt (levels i) / Real.sqrt (levels t) = Real.sqrt (levels i / levels t):= by sorry
end
end PalomarChallenge.Examples
