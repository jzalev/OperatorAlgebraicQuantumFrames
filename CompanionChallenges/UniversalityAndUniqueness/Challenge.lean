module
import all Lean.Meta.Match.Match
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
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix BigOperators ComplexOrder InnerProductSpace Kronecker
/-!
# Universality and uniqueness of algebraic constructions for unified models arising from quantum-state transitions
Jason Zalev · December 2026
Start with representation_chain for arbitrary histories. For a specified four-output recording,
recording_uniqueness asks exactly when a single parameter table gives the common coupled image.
The README states the two questions and the scope of the comparison with other laws.
The definitions are included here so that only Lean and Mathlib are needed to read the statement.
The remaining obligations supply the identities used by these definitions. In particular
matrixRecord_apply prescribes matrixRecord on every input. See Solution/PriorResults.lean for
the earlier results used from PALOMAR-2026-12-23-000035 and its source revision.
The cache resets affect only generated proof and pattern-match names at source
module boundaries, so separately compiled definitions retain the same auxiliary names.
-/
local macro "reset_aux_lemma_cache" : command => `(run_cmd Lean.modifyEnv fun e => Lean.Meta.auxLemmasExt.setState e {})
namespace BoundaryV2
/-! ## Operators and frame updates -/
/-- Square complex matrices -/ abbrev Operator (ι: Type*) := Matrix ι ι ℂ
/-- Matrices on operator space -/ abbrev Superoperator (ι: Type*) := Matrix (ι × ι) (ι × ι) ℂ
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Entries indexed by pairs -/ def vec (X: Operator ι) (α: ι × ι) : ℂ := X α.1 α.2
/-- Left and right multiplication -/ def twoSided (A B: Operator ι) : Superoperator ι := A ⊗ₖ Bᵀ
/-- Left multiplication -/ def leftAction (V: Operator ι) : Superoperator ι := twoSided V 1
/-- Outer product of vectors -/ def rawOuter (A B: Operator ι) : Superoperator ι := Matrix.vecMulVec (vec A) (star (vec B))
/-- Equal compressions -/ def compatible {R: Type*} [Ring R] (P U U' : R) : Prop := P * (U' - U) * P = 0
end BoundaryV2
namespace BoundaryV2
/-- Square-summable vectors -/ abbrev positionHilbert (ι: Type*) := lp (fun _: ι => ℂ) 2
section UniformSupport
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
attribute [-instance] instCommCStarAlgebraComplex in
/-- Isometry on each column -/ def columnAction {ι H: Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (V: ι → H ≃ₗᵢ[ℂ] H) : lp (fun _: ι => H) 2 ≃ₗᵢ[ℂ] lp (fun _: ι => H) 2 := by
  let onColumns (W: ι → H ≃ₗᵢ[ℂ] H) (X: lp (fun _: ι => H) 2) : lp (fun _: ι => H) 2 := ⟨fun j => W j (X j), by
      apply (memℓp_gen_iff (by norm_num: 0 < (2: ENNReal).toReal)).2
      simpa only [LinearIsometryEquiv.norm_map] using (memℓp_gen_iff (by norm_num: 0 < (2: ENNReal).toReal)).1 (lp.memℓp X)⟩
  exact {
    toFun := onColumns V
    invFun := onColumns (fun j => (V j).symm)
    left_inv := fun X => by apply Subtype.ext; funext j; exact (V j).symm_apply_apply _
    right_inv := fun X => by apply Subtype.ext; funext j; exact (V j).apply_symm_apply _
    map_add' := fun X Y => by apply Subtype.ext; funext j; exact map_add (V j) _ _
    map_smul' := fun a X => by apply Subtype.ext; funext j; exact map_smul (V j) _ _
    norm_map' := fun X => by
      change ‖onColumns V X‖ = ‖X‖
      rw [lp.norm_eq_tsum_rpow (by norm_num),lp.norm_eq_tsum_rpow (by norm_num) X]
      change (∑' j, ‖V j (X j)‖ ^ (2: ENNReal).toReal) ^ (1 / (2: ENNReal).toReal) = _
      simp only [LinearIsometryEquiv.norm_map]
  }
end UniformSupport
end BoundaryV2
namespace ChallengeIV
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder Pointwise
variable {L R : Type*}
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
/-- Two-sided unitary action -/ def rectangularAction (G_L: Matrix.unitaryGroup L ℂ) (G_R: Matrix.unitaryGroup R ℂ) (X: Matrix L R ℂ) : Matrix L R ℂ := (G_L: Matrix L L ℂ) * X * (G_R: Matrix R R ℂ)ᴴ
/-- Identity acts trivially -/ theorem rectangularAction_one (X: Matrix L R ℂ) : rectangularAction (1: Matrix.unitaryGroup L ℂ) (1: Matrix.unitaryGroup R ℂ) X = X := by sorry
/-- Products act by composition -/ theorem rectangularAction_mul (G_L H_L: Matrix.unitaryGroup L ℂ) (G_R H_R: Matrix.unitaryGroup R ℂ) (X: Matrix L R ℂ) : rectangularAction (G_L * H_L) (G_R * H_R) X = rectangularAction G_L G_R (rectangularAction H_L H_R X) := by sorry
end ChallengeIV
namespace ChallengeIV
open BoundaryV2
open scoped Matrix ComplexOrder Pointwise
/-- Forget determinant one -/ def specialUnitaryInclusion (n: Type*) [Fintype n] [DecidableEq n] : Matrix.specialUnitaryGroup n ℂ →* Matrix.unitaryGroup n ℂ := { toFun A := ⟨A.1, A.property.1⟩, map_one' := rfl, map_mul' _ _ := rfl }
/-- Scalar unitaries -/ def scalarUnitaryMatrix (n: Type*) [Fintype n] [DecidableEq n] : unitary ℂ →* Matrix.unitaryGroup n ℂ := {
    toFun z := ⟨(z: ℂ) • (1: Matrix n n ℂ), by rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_mem_unitary]; rw [Pi.mem_unitary_iff]; intro i; exact z.property⟩, map_one' := (by apply Subtype.ext; simp),
    map_mul' z w := (by apply Subtype.ext; ext i j; by_cases hij: i = j <;> simp [hij, mul_comm]) }
/-- Cover of the 3 by 2 action -/ abbrev Rank32CoverGroup := (Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ) × unitary ℂ
/-- Phase-weighted cover map -/ def rank32CoverPair: Rank32CoverGroup →* (Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ) where
  toFun g := (scalarUnitaryMatrix (Fin 3) g.2 * specialUnitaryInclusion (Fin 3) g.1.1, specialUnitaryInclusion (Fin 2) g.1.2)
  map_one' := by simp
  map_mul' g h := by
    apply Prod.ext
    · apply Subtype.ext
      simp only [Submonoid.coe_mul]
      change (((g.2: ℂ) * (h.2: ℂ)) • (1: Matrix (Fin 3) (Fin 3) ℂ)) * ((g.1.1: Matrix (Fin 3) (Fin 3) ℂ) * (h.1.1: Matrix (Fin 3) (Fin 3) ℂ)) = (((g.2: ℂ) • (1: Matrix (Fin 3) (Fin 3) ℂ)) * (g.1.1: Matrix (Fin 3) (Fin 3) ℂ)) * (((h.2: ℂ) • (1: Matrix (Fin 3) (Fin 3) ℂ)) * (h.1.1: Matrix (Fin 3) (Fin 3) ℂ))
      simp only [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, mul_smul]
      rw [smul_smul, smul_smul, mul_comm (g.2: ℂ) (h.2: ℂ)]
    · rfl
end ChallengeIV
namespace PalomarChallenge.ResponseHistory
universe u v w w'
variable {I : Type u} {O : Type v} {S : Type w} {T : Type w'}
/-! ## Continuation responses -/
/-- Readout and input update -/ structure Machine (I: Type u) (O: Type v) (S: Type w) where
  read: S → O
  step: S → I → S
/-- Responses after a prefix -/ def remaining (f: List I → O) (j: List I) : List I → O := fun η => f (j ++ η)
/-- Reachable response functions -/ def State (f: List I → O) := {g: List I → O // ∃ j, remaining f j = g}
/-- Response at a word -/ def point (f: List I → O) (j: List I) : State f := ⟨remaining f j, j, rfl⟩
/-- Update by prefixing input -/ def canonical (f: List I → O) : Machine I O (State f) := { read s := s.val [], step s μ := ⟨fun η => s.val (μ :: η), by rcases s with ⟨_, j, rfl⟩; exact ⟨j ++ [μ], by funext η; simp [remaining]⟩⟩ }
namespace Machine
variable (M : Machine I O S)
/-- Iterated update -/ def reach (s: S) : List I → S | [] => s | μ :: η => reach (M.step s μ) η
/-- Readout after a word -/ def answer (s: S) (η: List I) := M.read (M.reach s η)
/-- Equal future answers -/ def Same (s t: S) : Prop := M.answer s = M.answer t
end Machine
namespace Machine
variable (M : Machine I O S) (N : Machine I O T)
/-- Every state is reached -/ def Reachable (r: S) : Prop := ∀ s, ∃ j, M.reach r j = s
/-- Answers separate states -/ def Separated: Prop := ∀ s t, M.Same s t → s = t
/-- Rooted update isomorphism -/ def Relabels (r: S) (q: T) (e: S ≃ T) : Prop := e r = q ∧ (∀ s, N.read (e s) = M.read s) ∧ (∀ s μ, e (M.step s μ) = N.step (e s) μ)
end Machine
end PalomarChallenge.ResponseHistory
namespace BoundaryV2
/-- Four real coordinates -/ abbrev EventPoint := Fin 4 → ℝ
section EventObservables
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Region indicator -/ noncomputable def eventIndicator (M: Set EventPoint) (p: EventPoint) : ℂ := by
  classical
  exact if p ∈ M then 1 else 0
/-- Projection onto a region -/ noncomputable def eventProjector (x: ι → EventPoint) (M: Set EventPoint) : Matrix ι ι ℂ := Matrix.diagonal fun i => eventIndicator M (x i)
end EventObservables
end BoundaryV2
namespace BoundaryV2
/-- Ordered pair of labels -/ abbrev SwapTableCell := Fin 4 × Fin 4
/-- Phase exponents -/ def swapPhaseAddress (a: Fin 4) (p: Fin 2) : ℤ := (![![0, -1], ![-1, 0], ![1, 0], ![0, 1]] : Fin 4 → Fin 2 → ℤ) a p
/-- Relative exponents -/ def swapPhaseDifference (a: SwapTableCell) (p: Fin 2) : ℤ := swapPhaseAddress a.1 p - swapPhaseAddress a.2 p
/-- Squared phase differences -/ def swapPhaseCellWeight (z: unitary ℂ) (a: SwapTableCell) : ℝ := ∑ p: Fin 2, Complex.normSq ((↑((z ^ (2: ℕ)) ^ swapPhaseDifference a p) : ℂ) - 1)
open scoped Matrix ComplexOrder Pointwise
reset_aux_lemma_cache
/-- Scalar unitaries -/ def scalarUnitaryMatrix (n: Type*) [Fintype n] [DecidableEq n] : unitary ℂ →* Matrix.unitaryGroup n ℂ := {
    toFun z := ⟨(z: ℂ) • (1: Matrix n n ℂ), by rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_mem_unitary]; rw [Pi.mem_unitary_iff]; intro i; exact z.property⟩, map_one' := (by apply Subtype.ext; simp),
    map_mul' z w := (by apply Subtype.ext; ext i j; by_cases hij: i = j <;> simp [hij, mul_comm]) }
section Pauli
reset_aux_lemma_cache
/-- Pauli basis -/ def pauli: Fin 4 → Matrix (Fin 2) (Fin 2) ℂ := ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]
end Pauli
/-- Pauli line projector -/ def pauliLine (μ: Fin 4) : Superoperator (Fin 2) := (2:ℂ)⁻¹ • rawOuter (pauli μ) (pauli μ)
/-- Binary indices -/ def FrameIndex: ℕ → Type | 0 => Unit | k+1 => FrameIndex k × Fin 2
/-- Four-letter histories -/ def Word: ℕ → Type | 0 => Unit | k+1 => Word k × Fin 4
/-- Finite binary indices -/ instance frameFintype: (k: ℕ) → Fintype (FrameIndex k) | 0 => inferInstanceAs (Fintype Unit) | k+1 => letI := frameFintype k; inferInstanceAs (Fintype (FrameIndex k × Fin 2))
/-- Binary index equality -/ instance frameDecidable: (k: ℕ) → DecidableEq (FrameIndex k) | 0 => inferInstanceAs (DecidableEq Unit) | k+1 => letI := frameDecidable k; inferInstanceAs (DecidableEq (FrameIndex k × Fin 2))
open scoped Matrix BigOperators Kronecker TensorProduct
section TensorFactorCommutant
variable {ι ω : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
/-- Extract a tensor block -/ def tensorFactor (base: ι) (M: Operator (ι × ω)) : Operator ω := fun r s => M (base,r) (base,s)
end TensorFactorCommutant
end BoundaryV2
namespace BoundaryV2
/-- Four by four matrices -/ abbrev BoundaryMatrix := Operator (Fin 4)
section PrefixHistory
run_cmd Lean.modifyEnv fun e => Lean.Meta.Match.matcherExt.setState e {}
/-- All-zero index -/ def origin: (k: ℕ) → FrameIndex k | 0 => () | k+1 => (origin k,0)
end PrefixHistory
/-- Boundary matrix unit -/ def boundaryMatrixUnit (i j: Fin 4) : BoundaryMatrix := Matrix.single i j 1
/-- Two by two operator action -/ abbrev WindowOperator := Superoperator (Fin 2)
/-- Left Pauli action -/ def windowBranch (μ: Fin 4) : WindowOperator := leftAction (pauli μ)
section MatrixAlgebra
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Two adjoint identities -/ def IsMatrixUnitary (U: Matrix ι ι ℂ) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1
/-- Identity is unitary -/ theorem isMatrixUnitary_one: IsMatrixUnitary (1: Matrix ι ι ℂ) := by sorry
/-- Adjoint is unitary -/ theorem isMatrixUnitary_adjoint {U: Matrix ι ι ℂ} (hU: IsMatrixUnitary U) : IsMatrixUnitary Uᴴ := by sorry
/-- Conjugation by U -/ def adjointAction (U X: Matrix ι ι ℂ) : Matrix ι ι ℂ := U * X * Uᴴ
end MatrixAlgebra
section TensorPrefix
variable {ι ω : Type*}
variable [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω]
/-- Act on new factor -/ def boundaryPrefix (V: Matrix ω ω ℂ) : Matrix (ι × ω) (ι × ω) ℂ := (1: Matrix ι ι ℂ) ⊗ₖ V
/-- Act on old factor -/ def inheritedOperator (parent: Matrix ι ι ℂ) : Matrix (ι × ω) (ι × ω) ℂ := parent ⊗ₖ (1: Matrix ω ω ℂ)
/-- Extended branch action -/ def extendedBranch (K: Matrix ω ω ℂ) (parent: Matrix ι ι ℂ) : Matrix (ι × ω) (ι × ω) ℂ := boundaryPrefix K * inheritedOperator parent
/-- Window update -/ def recursiveChild (V K: Matrix ω ω ℂ) (parent: Matrix ι ι ℂ) : Matrix (ι × ω) (ι × ω) ℂ := boundaryPrefix V * extendedBranch K parent
end TensorPrefix
/-- Pair of binary labels -/ abbrev WindowIndex := Fin 2 × Fin 2
/-- Separate new indices -/ def operatorStepIndexEquiv (k: ℕ) : (FrameIndex (k+1) × FrameIndex (k+1)) ≃ ((FrameIndex k × FrameIndex k) × WindowIndex) := {
    toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2)), invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2)), left_inv p := (by rcases p with ⟨⟨i,a⟩,⟨j,b⟩⟩; rfl),
    right_inv p := (by rcases p with ⟨⟨i,j⟩,⟨a,b⟩⟩; rfl) }
/-- Tensor basis coordinates -/ def tensorCoordinates (k: ℕ) : Superoperator (FrameIndex (k+1)) ≃⋆ₐ[ℂ] Matrix ((FrameIndex k × FrameIndex k) × WindowIndex) ((FrameIndex k × FrameIndex k) × WindowIndex) ℂ := Matrix.reindexStarAlgEquiv ℂ ℂ (operatorStepIndexEquiv k)
/-- Trivial action on old factor -/ def UniformOnInheritedFactor {ι ω: Type*} [Fintype ι] [DecidableEq ι] [Fintype ω] [DecidableEq ω] (R: Matrix (ι × ω) (ι × ω) ℂ) : Prop := ∀ A: Matrix ι ι ℂ, R * (A ⊗ₖ (1: Matrix ω ω ℂ)) = (A ⊗ₖ 1) * R
/-- Frames over words -/ abbrev FrameFamily := (k: ℕ) → Word k → Superoperator (FrameIndex k)
/-- Apply frame alignment -/ def gaugeAlignedFrame (F: FrameFamily) : (k: ℕ) → Word k → WindowOperator → Superoperator (FrameIndex k) | 0, w, _ => F 0 w | k+1, w, Uwin => (tensorCoordinates k).symm (boundaryPrefix (ι := FrameIndex k × FrameIndex k) Uwinᴴ * tensorCoordinates k (F (k+1) w))
/-- Relative aligned action -/ def relativeWithParentAlignment (F: FrameFamily) (k: ℕ) (w: Word k) (μ: Fin 4) (parentUwin: WindowOperator) : Matrix ((FrameIndex k × FrameIndex k) × WindowIndex) ((FrameIndex k × FrameIndex k) × WindowIndex) ℂ := tensorCoordinates k (F (k+1) (w,μ)) * (extendedBranch (windowBranch μ) (gaugeAlignedFrame F k w parentUwin))ᴴ
/-- Recursive alignment -/ def frameWindowAlignment (F: FrameFamily) : (k: ℕ) → Word k → WindowOperator | 0, _ => 1 | k+1, (w,μ) => tensorFactor (origin k, origin k) (relativeWithParentAlignment F k w μ (frameWindowAlignment F k w))
/-- Boundary comparison -/ def actualBoundaryRelative (F: FrameFamily) (k: ℕ) (w: Word k) (μ: Fin 4) := relativeWithParentAlignment F k w μ (frameWindowAlignment F k w)
/-- Ensemble closure -/ def ClosedEnsembleFrameFamily (F: FrameFamily) : Prop := (∀ k w, IsMatrixUnitary (F k w)) ∧ ∀ k w μ, UniformOnInheritedFactor (actualBoundaryRelative F k w μ)
/-- Unitary window per word -/ structure WindowUnitaryFamily where
  value: (k: ℕ) → Word k → WindowOperator
  unitary: ∀ k w, IsMatrixUnitary (value k w)
/-- Induced child window -/ def derivedChildWindow (W: WindowUnitaryFamily) (k: ℕ) (w: Word k) (μ: Fin 4) : WindowOperator := windowBranch μ * W.value k w * (windowBranch μ)ᴴ
/-- Prescribed alignment -/ def alignByPrescribedWindow (W: WindowUnitaryFamily) : (k: ℕ) → Word k → Superoperator (FrameIndex k) → Superoperator (FrameIndex k) | 0, _, F => F | k+1, (w,μ), F => (tensorCoordinates k).symm (boundaryPrefix (derivedChildWindow W k w μ)ᴴ * tensorCoordinates k F)
/-- Recursively aligned frames -/ def stationaryRefinementFrames (W: WindowUnitaryFamily) : FrameFamily | 0, _ => 1 | k+1, (w,μ) => (tensorCoordinates k).symm (recursiveChild (derivedChildWindow W k w μ) (windowBranch μ) (alignByPrescribedWindow W k w (stationaryRefinementFrames W k w)))
end BoundaryV2
namespace ChallengeIV
open BoundaryV2
reset_aux_lemma_cache
/-- Four by four matrices -/ abbrev M4 := Operator (Fin 4)
/-- Flatten index pairs -/ def windowIndexEquiv: WindowIndex ≃ Fin 4 := { toFun p := ![![0, 1], ![2, 3]] p.1 p.2, invFun i := ![(0, 0), (0, 1), (1, 0), (1, 1)] i, left_inv := (by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl), right_inv := (by intro i; fin_cases i <;> rfl) }
/-- Reindex window matrices -/ def windowToBoundary: WindowOperator ≃ₐ[ℂ] M4 := Matrix.reindexAlgEquiv ℂ ℂ windowIndexEquiv
/-- Vectorized Pauli columns -/ def windowPauliColumns: M4 := fun a μ => vec (pauli μ) (windowIndexEquiv.symm a)
/-- Inverse root two -/ def windowPauliScale: ℂ := (↑(Real.sqrt (2: ℝ)) : ℂ)⁻¹
/-- Normalized Pauli basis -/ def windowPauliFrame: M4 := windowPauliScale • windowPauliColumns
/-- Change to Pauli basis -/ def boundaryInPauliCoordinates (X: M4) : M4 := adjointAction windowPauliFrameᴴ X
open BoundaryV2
/-- Window labels -/ abbrev Index := WindowIndex
/-- Window matrices -/ abbrev M := WindowOperator
/-- Window unitaries -/ abbrev U4 := Matrix.unitaryGroup Index ℂ
end ChallengeIV
namespace BoundaryV2
section Ensemble
reset_aux_lemma_cache
/-- Hilbert-Schmidt columns -/ abbrev HSColumns (ι: Type*) := lp (fun _: ι => positionHilbert ι) 2
/-- Outer product columns -/ def outerColumns {ι: Type*} (x y: positionHilbert ι) : HSColumns ι :=
  ⟨fun j => star (y j) • x, by
    apply ((lp.memℓp y).norm.const_mul ‖x‖).mono
    intro j
    simp [norm_smul, mul_comm]⟩
/-- Closed supported span -/ def supportedColumns {ι: Type*} (S: Submodule ℂ (positionHilbert ι)) :
    Submodule ℂ (HSColumns ι) :=
  (Submodule.span ℂ {X | ∃ x ∈ S, ∃ y ∈ S, X = outerColumns x y}).topologicalClosure
instance {ι: Type*} (S: Submodule ℂ (positionHilbert ι)) : CompleteSpace (supportedColumns S) := Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
/-- Same compression -/ abbrev CompatibleCompletion {ι: Type*} (S: Submodule ℂ (positionHilbert ι)) (U: HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι) := {U' : HSColumns ι ≃ₗᵢ[ℂ] HSColumns ι // compatible (supportedColumns S).starProjection U.toContinuousLinearEquiv.toContinuousLinearMap U'.toContinuousLinearEquiv.toContinuousLinearMap}
/-- Column update -/ def ensembleAction {ι s: Type*} (V: s → positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι) := columnAction (fun copy => columnAction (fun _: ι => V copy))
end Ensemble
/-- Euclidean unitary action -/ noncomputable def euclideanMatrixUnitaryDirection {ι: Type*} [Fintype ι] [DecidableEq ι] (V: Matrix ι ι ℂ) (hV: IsMatrixUnitary V) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι := Unitary.linearIsometryEquiv ⟨(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) V, by
      rw [Unitary.mem_iff]
      constructor
      · rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hV.1, map_one]
      · rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, hV.2, map_one]⟩
/-- Finite coordinates -/ noncomputable def finitePositionCoordinates (ι: Type*) [Fintype ι] : positionHilbert ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι := lpPiLpₗᵢ (fun _: ι => ℂ) ℂ
/-- Unitary action on vectors -/ noncomputable def matrixUnitaryDirection {ι: Type*} [Fintype ι] [DecidableEq ι] (V: Matrix ι ι ℂ) (hV: IsMatrixUnitary V) : positionHilbert ι ≃ₗᵢ[ℂ] positionHilbert ι := (finitePositionCoordinates ι).trans ((euclideanMatrixUnitaryDirection V hV).trans (finitePositionCoordinates ι).symm)
reset_aux_lemma_cache
/-- Flatten index pairs -/ def windowIndexEquiv: WindowIndex ≃ Fin 4 := { toFun p := ![![0, 1], ![2, 3]] p.1 p.2, invFun i := ![(0, 0), (0, 1), (1, 0), (1, 1)] i, left_inv := (by rintro ⟨i, j⟩; fin_cases i <;> fin_cases j <;> rfl), right_inv := (by intro i; fin_cases i <;> rfl) }
end BoundaryV2
namespace PartVCarrierHistory
open BoundaryV2
variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
/-- Act on carrier alone -/ def liftCarrier (U: Operator κ) : Operator (σ × κ) := (1: Operator σ) ⊗ₖ U
/-- Carrier lift is unitary -/ theorem liftCarrier_unitary (U: Matrix.unitaryGroup κ ℂ) : IsMatrixUnitary (liftCarrier (σ:=σ) (U:Operator κ)) := by sorry
/-- Origin projector -/ def zeroEvent (x: σ → EventPoint) : Operator (σ × κ) := eventProjector (fun p: σ × κ => x p.1) {0}
end PartVCarrierHistory
namespace WindowPauliDilation
open ChallengeIV BoundaryV2
/-- Pauli row of the window -/ def effect (V: U4) (a: Fin 4) : WindowOperator := pauliLine a * (V: M)
end WindowPauliDilation
namespace BoundaryV2
reset_aux_lemma_cache
/-- Pauli columns -/ def windowPauliColumns: BoundaryMatrix := fun a μ => vec (pauli μ) (windowIndexEquiv.symm a)
/-- Inverse root two -/ def windowPauliScale: ℂ := (↑(Real.sqrt (2: ℝ)) : ℂ)⁻¹
/-- Normalized Pauli basis -/ def windowPauliFrame: BoundaryMatrix := windowPauliScale • windowPauliColumns
/-- Pauli basis is unitary -/ theorem windowPauliFrame_unitary: IsMatrixUnitary windowPauliFrame := by sorry
end BoundaryV2
namespace PartVPropagation
open BoundaryV2 ChallengeIV WindowPauliDilation
/-- Parent unitary -/ def parent (W: WindowUnitaryFamily) (k: ℕ) (j: Word k) : U4 := ⟨W.value k j,W.unitary k j⟩
/-- Branch update -/ def branchStep (V: U4) (μ: Fin 4) : M := (windowBranch μ)ᴴ * effect V μ
end PartVPropagation
namespace BoundaryV2
variable {ι : Type*} [Fintype ι]
/-- Phased exchange matrix -/ def spatialSwapInPauli (z: unitary ℂ) : BoundaryMatrix := !![1, 0, 0, 0; 0, 0, 1, 0; 0, (z: ℂ), 0, 0; 0, 0, 0, 1]
/-- Exchange in window basis -/ def spatialSwapParent (z: unitary ℂ) : BoundaryMatrix := adjointAction windowPauliFrame (spatialSwapInPauli z)
end BoundaryV2
namespace PartV3ClosedEntanglement
open BoundaryV2 ChallengeIV PartVPropagation
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
reset_aux_lemma_cache
/-- Parent in Pauli basis -/ def pauliDirection (V: U4) : M4 := boundaryInPauliCoordinates (windowToBoundary (V:M))
/-- Branch in Pauli basis -/ def pauliBranch (V: U4) (μ: Fin 4) : M4 := boundaryInPauliCoordinates (windowToBoundary (branchStep V μ))
/-- Rotate to parent frame -/ def aligned (V: U4) (X: Operator (Fin 4 × κ)) : Operator (Fin 4 × κ) := adjointAction (pauliDirection V ⊗ₖ (1:Operator κ)) X
/-- Carrier block -/ def block (X: Operator (Fin 4 × κ)) (μ ν: Fin 4) : Operator κ := X.submatrix (fun a => (μ,a)) (fun b => (ν,b))
/-- Stacked branch maps -/ def column (V: U4) : Matrix (Fin 4 × (Fin 4 × κ)) (Fin 4 × κ) ℂ := fun p q => (pauliBranch V p.1 ⊗ₖ (1:Operator κ)) p.2 q
/-- Full output density -/ def complete (V: U4) (X: Operator (Fin 4 × κ)) : Operator (Fin 4 × (Fin 4 × κ)) := column V * X * (column V)ᴴ
/-- Insert temporal label -/ def insertTemporal: Matrix (Fin 4 × κ) κ ℂ := fun p a => if p=(0,a) then 1 else 0
end PartV3ClosedEntanglement
namespace PartVCarrierDilationMatch
open BoundaryV2 ChallengeIV PartV3ClosedEntanglement
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Block-controlled operator -/ def control (U: Fin 4 → Operator κ) : Operator (Fin 4 × κ) := fun p q => if p.1=q.1 then U p.1 p.2 q.2 else 0
/-- Incoming frame comparison -/ def incomingComparison (V: U4) (U: Fin 4 → Operator κ) : Operator (Fin 4 × κ) := (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ*control U* (pauliDirection V ⊗ₖ (1:Operator κ))
end PartVCarrierDilationMatch
namespace PartVForcedIncomingRestriction
open BoundaryV2 ChallengeIV PartV3ClosedEntanglement
open PartVCarrierDilationMatch
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Receiving inclusion -/ def receivingMap: Matrix (Fin 4 × (Fin 4 × κ)) (Fin 4 × κ) ℂ := (1:Operator (Fin 4)) ⊗ₖ insertTemporal
/-- Embedded output -/ def receivingOutput (S: Operator (Fin 4 × κ)) : Operator (Fin 4 × (Fin 4 × κ)) := receivingMap*S*receivingMapᴴ
end PartVForcedIncomingRestriction
namespace PalomarChallenge
reset_aux_lemma_cache
/-! ## Definitions of the original construction -/
/-- Square-summable vectors -/ abbrev positionHilbert (I: Type) := lp (fun _: I => ℂ) 2
/-- Hilbert-Schmidt columns -/ abbrev HSColumns (I: Type) := lp (fun _: I => positionHilbert I) 2
/-- Coordinate basis -/ def discreteBasis (I: Type) : HilbertBasis I ℂ (positionHilbert I) := ⟨LinearIsometryEquiv.refl ℂ _⟩
/-- Initial label -/ def initialIndex (I: Type) [Infinite I] : I := Classical.choice inferInstance
/-- Initial basis vector -/ def initialVector (I: Type) [Infinite I] : positionHilbert I := discreteBasis I (initialIndex I)
/-- Initial line -/ def initialSupport (I: Type) [Infinite I] : Submodule ℂ (positionHilbert I) := ℂ ∙ initialVector I
/-- Outer product columns -/ def outerColumns {I: Type} (x y: positionHilbert I) : HSColumns I :=
  ⟨fun j => star (y j) • x, by apply ((lp.memℓp y).norm.const_mul ‖x‖).mono; intro j; simp [norm_smul, mul_comm]⟩
/-- Closed supported span -/ def supportedColumns {I: Type} (S: Submodule ℂ (positionHilbert I)) : Submodule ℂ (HSColumns I) :=
  (Submodule.span ℂ {X | ∃ x ∈ S, ∃ y ∈ S, X = outerColumns x y}).topologicalClosure
instance {ι: Type} (S: Submodule ℂ (positionHilbert ι)) : CompleteSpace (supportedColumns S) := Submodule.isClosed_topologicalClosure _ |>.completeSpace_coe
/-- Support projection -/ def compression {I: Type} (S: Submodule ℂ (positionHilbert I)) := (supportedColumns S).starProjection
/-- Equal compressions -/ def compatible {I: Type} (S: Submodule ℂ (positionHilbert I)) (U V: HSColumns I ≃ₗᵢ[ℂ] HSColumns I) : Prop := compression S * V.toContinuousLinearEquiv.toContinuousLinearMap * compression S = compression S * U.toContinuousLinearEquiv.toContinuousLinearMap * compression S
/-- Compatible completions -/ def completionEnsemble {I: Type} (S: Submodule ℂ (positionHilbert I)) (U: HSColumns I ≃ₗᵢ[ℂ] HSColumns I) := {V | compatible S U V}
section Ambient
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
/-- Span with image -/ def forwardSupport (S: Submodule ℂ H) (V: H ≃ₗᵢ[ℂ] H) : Submodule ℂ H := S ⊔ S.map (V: H →ₗ[ℂ] H)
/-- New orthogonal component -/ def innovation (S: Submodule ℂ H) [FiniteDimensional ℂ S] (V: H ≃ₗᵢ[ℂ] H) : S →L[ℂ] H := ((1 - S.starProjection).comp V.toContinuousLinearEquiv.toContinuousLinearMap).comp S.subtypeL
/-- Intertwining advance -/ structure RealizedAdvance (S: Submodule ℂ H) [FiniteDimensional ℂ S] where
  direction: H ≃ₗᵢ[ℂ] H
  inherit: (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H)
  onSupport: ∀ A, (inherit A).comp S.subtypeL = S.subtypeL.comp A
  transport: ∀ A, direction.toContinuousLinearEquiv.toContinuousLinearMap.comp (inherit A) = (inherit A).comp direction.toContinuousLinearEquiv.toContinuousLinearMap
  advancing: innovation S direction ≠ 0
end Ambient
/-- Finite position support -/ structure FiniteSupport (I: Type) where
  space: Submodule ℂ (positionHilbert I)
  finite: FiniteDimensional ℂ space
attribute [instance] FiniteSupport.finite
/-- Advance on finite support -/ abbrev SupportAdvance {I: Type} (S: FiniteSupport I) := RealizedAdvance S.space
/-- Complex matrices -/ abbrev Operator (ι: Type) := Matrix ι ι ℂ
/-- Operator actions -/ abbrev Superoperator (ι: Type) := Matrix (ι × ι) (ι × ι) ℂ
section Coordinates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Matrix unit -/ def E (a b: ι) : Operator ι := Matrix.single a b 1
/-- Vectorized entries -/ def vec (X: Operator ι) (a: ι × ι) : ℂ := X a.1 a.2
/-- Apply superoperator -/ def act (F: Superoperator ι) (X: Operator ι) : Operator ι := fun a b => (F *ᵥ vec X) (a,b)
/-- Trace pairing -/ def pairing (A B: Operator ι) : ℂ := Matrix.trace (Aᴴ * B)
/-- Rank-one outer product -/ def rawOuter (A B: Operator ι) : Superoperator ι := Matrix.vecMulVec (vec A) (star (vec B))
/-- Two-sided multiplication -/ def twoSided (A B: Operator ι) : Superoperator ι := A ⊗ₖ Bᵀ
/-- Left multiplication -/ def leftAction (A: Operator ι) : Superoperator ι := twoSided A 1
/-- Adjoint action -/ def adjointAction (U X: Operator ι) : Operator ι := U * X * Uᴴ
/-- Two adjoint identities -/ def IsMatrixUnitary (U: Operator ι) : Prop := Uᴴ * U = 1 ∧ U * Uᴴ = 1
/-- Orthogonal projector -/ def IsProjection (C: Operator ι) : Prop := Cᴴ = C ∧ C * C = C
end Coordinates
section ProjectionCoordinates
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Linear operator action -/ def linearAct (F: Superoperator ι) : Operator ι →ₗ[ℂ] Operator ι := { toFun := act F, map_add' X Y := (by ext a b; exact congrFun (Matrix.mulVec_add F (vec X) (vec Y)) (a,b)), map_smul' c X := (by ext a b; exact congrFun (Matrix.mulVec_smul F c (vec X)) (a,b)) }
end ProjectionCoordinates
run_cmd Lean.modifyEnv fun e => Lean.Meta.Match.matcherExt.setState e {}
/-- Binary indices -/ def FrameIndex: ℕ → Type | 0 => Unit | k+1 => FrameIndex k × Fin 2
/-- Four-letter words -/ def Word: ℕ → Type | 0 => Unit | k+1 => Word k × Fin 4
/-- Finite frame labels -/ instance frameFintype: (k: ℕ) → Fintype (FrameIndex k) | 0 => inferInstanceAs (Fintype Unit) | k+1 => letI := frameFintype k; inferInstanceAs (Fintype (FrameIndex k × Fin 2))
/-- Finite words -/ instance wordFintype: (k: ℕ) → Fintype (Word k) | 0 => inferInstanceAs (Fintype Unit) | k+1 => letI := wordFintype k; inferInstanceAs (Fintype (Word k × Fin 4))
/-- Frame equality -/ instance frameDecidable: (k: ℕ) → DecidableEq (FrameIndex k) | 0 => inferInstanceAs (DecidableEq Unit) | k+1 => letI := frameDecidable k; inferInstanceAs (DecidableEq (FrameIndex k × Fin 2))
/-- Word equality -/ instance wordDecidable: (k: ℕ) → DecidableEq (Word k) | 0 => inferInstanceAs (DecidableEq Unit) | k+1 => letI := wordDecidable k; inferInstanceAs (DecidableEq (Word k × Fin 4))
/-- All-zero index -/ def origin: (k: ℕ) → FrameIndex k | 0 => () | k+1 => (origin k, 0)
/-- Pauli basis -/ def pauli: Fin 4 → Operator (Fin 2) := ![1, !![0,1;1,0], !![0,-Complex.I;Complex.I,0], !![1,0;0,-1]]
/-- Pauli line projector -/ def pauliLine (μ: Fin 4) : Superoperator (Fin 2) := (2: ℂ)⁻¹ • rawOuter (pauli μ) (pauli μ)
/-- Tensor Pauli basis -/ def Q: (k: ℕ) → Word k → Operator (FrameIndex k) | 0, _ => 1 | k+1, (j,μ) => Q k j ⊗ₖ pauli μ
/-- Binary pair -/ abbrev WindowIndex := Fin 2 × Fin 2
/-- Window matrices -/ abbrev WindowOperator := Superoperator (Fin 2)
/-- Window vector space -/ abbrev WindowHilbert := EuclideanSpace ℂ WindowIndex
/-- Parent at each word -/ abbrev ParentDirections := (k: ℕ) → Word k → WindowOperator
/-- All parents unitary -/ def UnitaryDirections (V: ParentDirections) : Prop := ∀ k j, IsMatrixUnitary (V k j)
/-- Left Pauli action -/ def windowLeft (μ: Fin 4) : WindowOperator := leftAction (pauli μ)
/-- Recorded branch -/ def recordedBlock (V: WindowOperator) (μ: Fin 4) : WindowOperator := (windowLeft μ)ᴴ * pauliLine μ * V
/-- Full dilation -/ def closedDilation (V: WindowOperator) : Operator (Fin 4 × WindowIndex) := fun (μ,a) (ν,b) => ((windowLeft μ)ᴴ * pauliLine (μ-ν) * V) a b
/-- Dilation entry block -/ def dilationBlock (D: Operator (Fin 4 × WindowIndex)) (μ ν: Fin 4) : WindowOperator := fun a b => D (μ,a) (ν,b)
/-- Branch effect -/ def measurementEffect (V: WindowOperator) (μ: Fin 4) : WindowOperator := (recordedBlock V μ)ᴴ * recordedBlock V μ
/-- Append two words -/ def appendWord {k: ℕ} (j: Word k) : (n: ℕ) → Word n → Word (k+n) | 0, _ => j | n+1, (η,μ) => (appendWord j n η, μ)
/-- Successive branch map -/ def continuation (V: ParentDirections) (k: ℕ) (j: Word k) : (n: ℕ) → Word n → WindowOperator | 0, _ => 1 | n+1, (η,μ) => recordedBlock (V (k+n) (appendWord j n η)) μ * continuation V k j n η
/-- History block -/ def omegaBlock (V: ParentDirections) (k: ℕ) (j: Word k) (n: ℕ) (η ξ: Word n) : WindowOperator := continuation V k j n η * pauliLine 0 * (continuation V k j n ξ)ᴴ
/-- Joint history operator -/ def Omega (V: ParentDirections) (k: ℕ) (j: Word k) (n: ℕ) : Operator (Word n × WindowIndex) := fun (η,a) (ξ,b) => omegaBlock V k j n η ξ a b
/-- Weight of a history -/ def historyWeight (V: ParentDirections) (k: ℕ) (j: Word k) (n: ℕ) (η: Word n) : ℝ := (Matrix.trace (omegaBlock V k j n η η)).re
/-- Conditional density -/ def conditionalRecord (V: ParentDirections) (k: ℕ) (j: Word k) (n: ℕ) (η: Word n) : WindowOperator := ((historyWeight V k j n η: ℂ)⁻¹) • omegaBlock V k j n η η
/-- Identify word encodings -/ def wordSourceEquiv: (k: ℕ) → Word k ≃ BoundaryV2.Word k | 0 => Equiv.refl _ | k+1 => Equiv.prodCongr (wordSourceEquiv k) (Equiv.refl _)
/-- Original window family -/ def sourceWindowFamily (V: ParentDirections) (hV: UnitaryDirections V) : BoundaryV2.WindowUnitaryFamily := { value k j := V k ((wordSourceEquiv k).symm j), unitary k j := hV k ((wordSourceEquiv k).symm j) }
/-- Updated window -/ def childWindow (V: ParentDirections) (k: ℕ) (j: Word k) (μ: Fin 4) := windowLeft μ * V k j * (windowLeft μ)ᴴ
/-- Induced operator action -/ def barred {ι: Type} (U: Operator ι) : Superoperator ι := twoSided U Uᴴ
/-- Commutator loop -/ def plaquette {ι: Type} [Fintype ι] (U V: Operator ι) : Operator ι := U * V * Uᴴ * Vᴴ
/-- Loop action minus identity -/ def plaquetteDefect {ι: Type} [Fintype ι] [DecidableEq ι] (U V: Operator ι) : Superoperator ι := barred (plaquette U V) - 1
/-- Child loop -/ def windowPlaquette (V: ParentDirections) (k: ℕ) (j: Word k) (μ ν: Fin 4) := plaquette (childWindow V k j μ) (childWindow V k j ν)
/-- Defect of child loop -/ def windowDefect (V: ParentDirections) (k: ℕ) (j: Word k) (μ ν: Fin 4) := plaquetteDefect (childWindow V k j μ) (childWindow V k j ν)
/-- Child is unitary -/ theorem childWindow_unitary (V: ParentDirections) (hV: UnitaryDirections V) (k: ℕ) (j: Word k) (μ: Fin 4) : IsMatrixUnitary (childWindow V k j μ) := by sorry
/-- Three by two matrices -/ abbrev Matrix32 := Matrix (Fin 3) (Fin 2) ℂ
/-- Acting unitary pair -/ abbrev Unit32 := Matrix.unitaryGroup (Fin 3) ℂ × Matrix.unitaryGroup (Fin 2) ℂ
/-- Rectangular action -/ def action32 (G: Unit32) (X: Matrix32) : Matrix32 := (G.1: Operator (Fin 3)) * X * (G.2: Operator (Fin 2))ᴴ
/-- Rectangular pairing -/ def pairing32 (X Y: Matrix32) : ℂ := Matrix.trace (Xᴴ * Y)
/-- Identity acts trivially -/ theorem action32_one (X: Matrix32) : action32 1 X = X := by sorry
/-- Products act by composition -/ theorem action32_mul (G H: Unit32) (X: Matrix32) : action32 (G*H) X = action32 G (action32 H X) := by sorry
/-- Linear action equivalence -/ def action32Equiv (G: Unit32) : Matrix32 ≃ₗ[ℂ] Matrix32 := {
    toFun := action32 G, map_add' X Y := (by simp [action32, Matrix.mul_add, Matrix.add_mul]), map_smul' a X := (by simp [action32, Matrix.mul_smul, Matrix.smul_mul]), invFun := action32 G⁻¹,
    left_inv X := (action32_mul G⁻¹ G X).symm.trans (by rw [inv_mul_cancel, action32_one]), right_inv X := (action32_mul G G⁻¹ X).symm.trans (by rw [mul_inv_cancel, action32_one]) }
/-- Action homomorphism -/ def representation32: Unit32 →* (Matrix32 ≃ₗ[ℂ] Matrix32) := { toFun := action32Equiv, map_one' := LinearEquiv.ext action32_one, map_mul' G H := LinearEquiv.ext (action32_mul G H) }
/-- Faithfulness criterion -/ abbrev Faithful32 := Unit32 ⧸ representation32.ker
/-- Cover group -/ abbrev SMProduct := Matrix.specialUnitaryGroup (Fin 3) ℂ × Matrix.specialUnitaryGroup (Fin 2) ℂ × unitary ℂ
/-- Cover action -/ def smAction (g: SMProduct) (X: Matrix32) : Matrix32 := (g.2.2: ℂ) • ((g.1: Operator (Fin 3)) * X * (g.2.1: Operator (Fin 2))ᴴ)
/-- Identify cover factors -/ def sourceCoverEquiv: SMProduct ≃* ChallengeIV.Rank32CoverGroup := { toFun g := ((g.1,g.2.1),g.2.2), invFun g := (g.1.1,g.1.2,g.2), left_inv _ := rfl, right_inv _ := rfl, map_mul' _ _ := rfl }
/-- Covered unitary pair -/ def smPair: SMProduct →* Unit32 := ChallengeIV.rank32CoverPair.comp sourceCoverEquiv.toMonoidHom
/-- Cover actions agree -/ theorem smAction_source (g: SMProduct) (X: Matrix32) : smAction g X = action32 (smPair g) X := by sorry
/-- Cover equivalence -/ def smActionEquiv (g: SMProduct) : Matrix32 ≃ₗ[ℂ] Matrix32 := {
    toFun := smAction g, map_add' X Y := (by simp only [smAction_source]; exact (action32Equiv (smPair g)).map_add X Y),
    map_smul' a X := (by simp only [smAction_source]; exact (action32Equiv (smPair g)).map_smul a X), invFun := smAction g⁻¹, left_inv X := (by simp only [smAction_source, map_inv]; exact (action32Equiv (smPair g)).left_inv X),
    right_inv X := (by simp only [smAction_source, map_inv]; exact (action32Equiv (smPair g)).right_inv X) }
/-- Cover representation -/ def smRepresentation: SMProduct →* (Matrix32 ≃ₗ[ℂ] Matrix32) := {
    toFun := smActionEquiv, map_one' := (by apply LinearEquiv.ext; intro X; change smAction 1 X = X; rw [smAction_source, map_one]; exact ChallengeIV.rectangularAction_one X),
    map_mul' g h := (by apply LinearEquiv.ext; intro X; change smAction (g*h) X = smAction g (smAction h X); simp only [smAction_source, map_mul]; exact ChallengeIV.rectangularAction_mul _ _ _ _ X) }
/-- Generator pairs -/ abbrev Generators32 := selfAdjoint (Operator (Fin 3)) × selfAdjoint (Operator (Fin 2))
/-- Common scalar direction -/ def commonScalarGenerators: Submodule ℝ Generators32 := Submodule.span ℝ {h | ∃ r: ℝ, (h.1: Operator (Fin 3)) = (r: ℂ) • 1 ∧ (h.2: Operator (Fin 2)) = (r: ℂ) • 1}
/-- Generator action -/ def generatorAction32 (h: Generators32) (X: Matrix32) : Matrix32 := Complex.I • ((h.1: Operator (Fin 3)) * X - X * (h.2: Operator (Fin 2)))
end PalomarChallenge
namespace PalomarChallenge.Part8Draft
/-- Source labels -/ abbrev SourceIndex := WindowIndex × WindowIndex
/-- Source matrices -/ abbrev SourceOperator := Operator SourceIndex
/-- Record labels -/ abbrev RecordIndex := (Fin 4 × Fin 4) × (Fin 4 × Fin 4)
/-- Pauli expansion -/ def pauliCoordinates: Matrix (Fin 4) WindowIndex ℂ := fun μ a => (Real.sqrt 2: ℂ)⁻¹ * star (pauli μ a.1 a.2)
/-- Normalized Pauli basis -/ def normalizedPauli (μ: Fin 4) : Operator (Fin 2) := (Real.sqrt 2: ℂ)⁻¹ • pauli μ
/-- Stack recorded branches -/ def closedColumn (V: WindowOperator) : Matrix (Fin 4 × WindowIndex) WindowIndex ℂ := fun (μ,a) b => closedDilation V (μ,a) (0,b)
/-- Defect on a matrix unit -/ def sample (V: ParentDirections) (h: ℕ) (ell: Word h) (μ ν: Fin 4) (a b: WindowIndex) : WindowOperator := act (windowDefect V h ell μ ν) (E a b)
/-- Left Gram matrix -/ def leftGram (V: ParentDirections) (h: ℕ) (ell: Word h) (μ ν: Fin 4) := ∑ a: WindowIndex, ∑ b: WindowIndex, sample V h ell μ ν a b * (sample V h ell μ ν a b)ᴴ
/-- Right Gram matrix -/ def rightGram (V: ParentDirections) (h: ℕ) (ell: Word h) (μ ν: Fin 4) := ∑ a: WindowIndex, ∑ b: WindowIndex, (sample V h ell μ ν a b)ᴴ * sample V h ell μ ν a b
/-- Generated type algebra -/ def typeAlgebra (V: ParentDirections) (h: ℕ) (ell: Word h) : StarSubalgebra ℂ SourceOperator := StarAlgebra.adjoin ℂ {A | ∃ μ ν: Fin 4, μ < ν ∧ (A = leftAction (leftGram V h ell μ ν) ∨ A = twoSided (1: WindowOperator) (rightGram V h ell μ ν) ∨ A = barred (windowPlaquette V h ell μ ν))}
/-- Central projector -/ def IsCentralProjection (A: StarSubalgebra ℂ SourceOperator) (P: SourceOperator) : Prop := P ∈ A ∧ IsProjection P ∧ ∀ X ∈ A, P * X = X * P
/-- Minimal central projector -/ def IsMinimalCentral (A: StarSubalgebra ℂ SourceOperator) (P: SourceOperator) : Prop := IsCentralProjection A P ∧ P ≠ 0 ∧ ∀ Q, IsCentralProjection A Q → Q * P = Q → Q = 0 ∨ Q = P
/-- Central resolution is unique -/ theorem central_resolution_unique (A: StarSubalgebra ℂ SourceOperator) : ∃! S: Finset SourceOperator, ∀ P, P ∈ S ↔ IsMinimalCentral A P := by sorry
/-- Central sectors -/ def allTypes (V: ParentDirections) (h: ℕ) (ell: Word h) :=
  Classical.choose (central_resolution_unique (typeAlgebra V h ell))
/-- Nonzero defect response -/ def active (V: ParentDirections) (h: ℕ) (ell: Word h) (P: SourceOperator) : Prop := ∃ μ ν: Fin 4, μ < ν ∧ ∃ X: WindowOperator, act P (act (windowDefect V h ell μ ν) X) ≠ 0
/-- Active sectors -/ def retainedTypes (V: ParentDirections) (h: ℕ) (ell: Word h) : Finset SourceOperator := by
  classical
  exact (allTypes V h ell).filter (active V h ell)
/-- Active sector index -/ abbrev TypeAt (V: ParentDirections) (h: ℕ) (ell: Word h) := ↥(retainedTypes V h ell)
/-- Sum of active projections -/ def typeSupport (V: ParentDirections) (h: ℕ) (ell: Word h) : SourceOperator := ∑ P ∈ retainedTypes V h ell, P
/-- Repeated factors -/ def Copies (ι: Type) : ℕ → Type | 0 => Unit | m+1 => ι × Copies ι m
/-- Finite copies -/ instance copiesFinite (ι: Type) [Fintype ι] : (m: ℕ) → Fintype (Copies ι m) | 0 => inferInstanceAs (Fintype Unit) | m+1 => letI := copiesFinite ι m; inferInstanceAs (Fintype (ι × Copies ι m))
/-- Copy equality -/ instance copiesEq (ι: Type) [DecidableEq ι] : (m: ℕ) → DecidableEq (Copies ι m) | 0 => inferInstanceAs (DecidableEq Unit) | m+1 => letI := copiesEq ι m; inferInstanceAs (DecidableEq (ι × Copies ι m))
/-- Distinguished word -/ def firstWord (L: ℕ) (μ: Fin 4) (η: Word L) : Word (L+1) := cast (congrArg Word (Nat.add_comm 1 L)) (appendWord (k:=1) ((),μ) L η)
/-- Four real coordinates -/ abbrev EventPoint := Fin 4 → ℝ
/-- Event map -/ abbrev EventQuery (L: ℕ) := Word L → EventPoint
/-- Pauli sign -/ def pauliCharacter (s η: Fin 4) : ℝ := if s=0 ∨ η=0 ∨ s=η then 1 else -1
/-- Product of signs -/ def fourierKernel: (L: ℕ) → Word L → Word L → ℝ | 0, _, _ => 1 | L+1, (s,σ), (η,μ) => fourierKernel L s η * pauliCharacter σ μ
/-- Pauli coefficient -/ def fourierCoefficient (L: ℕ) (x: EventQuery L) (α: Fin 4) (s: Word L) : ℝ := (4^L: ℝ)⁻¹ * ∑ η: Word L, x η α * fourierKernel L s η
/-- Coordinate operator -/ def coordinateObservable (L: ℕ) (x: EventQuery L) (α: Fin 4) : Operator (Word L) := Matrix.diagonal (fun η => (x η α: ℂ))
/-- Region projector -/ def eventProjection (L: ℕ) (x: EventQuery L) (M: Set EventPoint) : Operator (Word L) := by
  classical
  exact Matrix.diagonal (fun η => if x η ∈ M then 1 else 0)
end PalomarChallenge.Part8Draft
namespace PalomarChallenge.Part9Draft
open Part8Draft
attribute [local instance] Classical.propDecidable
/-- Real event tensor -/ abbrev EventMatrix := Matrix (Fin 4) (Fin 4) ℝ
/-- Events and tangents -/ structure EventRepresentation where
  events: (k: ℕ) → Word k → (L: ℕ) → EventQuery L
  tangent: (k: ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator
  transport: (k: ℕ) → Word k → Fin 4 → EventMatrix
/-- Signed quadratic form -/ def minkowskiForm: EventMatrix := Matrix.diagonal ![1,-1,-1,-1]
/-- Record observable -/ def recordObservable (L: ℕ) (o: Word L → ℂ) : Operator (Word L) := Matrix.diagonal o
/-- Carrier extension -/ def recordLift (L m: ℕ) (A: Operator (Word L)) := A ⊗ₖ (1: Operator (Copies SourceIndex m))
/-- Weighted numerator -/ def eventNumerator (L m: ℕ) (R: Operator (Word L × Copies SourceIndex m)) (x: EventQuery L) (o: Word L → ℂ) (M: Set EventPoint) : ℂ := Matrix.trace (R * recordLift L m (eventProjection L x M * recordObservable L o))
/-- Event weight -/ def eventWeight (L m: ℕ) (R: Operator (Word L × Copies SourceIndex m)) (x: EventQuery L) (M: Set EventPoint) : ℂ := eventNumerator L m R x (fun _ => 1) M
/-- Conditional value -/ def snapshotValue (L m: ℕ) (R: Operator (Word L × Copies SourceIndex m)) (x: EventQuery L) (o: Word L → ℂ) (p: EventPoint) : ℂ := eventNumerator L m R x o {p} / eventWeight L m R x {p}
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part10Draft
open Part8Draft
/-- Sample labels -/ abbrev SampleIndex := (Fin 4 × Fin 4) × SourceIndex
/-- Sector samples -/ def sectorSamples (V: ParentDirections) (k: ℕ) (j: Word k) (c: TypeAt V k j) (q: SampleIndex) : WindowOperator := if q.1.1 < q.1.2 then act c.val (sample V k j q.1.1 q.1.2 q.2.1 q.2.2) else 0
/-- Sum of sample squares -/ def sampleQuadratic {ι τ: Type} [Fintype ι] [DecidableEq ι] [Fintype τ] (X: τ → Operator ι) : Operator ι := ∑ q, ((X q)ᴴ * X q + X q * (X q)ᴴ)
/-- Embed spatial inputs -/ def spatialEmbedding: Matrix WindowIndex (Fin 3) ℂ := fun a s => normalizedPauli s.succ a.1 a.2
/-- Sector quadratic -/ def sectorQuadratic (V: ParentDirections) (k: ℕ) (j: Word k) (c: TypeAt V k j) : Operator (Fin 3) := spatialEmbeddingᴴ * sampleQuadratic (sectorSamples V k j c) * spatialEmbedding
/-- Real trace -/ def hermitianTrace {ι: Type} [Fintype ι] [DecidableEq ι] : selfAdjoint (Operator ι) →ₗ[ℝ] ℝ := { toFun H := (Matrix.trace (H: Operator ι)).re, map_add' := (by intros; simp), map_smul' := (by intros; simp) }
end PalomarChallenge.Part10Draft
namespace PalomarChallenge.Part9Draft
/-- Ambient realization -/ def AmbientWindowRealization (I: Type) (S: ℕ → FiniteSupport I) (V: ParentDirections) : Prop := ∀ k j, ∃ (e: WindowHilbert →ₗᵢ[ℂ] HSColumns I) (W: WindowHilbert ≃ₗᵢ[ℂ] WindowHilbert) (U: HSColumns I ≃ₗᵢ[ℂ] HSColumns I), (∀ x, compression (S k).space (e x) = 0) ∧ U ∈ completionEnsemble (S k).space (LinearIsometryEquiv.refl ℂ _) ∧ (∀ x a, W x a = (V k j *ᵥ fun b => x b) a) ∧ ∀ x, U (e x) = e (W x)
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part10Draft
section Spectral
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Eigenprojector -/ def IsEigenProjection (A: Operator ι) (level: ℝ) (P: Operator ι) : Prop := IsProjection P ∧ ∀ v: ι → ℂ, P *ᵥ v = v ↔ A *ᵥ v = (level: ℂ) • v
end Spectral
end PalomarChallenge.Part10Draft
namespace PalomarChallenge.Part10Draft
open Part8Draft
/-- Conjugate projector -/ def conjugateProjection (P: SourceOperator) : SourceOperator := fun a b => star (P (a.2,a.1) (b.2,b.1))
/-- Canonical sector splitting -/ def CanonicalDefectDecomposition (V: ParentDirections) : Prop := ∀ k j, (∃! S: Finset SourceOperator, ∀ P, P ∈ S ↔ IsMinimalCentral (typeAlgebra V k j) P ∧ active V k j P) ∧ ∀ c: TypeAt V k j, (sectorQuadratic V k j c).PosSemidef ∧ (∀ level: ℝ, ∃! P: Operator (Fin 3), IsEigenProjection (sectorQuadratic V k j c) level P) ∧ ∃! d: TypeAt V k j, d.val = conjugateProjection c.val ∧ sectorQuadratic V k j d = sectorQuadratic V k j c
end PalomarChallenge.Part10Draft
namespace PalomarChallenge
/-- Defect generators -/ def defectSeed (V: ParentDirections) (k: ℕ) (j: Word k) : Submodule ℂ WindowOperator := Submodule.span ℂ {Y | ∃ μ ν: Fin 4, μ < ν ∧ ∃ X: WindowOperator, Y = act (windowDefect V k j μ ν) X}
/-- Closed under ternary products -/ def IsTernaryClosed (S: Submodule ℂ WindowOperator) : Prop := ∀ X ∈ S, ∀ Y ∈ S, ∀ Z ∈ S, X * Yᴴ * Z ∈ S
/-- Ternary closure -/ def ternaryHull (S: Submodule ℂ WindowOperator) : Submodule ℂ WindowOperator := sInf {R | S ≤ R ∧ IsTernaryClosed R}
/-- Generated defect space -/ def defectSpace (V: ParentDirections) (k: ℕ) (j: Word k) := ternaryHull (defectSeed V k j)
/-- Spatial projector -/ def spatialProjection: WindowOperator := 1 - pauliLine 0
/-- Marked pair projector -/ def plusProjection (s: Fin 4) : WindowOperator := pauliLine 0 + pauliLine s
/-- Marked restriction -/ def markedCompression (S: Submodule ℂ WindowOperator) (s: Fin 4) := S.map (linearAct (twoSided spatialProjection (plusProjection s)))
/-- Full marked space -/ def fullMarkedSpace (s: Fin 4) := (linearAct (twoSided spatialProjection (plusProjection s))).range
/-- Full marked range -/ def MarkedComplete (V: ParentDirections) (k: ℕ) (j: Word k) (s: Fin 4) : Prop := markedCompression (defectSpace V k j) s = fullMarkedSpace s
end PalomarChallenge
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft
attribute [local instance] Classical.propDecidable
/-- Link labels -/ abbrev LinkIndex := WindowIndex ⊕ WindowIndex
/-- Link matrices -/ abbrev LinkOperator := Operator LinkIndex
/-- Link operators -/ abbrev LinkAction := Superoperator LinkIndex
/-- Upper link block -/ def linkUpper (X: WindowOperator) : LinkOperator := Matrix.fromBlocks 0 X 0 0
/-- Lower link block -/ def linkLower (X: WindowOperator) : LinkOperator := Matrix.fromBlocks 0 0 X 0
/-- Apply linked sector -/ def linkedTypeApply (P: SourceOperator) (X: LinkOperator) : LinkOperator := Matrix.fromBlocks 0 (act P (X.submatrix Sum.inl Sum.inr)) (act P (X.submatrix Sum.inr Sum.inl)) 0
/-- Linked sector action -/ def linkedType (P: SourceOperator) : LinkAction := fun a b => linkedTypeApply P (E b.1 b.2) a.1 a.2
/-- Link inclusion -/ def linkColumn (V: WindowOperator) : Matrix (Fin 4 × WindowIndex) LinkIndex ℂ := fun a b => b.elim (fun x => closedDilation V a (0,x)) (fun x => closedDilation V a (1,x))
/-- Pauli link inclusion -/ def linkPauliColumn (V: WindowOperator) : Matrix (Fin 4 × Fin 4) LinkIndex ℂ := ((1: Operator (Fin 4)) ⊗ₖ pauliCoordinates) * linkColumn V
/-- Record inclusion -/ def linkRecordInclusion (V: WindowOperator) : Matrix RecordIndex (LinkIndex × LinkIndex) ℂ := linkPauliColumn V ⊗ₖ (linkPauliColumn V).map (starRingEnd ℂ)
/-- Link transition -/ def linkStep (V: ParentDirections) (k: ℕ) (j: Word k) (μ: Fin 4) : LinkAction := barred (Matrix.fromBlocks (childWindow V k j μ) 0 0 (childWindow V k j μ))
/-- Orientation projector -/ def linkOrientation (forward: Bool) : LinkAction := if forward then twoSided (Matrix.fromBlocks 1 0 0 0) (Matrix.fromBlocks 0 0 0 1) else twoSided (Matrix.fromBlocks 0 0 0 1) (Matrix.fromBlocks 1 0 0 0)
/-- Neutral algebra -/ def neutralAlgebra (V: ParentDirections) (k: ℕ) (j: Word k) : StarSubalgebra ℂ LinkAction := StarAlgebra.adjoin ℂ {A | (∃ B ∈ typeAlgebra V k j, A = linkedType B) ∨ A = linkOrientation true ∨ A = linkOrientation false}
/-- Neutral membership -/ def IsNeutral (V: ParentDirections) (k: ℕ) (j: Word k) (N: LinkAction) : Prop := IsMatrixUnitary N ∧ ∀ A ∈ neutralAlgebra V k j, Commute N A
/-- Right marked space -/ def markedRight (s: Fin 4) : Matrix WindowIndex (Fin 2) ℂ := fun a b => normalizedPauli (if b = 0 then 0 else s) a.1 a.2
/-- Marked embedding -/ def markedMatrix (s: Fin 4) (X: Matrix32) : WindowOperator := spatialEmbedding * X * (markedRight s)ᴴ
/-- Unit complex phase -/ def phase (t: ℝ) : unitary ℂ := ⟨Complex.exp ((t: ℂ) * Complex.I), by
  apply Unitary.mem_iff_star_mul_self.mpr
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp⟩
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge
/-- Boundary coordinates -/ def windowBoundaryCoordinates: WindowOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryMatrix := Matrix.reindexStarAlgEquiv ℂ ℂ BoundaryV2.windowIndexEquiv
end PalomarChallenge
namespace PalomarChallenge.GaugeStatements
open Part8Draft
/-- Pauli columns are isometric -/ theorem linkPauliColumn_gram (V: WindowOperator) (hV: IsMatrixUnitary V) : (linkPauliColumn V)ᴴ * linkPauliColumn V = 1 := by sorry
/-- Record inclusion is isometric -/ theorem linkRecordInclusion_gram (V: WindowOperator) (hV: IsMatrixUnitary V) : (linkRecordInclusion V)ᴴ * linkRecordInclusion V = 1 := by sorry
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge
/-- Recursive frame family -/ def recursiveBranchFrames (V: ParentDirections) (hV: UnitaryDirections V) : BoundaryV2.FrameFamily := BoundaryV2.stationaryRefinementFrames (sourceWindowFamily V hV)
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
open Part8Draft
/-- One-step event basis -/ def eventBasis (g: EventRepresentation) (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) : EventMatrix := fun α μ => g.events k j (L+1) (η,μ) α - g.events k j L η α
/-- Metric in event basis -/ def leafMetric (g: EventRepresentation) (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) := ((eventBasis g k j L η)⁻¹)ᵀ * minkowskiForm * (eventBasis g k j L η)⁻¹
open Part8Draft
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Hilbert-Schmidt norm -/ def hsLength (A: Operator ι) : ℝ := Real.sqrt (pairing A A).re
/-- Normalize an operator -/ def normalizedQ (A: Operator ι) : Operator ι := (hsLength A: ℂ)⁻¹ • A
/-- Outer product after scaling -/ def normalizedCorner (A: Operator ι) : Superoperator ι := rawOuter (normalizedQ A) (normalizedQ A)
end PalomarChallenge.Part9Draft
namespace PalomarChallenge
/-- Separate final factor -/ def operatorStepIndex (k: ℕ) : ((FrameIndex k × Fin 2) × (FrameIndex k × Fin 2)) ≃ ((FrameIndex k × FrameIndex k) × WindowIndex) := {
    toFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2)), invFun p := ((p.1.1,p.2.1),(p.1.2,p.2.2)), left_inv := (by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl),
    right_inv := (by rintro ⟨⟨a,b⟩,⟨c,d⟩⟩; rfl) }
/-- Tensor coordinates -/ def tensorCoordinates (k: ℕ) : Superoperator (FrameIndex (k+1)) ≃⋆ₐ[ℂ] Operator ((FrameIndex k × FrameIndex k) × WindowIndex) := Matrix.reindexStarAlgEquiv ℂ ℂ (operatorStepIndex k)
/-- Embed window -/ def liftWindow (k: ℕ) (W: WindowOperator) : Superoperator (FrameIndex (k+1)) := (tensorCoordinates k).symm ((1: Superoperator (FrameIndex k)) ⊗ₖ W)
end PalomarChallenge
namespace PalomarChallenge.RecordLift
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
/-- Represented action -/ def represented (C: Matrix ι κ ℂ) (X: Operator κ) : Operator ι := C*X*Cᴴ
/-- Column times adjoint -/ def projection (C: Matrix ι κ ℂ) : Operator ι := C*Cᴴ
/-- Complement projector -/ def complement (C: Matrix ι κ ℂ) : Operator ι := 1-projection C
/-- Extend on complement -/ def lift (C: Matrix ι κ ℂ) (U: Operator κ) : Operator ι := represented C U+complement C
/-- Lift respects products -/ theorem lift_mul (C: Matrix ι κ ℂ) (hC: Cᴴ*C=1) (U V: Operator κ) : lift C U*lift C V=lift C (U*V) := by sorry
/-- Lift preserves identity -/ theorem lift_one (C: Matrix ι κ ℂ) : lift C (1:Operator κ)=1 := by sorry
/-- Lift preserves unitarity -/ theorem lift_unitary (C: Matrix ι κ ℂ) (hC: Cᴴ*C=1) (U: Operator κ) (hU: IsMatrixUnitary U) : IsMatrixUnitary (lift C U) := by sorry
end PalomarChallenge.RecordLift
namespace PalomarChallenge.GaugeStatements
open Part8Draft
/-- Link basis is unitary -/ theorem linkBasis_unitary (V: WindowOperator) (hV: IsMatrixUnitary V) : IsMatrixUnitary (barred (Matrix.fromBlocks V 0 0 V)) := by sorry
/-- Lift to record -/ def recordLift (S: LinkAction) : Operator RecordIndex := RecordLift.lift (linkRecordInclusion 1) S
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge
variable {ι : Type} [Fintype ι] [DecidableEq ι]
/-- Induced action is unitary -/ theorem barred_unitary {U: Operator ι} (hU: IsMatrixUnitary U) : IsMatrixUnitary (barred U) := by sorry
/-- Compare along path -/ def pathComparison (V: ParentDirections) (k: ℕ) (j: Word k) : (n: ℕ) → Word n → WindowOperator | 0, _ => 1 | n+1, (η,σ) => childWindow V (k+n) (appendWord j n η) σ * pathComparison V k j n η
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
open Part8Draft
/-- Advance an observable -/ def advanceEventObservable (g: EventRepresentation) (k: ℕ) (j: Word k) (n: ℕ) (μ: Fin 4) (A: Fin 4 → Operator (Word (n+1))) : Fin 4 → Operator (Word n) := fun α => ∑ β: Fin 4, (g.transport k j μ α β: ℂ) • ((A β).submatrix (firstWord n μ) (firstWord n μ) - (g.events k j 1 ((),μ) β: ℂ) • (1: Operator (Word n)))
/-- Tangent curvature -/ def tangentCurvature (g: EventRepresentation) (k: ℕ) (j: Word k) (μ ν: Fin 4) := g.transport k j μ * g.transport k j ν - g.transport k j ν * g.transport k j μ
/-- Tangent loop -/ def tangentLoop (g: EventRepresentation) (k: ℕ) (j: Word k) (μ ν: Fin 4) := g.transport k j μ * g.transport k j ν * (g.transport k j μ)⁻¹ * (g.transport k j ν)⁻¹
/-- Two-step window loop -/ def successiveWindowLoop (V: ParentDirections) (k: ℕ) (j: Word k) (μ ν: Fin 4) := pathComparison V k j 2 (((),ν),μ) * (pathComparison V k j 2 (((),μ),ν))ᴴ
/-- Curvature components -/ def leafRiemann (g: EventRepresentation) (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) (α β γ δ: Fin 4) : ℝ := ∑ μ: Fin 4, ∑ ν: Fin 4, ∑ a: Fin 4, ∑ b: Fin 4, eventBasis g k j L η α a * tangentCurvature g (k+L) (appendWord j L η) μ ν a b * (eventBasis g k j L η)⁻¹ b β * (eventBasis g k j L η)⁻¹ μ γ * (eventBasis g k j L η)⁻¹ ν δ
/-- Ricci contraction -/ def leafRicci (g: EventRepresentation) (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) : EventMatrix := fun α β => ∑ γ: Fin 4, leafRiemann g k j L η γ α γ β
/-- Scalar contraction -/ def leafScalar (g: EventRepresentation) (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) : ℝ := ∑ α: Fin 4, ∑ β: Fin 4, (leafMetric g k j L η)⁻¹ α β * leafRicci g k j L η α β
/-- Einstein combination -/ def leafEinstein (g: EventRepresentation) (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) := leafRicci g k j L η - (leafScalar g k j L η / 2) • leafMetric g k j L η
/-- Lower first index -/ def loweredRiemann (g: EventRepresentation) (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) (α β γ δ: Fin 4) : ℝ := ∑ a: Fin 4, leafMetric g k j L η α a * leafRiemann g k j L η a β γ δ
/-- Curvature symmetries -/ def RiemannSymmetries (R: Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop := (∀ a b c d, R a b c d = -R b a c d) ∧ (∀ a b c d, R a b c d = -R a b d c) ∧ (∀ a b c d, R a b c d = R c d a b) ∧ (∀ a b c d, R a b c d + R a c d b + R a d b c = 0)
/-- Ordered geometry test -/ structure RealizesGeometry (V: ParentDirections) (g: EventRepresentation) : Prop where
  origin: ∀ k j, g.events k j 0 () = 0
  update: ∀ k j n μ α, coordinateObservable n (g.events (k+1) (j,μ) n) α = advanceEventObservable g k j n μ (fun β => coordinateObservable (n+1) (g.events k j (n+1)) β) α
  nondegenerate: ∀ k j L η, Matrix.det (eventBasis g k j L η) ≠ 0
  tangent_injective: ∀ k j, Function.Injective (g.tangent k j)
  temporal_line: ∀ k j, g.tangent k j ![1,0,0,0] = pauliLine 0
  step_action: ∀ k j μ v, act (barred (childWindow V k j μ)) (g.tangent k j v) = g.tangent k j (g.transport k j μ *ᵥ v)
  step_invertible: ∀ k j μ, Matrix.det (g.transport k j μ) ≠ 0
  metric_compatible: ∀ k j μ, (g.transport k j μ)ᵀ * minkowskiForm * g.transport k j μ = minkowskiForm
  successive_loop: ∀ k j μ ν v, act (barred (successiveWindowLoop V k j μ ν)) (g.tangent k j v) = g.tangent k j (tangentLoop g k j μ ν *ᵥ v)
  common_event_metric: ∀ k j L η ξ, g.events k j L η = g.events k j L ξ → leafMetric g k j L η = leafMetric g k j L ξ
  riemann_symmetries: ∀ k j L η, RiemannSymmetries (loweredRiemann g k j L η)
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft
/-- Block unitary pair -/ def sourceLinkPair (leftU rightU: WindowOperator) : LinkOperator := Matrix.fromBlocks leftU 0 0 rightU
/-- Link pair is unitary -/ theorem sourceLinkPair_isUnitary {leftU rightU: WindowOperator} (hL: IsMatrixUnitary leftU) (hR: IsMatrixUnitary rightU) : IsMatrixUnitary (sourceLinkPair leftU rightU) := by sorry
/-- Relative phase map -/ def relativeLinkPhase: unitary ℂ →* Matrix.unitaryGroup LinkIndex ℂ := {
    toFun u := ⟨sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex u) 1, sourceLinkPair_isUnitary (BoundaryV2.scalarUnitaryMatrix WindowIndex u).prop BoundaryV2.isMatrixUnitary_one⟩,
    map_one' := (by apply Subtype.ext; change sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex 1) 1 = 1; rw [map_one]; simp [sourceLinkPair, Matrix.fromBlocks_one]),
    map_mul' u v := (by apply Subtype.ext; change sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex (u * v)) 1 = sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex u) 1 * sourceLinkPair (BoundaryV2.scalarUnitaryMatrix WindowIndex v) 1; rw [map_mul]; simp [sourceLinkPair, Matrix.fromBlocks_multiply]) }
/-- Relative link action -/ def relativeLinkAction (u: unitary ℂ) : LinkAction := barred (relativeLinkPhase u: LinkOperator)
/-- Relative record action -/ def relativeRecordAction (u: unitary ℂ) : Operator RecordIndex := recordLift (relativeLinkAction u)
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge
/-- Marked Pauli basis -/ def markedPauliCoordinates: WindowOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryMatrix := windowBoundaryCoordinates.trans (Unitary.conjStarAlgAut ℂ BoundaryV2.BoundaryMatrix ⟨BoundaryV2.windowPauliFrameᴴ, BoundaryV2.isMatrixUnitary_adjoint BoundaryV2.windowPauliFrame_unitary⟩)
end PalomarChallenge
namespace PalomarChallenge.Part9Draft
open Part8Draft
/-- Split off first letter -/ def splitFirst: (n: ℕ) → Word (n+1) → Fin 4 × Word n
  | 0, ((),μ) => (μ,())
  | n+1, (η,ν) => let (μ,ξ) := splitFirst n η; (μ,(ξ,ν))
end PalomarChallenge.Part9Draft
namespace PalomarChallenge
/-- Extend a comparison -/ def extendComparison (k: ℕ) (U: Superoperator (FrameIndex k)) : Superoperator (FrameIndex (k+1)) := (tensorCoordinates k).symm (U ⊗ₖ (1: WindowOperator))
/-- Previous window -/ def precedingWindow (V: ParentDirections) : (k: ℕ) → Word k → WindowOperator | 0, _ => 1 | k+1, (j,μ) => childWindow V k j μ
/-- Align at boundary -/ def boundaryAlignment (V: ParentDirections) : (k: ℕ) → Word k → Superoperator (FrameIndex k) | 0, _ => 1 | k+1, (j,μ) => liftWindow k (precedingWindow V (k+1) (j,μ))ᴴ
/-- Boundary endpoint -/ def boundaryEndpoint (V: ParentDirections) : (k: ℕ) → Word k → Superoperator (FrameIndex k) | 0, _ => 1 | k+1, (j,μ) => liftWindow k (childWindow V k j μ) * liftWindow k (windowLeft μ) * extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j)
/-- Aligned child -/ def alignedChild (V: ParentDirections) (k: ℕ) (j: Word k) (μ: Fin 4) := boundaryEndpoint V (k+1) (j,μ) * (liftWindow k (windowLeft μ) * extendComparison k (boundaryAlignment V k j * boundaryEndpoint V k j))ᴴ
end PalomarChallenge
namespace PalomarChallenge.GaugeStatements
open Part8Draft Part10Draft
/-- Marked link labels -/ abbrev MarkedLinkIndex := Fin 3 ⊕ Fin 2
/-- Marked inclusion -/ def markedLinkColumn (s: Fin 4) : Matrix LinkIndex MarkedLinkIndex ℂ := Matrix.fromBlocks spatialEmbedding 0 0 (markedRight s)
/-- Marked inclusion is isometric -/ theorem markedLinkColumn_gram (s: Fin 4) (hs: s ≠ 0) : (markedLinkColumn s)ᴴ * markedLinkColumn s = 1 := by sorry
/-- Marked pair action -/ def markedLinkPair (G: Unit32) : Operator MarkedLinkIndex := Matrix.fromBlocks G.1.val 0 0 G.2.val
/-- Identity acts trivially -/ theorem markedLinkPair_one: markedLinkPair 1 = 1 := by sorry
/-- Products act by composition -/ theorem markedLinkPair_mul (G H: Unit32) : markedLinkPair (G*H) = markedLinkPair G * markedLinkPair H := by sorry
/-- Marked action is unitary -/ theorem markedLinkPair_unitary (G: Unit32) : IsMatrixUnitary (markedLinkPair G) := by sorry
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.Part9Draft
open Part8Draft
/-- Event from rooted path -/ def rootedEventPosition (T: (k: ℕ) → Word k → Fin 4 → EventMatrix) :
    (n k: ℕ) → Word k → EventQuery n
  | 0, _, _, _ => 0
  | n+1, k, j, η =>
    let (μ, ξ) := splitFirst n η
    Pi.single μ 1 + (T k j μ)⁻¹ *ᵥ rootedEventPosition T n (k+1) (j,μ) ξ
/-- Rooted event geometry -/ def rootedRepresentation (T: (k: ℕ) → Word k → Fin 4 → EventMatrix) (ι: (k: ℕ) → Word k → EventPoint →ₗ[ℝ] WindowOperator) : EventRepresentation := ⟨fun k j n => rootedEventPosition T n k j, ι, T⟩
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.Part9Draft.SwapGeometry
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
/-- Rational unit phase -/ def rationalPhase: unitary ℂ :=
  ⟨(3 + 4 * Complex.I) / 5, by
    constructor <;> apply Complex.ext <;>
      norm_num [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.add_re,
        Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]⟩
open Part8Draft GaugeStatements
/-- Reference parent -/ def parent: ParentDirections := fun _ _ => windowBoundaryCoordinates.symm (BoundaryV2.spatialSwapParent rationalPhase)
end PalomarChallenge.Part9Draft.SwapGeometry
namespace SpatialDefectSource
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft PalomarChallenge.GaugeStatements
open PalomarChallenge.Part9Draft.SwapGeometry
/-- Spatial planes -/ def planes: Fin 3 → Fin 4 × Fin 4 × Fin 4 := ![(1,2,3),(1,3,2),(2,3,1)]
/-- Defect component -/ def defectAmplitude (D: Fin 4 → Fin 4 → Superoperator WindowIndex) (μ ν c: Fin 4) : ℂ := markedPauliCoordinates (act (D μ ν) (markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit 0 c))) 0 c
/-- Oriented source -/ def orientedDefectSource (D: Fin 4 → Fin 4 → Superoperator WindowIndex) : EventMatrix :=
  Matrix.diagonal fun a => ∑ i: Fin 3,
    let (μ,ν,c) := planes i
    ‖defectAmplitude D μ ν c‖ * ((if a = c then 1 else 0) - (if a = 0 then 1 else 0))
end SpatialDefectSource
namespace PalomarChallenge.Part9Draft
open Part8Draft
/-- Source components -/ abbrev sourceCoefficients (D: Fin 4 → Fin 4 → Superoperator WindowIndex) : EventMatrix := SpatialDefectSource.orientedDefectSource D
/-- Reference amplitude scale -/ abbrev sourceNormalization: ℝ := ‖SpatialDefectSource.defectAmplitude (windowDefect SwapGeometry.parent 0 ()) 1 2 3‖ / Real.sqrt (BoundaryV2.swapPhaseCellWeight SwapGeometry.rationalPhase (0,3))
/-- Intrinsic source -/ def intrinsicSource (V: ParentDirections) (k: ℕ) (j: Word k) : EventMatrix := sourceCoefficients (windowDefect V k j)
/-- Source in event basis -/ def leafSource (V: ParentDirections) (g: EventRepresentation) (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) := ((eventBasis g k j L η)⁻¹)ᵀ * intrinsicSource V (k+L) (appendWord j L η) * (eventBasis g k j L η)⁻¹
/-- Tensor equality at each word -/ def FieldIdentity (V: ParentDirections) (g: EventRepresentation) : Prop := sourceNormalization ≠ 0 ∧ ∀ k j L η, leafEinstein g k j L η = sourceNormalization • leafSource V g k j L η
end PalomarChallenge.Part9Draft
namespace PalomarChallenge.GaugeStatements
open Part8Draft
/-- Orientation difference -/ def relativeLinkCharge: LinkAction := linkOrientation true - linkOrientation false
end PalomarChallenge.GaugeStatements
namespace PalomarChallenge.GaugeStatements.Matched
open Part8Draft Part9Draft Part10Draft
/-- Record unitaries -/ abbrev RecordGroup := Matrix.unitaryGroup RecordIndex ℂ
/-- Realize all record actions -/ def AllRecordUnitaries (I: Type) (S: ℕ → FiniteSupport I) : Prop := ∀ k, ∃ e: EuclideanSpace ℂ RecordIndex →ₗᵢ[ℂ] HSColumns I, (∀ x, compression (S k).space (e x) = 0) ∧ ∀ G: RecordGroup, ∃ (W: EuclideanSpace ℂ RecordIndex ≃ₗᵢ[ℂ] EuclideanSpace ℂ RecordIndex) (U: HSColumns I ≃ₗᵢ[ℂ] HSColumns I), (∀ x i, W x i = ((G: Operator RecordIndex) *ᵥ fun b => x b) i) ∧ U ∈ completionEnsemble (S k).space (LinearIsometryEquiv.refl ℂ _) ∧ ∀ x, U (e x) = e (W x)
end PalomarChallenge.GaugeStatements.Matched
namespace GaugeHistory
open BoundaryV2 ChallengeIV PartV3ClosedEntanglement
open PartVCarrierDilationMatch PartVCarrierHistory
open PalomarChallenge.GaugeStatements
open PalomarChallenge.Part8Draft (RecordIndex)
variable {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]
/-- Receiving side -/ def receiving (F: Fin 4 → Matrix.unitaryGroup κ ℂ) (S: Matrix.unitaryGroup κ ℂ) (μ: Fin 4) : Matrix.unitaryGroup (σ × κ) ℂ := ⟨liftCarrier (σ:=σ) ((F μ*S*(F μ)⁻¹):Operator κ),liftCarrier_unitary (σ:=σ) (F μ*S*(F μ)⁻¹)⟩
/-- Incoming side -/ def incoming (V: U4) (F: Fin 4 → Matrix.unitaryGroup κ ℂ) (S: Matrix.unitaryGroup κ ℂ) : Operator (Fin 4 × (σ × κ)) := incomingComparison V (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ)))
/-- Selected filter -/ def selectedFilter (μ: Fin 4) (x: σ → EventPoint) : Operator (Fin 4 × (σ × κ)) := Matrix.single μ μ 1 ⊗ₖ zeroEvent (κ:=κ) x
/-- Incoming filter -/ def incomingFilter (V: U4) (μ: Fin 4) (x: σ → EventPoint) : Operator (Fin 4 × (σ × κ)) := adjointAction (pauliDirection V ⊗ₖ (1:Operator (σ × κ)))ᴴ (selectedFilter (κ:=κ) μ x)
open PalomarChallenge.RecordLift
/-- Ambient action -/ def ambient (F: Fin 4 → Matrix.unitaryGroup κ ℂ) (S: Matrix.unitaryGroup κ ℂ) : Operator (Fin 4 × (Fin 4 × (σ × κ))) := lift (PartVForcedIncomingRestriction.receivingMap (κ:=σ × κ)) (control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))))
/-- Matched frame histories -/ def MatchedHistory (V: U4) (F: Fin 4 → Matrix.unitaryGroup κ ℂ) (S: Matrix.unitaryGroup κ ℂ) (x: σ → EventPoint) : Prop :=
  let A := ambient (σ:=σ) F S
  let I := incoming (σ:=σ) V F S
  let U := fun μ => (receiving (σ:=σ) F S μ: Operator (σ × κ))
  IsMatrixUnitary A ∧ IsMatrixUnitary I ∧ A*column V=column V*I ∧ A*PartVForcedIncomingRestriction.receivingMap = PartVForcedIncomingRestriction.receivingMap * PartVCarrierDilationMatch.control U ∧
    (∀ μ, Commute (PartVCarrierDilationMatch.control U) (selectedFilter μ x) ∧ Commute I (incomingFilter V μ x) ∧ complete V (incomingFilter (κ:=κ) V μ x) = PartVForcedIncomingRestriction.receivingOutput (selectedFilter (κ:=κ) μ x)) ∧
    ∀ (R: Operator (Fin 4 × (σ × κ))) (μ ν: Fin 4), (pauliBranch V μ ⊗ₖ (1:Operator (σ × κ))) * adjointAction I R * (pauliBranch V ν ⊗ₖ (1:Operator (σ × κ)))ᴴ = Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ (U μ * block (aligned V R) μ ν * (U ν)ᴴ)
open PalomarChallenge (ParentDirections UnitaryDirections sourceWindowFamily wordSourceEquiv Unit32)
open PalomarChallenge (childWindow_unitary)
/-- Parent direction -/ def direction (V: ParentDirections) (hV: UnitaryDirections V) (k: ℕ) (j: PalomarChallenge.Word k) : U4 := PartVPropagation.parent (sourceWindowFamily V hV) k (wordSourceEquiv k j)
/-- Branch frame -/ def branchFrame (V: ParentDirections) (hV: UnitaryDirections V) (k: ℕ) (j: PalomarChallenge.Word k) (μ: Fin 4) : Matrix.unitaryGroup RecordIndex ℂ := ⟨lift (linkRecordInclusion (V k j)) (linkStep V k j μ), lift_unitary _ (linkRecordInclusion_gram _ (hV k j)) _ (linkBasis_unitary _ (childWindow_unitary V hV k j μ))⟩
/-- Agreement of records -/ def RecordedMatch (V: ParentDirections) (hV: UnitaryDirections V) (k: ℕ) (j: PalomarChallenge.Word k) (S: Matrix.unitaryGroup RecordIndex ℂ) (B: LinkAction) (x: σ → EventPoint) : Prop :=
  let F := branchFrame V hV k j
  let C := linkRecordInclusion (V k j)
  S.val*C = C*B ∧ (∀ μ, (F μ*S*(F μ)⁻¹).val * (C*linkStep V k j μ) = (C*linkStep V k j μ) * B) ∧ MatchedHistory (direction V hV k j) F S x
end GaugeHistory
namespace PalomarChallenge.GaugeStatements.Moving
open Part8Draft Part9Draft Part10Draft
/-- Lifted record action -/ def recordUnitary (P: WindowOperator) (T: LinkOperator) : Operator (Fin 4 × Fin 4) := RecordLift.lift (linkPauliColumn P) T
/-- Record lift is unitary -/ theorem recordUnitary_unitary (P: WindowOperator) (hp: IsMatrixUnitary P) (T: LinkOperator) (ht: IsMatrixUnitary T) : IsMatrixUnitary (recordUnitary P T) := by sorry
/-- Record representation -/ def recordUnitaryHom (P: WindowOperator) (hp: IsMatrixUnitary P) : Matrix.unitaryGroup LinkIndex ℂ →* Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ := {
    toFun T := ⟨recordUnitary P T.val, recordUnitary_unitary P hp T.val ⟨Unitary.coe_star_mul_self T, Unitary.coe_mul_star_self T⟩⟩, map_one' := (by apply Subtype.ext; exact RecordLift.lift_one (linkPauliColumn P)),
    map_mul' T S := (by apply Subtype.ext; exact (RecordLift.lift_mul _ (linkPauliColumn_gram P hp) T.val S.val).symm) }
open Part8Draft Part9Draft Part10Draft
/-- Marked homomorphism -/ def pairHom (s: Fin 4) (hs: s ≠ 0) : Unit32 →* Matrix.unitaryGroup LinkIndex ℂ := {
    toFun G := ⟨RecordLift.lift (markedLinkColumn s) (markedLinkPair G), RecordLift.lift_unitary _ (markedLinkColumn_gram s hs) _ (markedLinkPair_unitary G)⟩,
    map_one' := (by apply Subtype.ext; change RecordLift.lift _ (markedLinkPair 1) = 1; rw [markedLinkPair_one,RecordLift.lift_one]),
    map_mul' G H := (by apply Subtype.ext; change RecordLift.lift _ (markedLinkPair (G*H)) = _ * _; rw [markedLinkPair_mul]; exact (RecordLift.lift_mul _ (markedLinkColumn_gram s hs) _ _).symm) }
open Part8Draft Part9Draft Part10Draft
/-- Double the window -/ def doubleWindow (U: WindowOperator) : LinkOperator := sourceLinkPair U U
/-- Closed pair -/ def closedPair (P: WindowOperator) (hp: IsMatrixUnitary P) (s: Fin 4) (hs: s ≠ 0) := (recordUnitaryHom P hp).comp (pairHom s hs)
open Part8Draft Part9Draft Part10Draft
/-- Matrix recording map -/ def matrixRecord (P: WindowOperator) (s: Fin 4) : Matrix32 →ₗ[ℂ] (RecordIndex → ℂ) := by sorry
/-- The image of each matrix fixes the entire linear map. -/ theorem matrixRecord_apply (P: WindowOperator) (s: Fin 4) (X: Matrix32) : matrixRecord P s X = linkRecordInclusion P *ᵥ vec (linkUpper (markedMatrix s X)) := by sorry
/-- Record adjoint action -/ def recordAdjoint (U: Matrix.unitaryGroup (Fin 4 × Fin 4) ℂ) : Matrix.unitaryGroup RecordIndex ℂ := ⟨barred U.val, PalomarChallenge.barred_unitary (U := U.val) ⟨Unitary.coe_star_mul_self U,Unitary.coe_mul_star_self U⟩⟩
/-- Apply record action -/ def applyRecord (P: WindowOperator) (hp: IsMatrixUnitary P) (s: Fin 4) (hs: s ≠ 0) (G: Unit32) : Matrix.unitaryGroup RecordIndex ℂ := recordAdjoint (closedPair P hp s hs G)
end PalomarChallenge.GaugeStatements.Moving
namespace PalomarChallenge.GaugeStatements.Matched
open Part8Draft Part9Draft Part10Draft
/-- Action detection -/ def DetectsAction (V: ParentDirections) : Prop := ∀ k j (s: Fin 4), s ≠ 0 → ∀ G: Unit32, (∀ X, act (typeSupport V k j) (markedMatrix s X) = markedMatrix s X → action32 G X = X) ↔ G ∈ representation32.ker
end PalomarChallenge.GaugeStatements.Matched
namespace PalomarChallenge.GaugeStatements.Moving
open Part8Draft Part9Draft Part10Draft
open Matched
/-- Generator detection -/ def DetectsGenerators (V: ParentDirections) : Prop := ∀ k j (s: Fin 4), s ≠ 0 → ∀ h: Generators32, (∀ X, act (typeSupport V k j) (markedMatrix s X) = markedMatrix s X → matrixRecord (V k j) s (generatorAction32 h X) = 0) ↔ h ∈ commonScalarGenerators
end PalomarChallenge.GaugeStatements.Moving
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
/-- Normalized positive linear functional -/ abbrev QState (B: Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] := {φ: B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b: B, 0 ≤ φ (star b * b)}
variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Infinite I]
/-- Realization of history and geometry -/ abbrev Trial (A B I: Type) [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] := (Σ H: Type, Machine A (QState B) H × H) × (ℕ → FiniteSupport I) × (ℕ → positionHilbert I → positionHilbert I) × (ParentDirections × EventRepresentation)
end PalomarChallenge.Uniqueness.Joint
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [Infinite I]
/-- A differing tensor entry has a separating event probe of weight one -/ theorem separating_probe (V: ParentDirections) (g: EventRepresentation) (h: FieldIdentity V g) (F: (k: ℕ) → Word k → (L: ℕ) → Word L → EventMatrix) (diff: F ≠ leafEinstein g) :
    ∃ (k: ℕ) (j: Word k) (L: ℕ) (η: Word L) (ρ: Operator (Word L × Copies SourceIndex 0)) (α β: Fin 4), let x := g.events k j L
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ eventWeight L 0 ρ x {x η} = 1 ∧ snapshotValue L 0 ρ x (fun u => (F k j L u α β: ℂ)) (x η) ≠
      snapshotValue L 0 ρ x (fun u => (leafSource V g k j L u α β: ℂ)) (x η) := by sorry
end PalomarChallenge.Uniqueness.Joint
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft
reset_aux_lemma_cache
/-- Closed ensemble realization -/ def EnsembleOrigin (V: ParentDirections) : Prop :=
    ∃ hV: UnitaryDirections V, BoundaryV2.ClosedEnsembleFrameFamily (recursiveBranchFrames V hV) ∧ (∀ k j, IsMatrixUnitary (closedDilation (V k j)) ∧
    (∑ μ, measurementEffect (V k j) μ) = 1 ∧ ∀ μ, dilationBlock (closedDilation (V k j)) μ 0 = recordedBlock (V k j) μ ∧
    BoundaryV2.frameWindowAlignment (recursiveBranchFrames V hV) (k+1) (wordSourceEquiv (k+1) (j,μ)) = childWindow V k j μ) ∧
    ∀ (S: Submodule ℂ (positionHilbert WindowIndex)) (i: WindowIndex), (∀ y ∈ S, y i = 0) → ∀ U: HSColumns WindowIndex ≃ₗᵢ[ℂ] HSColumns WindowIndex, ∃ direction: BoundaryV2.CompatibleCompletion S U → positionHilbert WindowIndex ≃ₗᵢ[ℂ] positionHilbert WindowIndex, (∀ X, (BoundaryV2.ensembleAction direction).symm (BoundaryV2.ensembleAction direction X) = X) ∧
    ∀ k j, ∃ s, direction s = BoundaryV2.matrixUnitaryDirection (V k j) (hV k j) ∧ (∀ X, (U.symm (s.val X)) i = direction s (X i)) ∧
    ∀ μ, BoundaryV2.derivedChildWindow (sourceWindowFamily V hV) k (wordSourceEquiv k j) μ = childWindow V k j μ
reset_aux_lemma_cache
/-- Identity and three Pauli superpositions -/ def probeInput (μ: Fin 4) : Operator (Fin 2) := if μ = 0 then 1 else ((Real.sqrt 2: ℂ)⁻¹) • (1 + Complex.I • pauli μ)
end PalomarChallenge.Uniqueness.Joint
namespace PalomarChallenge.Part9Draft.RecordGeometry
open Part8Draft
variable {U : WindowOperator}
/-- Coordinates reproduce effects -/ def Reproduces (U: WindowOperator) (x: Fin 4 → EventPoint) : Prop := ∀ i, (∑ μ, (x μ i: ℂ) • measurementEffect U μ) = measurementEffect U i
end PalomarChallenge.Part9Draft.RecordGeometry
namespace PalomarChallenge.Part9Draft.MeasurementRecovery
open Part8Draft
/-- Pauli matrix unit -/ def pauliUnit (i j: Fin 4) : WindowOperator := ((windowLeft i)ᴴ * pauliLine i)ᴴ * ((windowLeft j)ᴴ * pauliLine j)
/-- Temporal label -/ abbrev σt: Fin 4 := (Fin.last 0).castSucc.castSucc.castSucc
/-- First axis -/ abbrev σx: Fin 4 := (Fin.last 1).castSucc.castSucc
/-- Second axis -/ abbrev σy: Fin 4 := (Fin.last 2).castSucc
/-- Third axis -/ abbrev σz: Fin 4 := Fin.last 3
/-- Ordered tangent axes -/ def orderedAxes (a b: ℝ) : Fin 4 → WindowOperator := ![pauliLine σt, pauliUnit σt σz + pauliUnit σz σt, (-Complex.I) • pauliUnit σt σz + Complex.I • pauliUnit σz σt, (-1/(b: ℂ)) • pauliLine σt + ((a: ℂ)/b) • pauliLine σz]
end PalomarChallenge.Part9Draft.MeasurementRecovery
namespace PalomarChallenge.TransitionLift
variable {S T U A : Type}
/-- Free complex vector space -/ abbrev Formal (S: Type) := S →₀ ℂ
/-- Formal basis vector -/ def label (s: S) : Formal S := Finsupp.single s 1
/-- Successive updates. -/ def run (step : A → S → S) : List A → S → S | [] => id | a :: w => run step w ∘ step a
section Tables
variable {ι : Type} (X Y : S → Operator ι)
/-- Preserve all linear relations -/ def PreservesRelations: Prop := ∀ w: Formal S, Finsupp.linearCombination ℂ X w = 0 → Finsupp.linearCombination ℂ Y w = 0
variable [Fintype ι] [DecidableEq ι]
end Tables
section Histories
variable {ι : Type} [Fintype ι] (X : S → Operator ι)
variable [DecidableEq ι]
/-- Ordered update product -/ def product (D: A → Superoperator ι) : List A → Superoperator ι | [] => 1 | a :: w => product D w * D a
end Histories
end PalomarChallenge.TransitionLift
namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements
reset_aux_lemma_cache
/-- Positive unit quadrant -/ structure Arc where
  A: ℝ
  B: ℝ
  ha: 0 < A
  hb: 0 < B
  circle: A^2 + B^2 = 1
variable (p : Arc)
/-- Unit phase -/ def phase: unitary ℂ :=
  ⟨(p.A: ℂ) + p.B * Complex.I, by
    constructor <;> apply Complex.ext <;>
      norm_num [Complex.star_def] <;> nlinarith [p.circle]⟩
/-- First spatial tangent -/ def tangentX: BoundaryV2.BoundaryMatrix := !![0,0,0,1; 0,0,0,0; 0,0,0,0; 1,0,0,0]
/-- Second spatial tangent -/ def tangentY: BoundaryV2.BoundaryMatrix := !![0,0,0,-Complex.I; 0,0,0,0; 0,0,0,0; Complex.I,0,0,0]
/-- Tangent transport -/ def transport: Fin 4 → EventMatrix := ![1, !![1/p.A,0,0,-p.B/p.A; 0,-p.A,-p.B,0; 0,-p.B,p.A,0; p.B/p.A,0,0,-1/p.A], !![1/p.A,0,0,-p.B/p.A; 0,-p.A,p.B,0; 0,p.B,p.A,0; p.B/p.A,0,0,-1/p.A], 1]
/-- Four Pauli tangents -/ def tangentPauli (a: Fin 4) : BoundaryV2.BoundaryMatrix := ![Matrix.diagonal ![1,0,0,0], tangentX, tangentY, Matrix.diagonal ![-1/(p.B: ℂ),0,0,(p.A: ℂ)/p.B]] a
end PalomarChallenge.Part9Draft.ArcFamily
namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements SpatialDefectSource
variable (p : Arc)
/-- Constant parent family -/ def parent: ParentDirections := fun _ _ => windowBoundaryCoordinates.symm (BoundaryV2.spatialSwapParent (phase p))
/-- Tangent in Pauli basis -/ def tangentInPauli: EventPoint →ₗ[ℝ] BoundaryV2.BoundaryMatrix := { toFun x := ∑ a, (x a: ℝ) • (tangentPauli p) a, map_add' x y := (by simp [add_smul, Finset.sum_add_distrib]), map_smul' c x := (by simp [Finset.smul_sum, smul_smul]) }
/-- Tangent in window basis -/ def tangent: EventPoint →ₗ[ℝ] WindowOperator := (markedPauliCoordinates.symm.toAlgEquiv.toLinearMap.restrictScalars ℝ).comp (tangentInPauli p)
end PalomarChallenge.Part9Draft.ArcFamily
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
reset_aux_lemma_cache
/-- Ensemble, effect and conditional density identities -/ def ClosedMeasurement (V: ParentDirections) : Prop :=
    EnsembleOrigin V ∧ (∀ k j μ, measurementEffect (V k j) μ = (V k j)ᴴ * pauliLine μ * V k j ∧ (measurementEffect (V k j) μ).PosSemidef ∧
    IsProjection (measurementEffect (V k j) μ)) ∧ ∀ k j n, (Omega V k j n).PosSemidef ∧ (Omega V k j n).trace = 1 ∧ (Omega V k j n).rank = 1 ∧ (∑ η, historyWeight V k j n η) = 1 ∧
    ∀ η: Word n, 0 ≤ historyWeight V k j n η ∧ (∑ μ: Fin 4, historyWeight V k j (n+1) (η,μ)) = historyWeight V k j n η ∧
    omegaBlock V k j n η η = (historyWeight V k j n η: ℂ) • pauliLine 0 ∧ (0 < historyWeight V k j n η → conditionalRecord V k j n η = pauliLine 0)
end PalomarChallenge.Uniqueness.Joint
namespace PalomarChallenge.Part9Draft.MeasurementRecovery
open Part8Draft ArcFamily
/-- Recover axes from a window -/ def readAxes (U: WindowOperator) := let z := Matrix.trace (pauliUnit σx σy * U); orderedAxes z.re z.im
end PalomarChallenge.Part9Draft.MeasurementRecovery
section
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
namespace PalomarChallenge.Uniqueness.Joint
open ResponseHistory TransitionLift Part9Draft Part9Draft.ArcFamily
variable {A B : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
/-! ## Universality -/
/-- Every history has an update representation. Reachability and separation force a unique relabelling. Linear relations control finite matrix realizations -/ theorem representation_chain (S: Type*) (f: List A → {φ: B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b: B, 0 ≤ φ (star b * b)}) : let Ω := {φ: B →ₗ[ℂ] ℂ // φ 1 = 1 ∧ ∀ b: B, 0 ≤ φ (star b * b)}
    (∃ step: List A × Ω → A → List A × Ω, (Machine.mk Prod.snd step).answer ([],f []) = f) ∧
    (canonical f).answer (point f []) = f ∧ (canonical f).Reachable (point f []) ∧ (canonical f).Separated ∧ (∀ (N: Machine A Ω S) (r: S), N.Reachable r → N.Separated →
      (N.answer r = f ↔ ∃! e, N.Relabels (canonical f) r (point f []) e)) ∧ (∀ a: A, ∃! L: Formal (ResponseHistory.State f) →ₗ[ℂ] Formal (ResponseHistory.State f),
      ∀ j, L (label (point f j)) = label (point f (j ++ [a]))) ∧ ∀ {ι: Type} [Fintype ι] [DecidableEq ι] (X: ResponseHistory.State f → Operator ι),
      (∃! D: A → Superoperator ι, ∀ j w: List A, act (product D w) (X (point f j)) = X (point f (j ++ w))) ↔
      ∀ a, PreservesRelations X (fun s => X ((canonical f).step s a)) ∧ Submodule.span ℂ (Set.range X) = ⊤ := by sorry
end PalomarChallenge.Uniqueness.Joint
end
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft
variable {L : ℕ}
/-- Equal responses on every event probe -/ def AgreeOnEvents (x: EventQuery L) (F G: Word L → EventMatrix) : Prop := ∀ (m: ℕ) (ρ: Operator (Word L × Copies SourceIndex m)), ρ.PosSemidef → ρ.trace = 1 → ∀ p: EventPoint, 0 < (eventWeight L m ρ x {p}).re → ∀ α β: Fin 4, snapshotValue L m ρ x (fun η => (F η α β: ℂ)) p = snapshotValue L m ρ x (fun η => (G η α β: ℂ)) p
end PalomarChallenge.Uniqueness
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft Part10Draft GaugeStatements Part9Draft.ArcFamily
open Part9Draft.MeasurementRecovery
open Part9Draft.RecordGeometry
variable (P : (k : ℕ) → Word k → Arc)
/-- Parents from the table -/ def rowParents: ParentDirections := fun k j => parent (P k j) k j
/-- Geometry from the table -/ def rowGeometry: EventRepresentation := rootedRepresentation (fun k j => transport (P k j)) (fun k j => tangent (P k j))
/-- Window loops intertwine tangent loops -/ def LoopTest: Prop := ∀ k j μ ν v, act (barred (successiveWindowLoop (rowParents P) k j μ ν)) (tangent (P k j) v) = tangent (P k j) (tangentLoop (rowGeometry P) k j μ ν *ᵥ v)
end PalomarChallenge.Uniqueness
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily
reset_aux_lemma_cache
/-! ## Recovery from coherent recordings -/
/-- Equal output densities on four coherent inputs -/ def SameProbes (V W: WindowOperator) : Prop := ∀ μ, closedColumn V * normalizedCorner (probeInput μ) * (closedColumn V)ᴴ = closedColumn W * normalizedCorner (probeInput μ) * (closedColumn W)ᴴ
/-- Unitary windows agree on probes exactly up to phase -/ theorem probe_phase_iff (V W: WindowOperator) (hv: IsMatrixUnitary V) (hw: IsMatrixUnitary W) : SameProbes V W ↔ ∃ c: ℂ, star c * c = 1 ∧ V = c • W := by sorry
/-- Four probes determine every state and observable response -/ theorem probe_states_iff (V W: WindowOperator) (hv: IsMatrixUnitary V) (hw: IsMatrixUnitary W) : SameProbes V W ↔
    ∀ (ω: QState (Operator WindowIndex)) (X: Operator (Fin 4 × WindowIndex)), ω.val ((closedColumn V)ᴴ * X * closedColumn V) = ω.val ((closedColumn W)ᴴ * X * closedColumn W) := by sorry
/-- Remove the temporal phase -/ def alignedParent (V: WindowOperator) : WindowOperator := star (markedPauliCoordinates V 0 0) • V
/-- Probe agreement fixes the aligned parent -/ theorem probe_recovery (p: Arc) (V: WindowOperator) (hv: IsMatrixUnitary V) : SameProbes V (parent p 0 ()) ↔ alignedParent V = parent p 0 () := by sorry
/-- Relative entry conditions -/ def RecordingPattern (V: WindowOperator) : Prop :=
  let M := markedPauliCoordinates V
  let r := fun i j => star (M 0 0) * M i j
  (r 0 0).re = 1 ∧ (r 1 2).re = 1 ∧ (r 3 3).re = 1 ∧ 0 < (r 2 1).re ∧ 0 < (r 2 1).im
/-- These entries characterize a unique arc parameter -/ theorem recording_pattern_iff (V: WindowOperator) (hv: IsMatrixUnitary V) : RecordingPattern V ↔ ∃! p: Arc, SameProbes V (parent p 0 ()) := by sorry
end PalomarChallenge.Uniqueness.Joint
namespace PalomarChallenge.Part9Draft.ParentRecovery
open Part8Draft ArcFamily
reset_aux_lemma_cache
/-- Stacked window blocks -/ abbrev Column := Matrix (Fin 4 × WindowIndex) WindowIndex ℂ
/-- One output block -/ def block (C: Column) (μ: Fin 4) : WindowOperator := fun a b => C (μ,a) b
/-- Reassemble parent -/ def assemble (K: Fin 4 → WindowOperator) : WindowOperator := ∑ μ: Fin 4, windowLeft μ * K μ
/-- Recover parent from blocks -/ def decode (C: Column) : WindowOperator := assemble (block C)
/-- Column of arc parent -/ def column (p: Arc) : Column := closedColumn (parent p 0 ())
/-- Read the complex phase -/ def phaseReading (C: Column) : ℂ := BoundaryV2.adjointAction BoundaryV2.windowPauliFrameᴴ (windowBoundaryCoordinates (decode C)) 2 1
end PalomarChallenge.Part9Draft.ParentRecovery
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily
open GaugeStatements.Moving
reset_aux_lemma_cache
/-- Marked rectangular representation -/ def MarkedRepresentation (D: Submodule ℂ WindowOperator) : Prop := (∃ e: D ≃ₗ[ℂ] Matrix32, ∀ X Y, pairing X.val Y.val = pairing32 (e X) (e Y)) ∧ ∀ e: D ≃ₗ[ℂ] Matrix32, ∃ ρ: Unit32 →* (D ≃ₗ[ℂ] D), (∀ G X, e (ρ G X) = action32 G (e X)) ∧ (∀ σ: Unit32 →* (D ≃ₗ[ℂ] D), (∀ G X, e (σ G X) = action32 G (e X)) → σ = ρ) ∧ ρ.ker = representation32.ker ∧ Nonempty (ρ.range ≃* (SMProduct ⧸ smRepresentation.ker))
/-- Particle actions along histories -/ def ActionsAlongHistories (V: ParentDirections) (hV: UnitaryDirections V) (g: EventRepresentation) : Prop :=
  (∀ (s: Fin 4) (hs: s ≠ 0) (G: Unit32),
    let T := (pairHom s hs G).val
    (∀ X, act (barred T) (linkUpper (markedMatrix s X)) = linkUpper (markedMatrix s (action32 G X))) ∧ (∀ X, act (barred T) (linkLower (markedMatrix s X)ᴴ) = linkLower (markedMatrix s (action32 G X))ᴴ) ∧ ∀ k j,
    let B := fun i => adjointAction T (doubleWindow (childWindow V k j i))
    let C := linkRecordInclusion (V k j)
    let S := applyRecord (V k j) (hV k j) s hs G
    S.val * C = C * barred T ∧ (∀ d (l: Word d) n, GaugeHistory.RecordedMatch V hV k j S (barred T) (g.events d l n)) ∧ (∀ X, S.val *ᵥ matrixRecord (V k j) s X = matrixRecord (V k j) s (action32 G X)) ∧ ∀ μ ν X,
    C *ᵥ vec (act (plaquetteDefect (B μ) (B ν)) (linkUpper (markedMatrix s (action32 G X)))) = S.val *ᵥ (C *ᵥ vec (linkUpper (act (windowDefect V k j μ ν) (markedMatrix s X))))) ∧ ∀ h: Generators32, ∃ γ: Multiplicative ℝ →* Unit32, ∀ k j
    (s: Fin 4) (hs: s ≠ 0) (X: Matrix32), HasDerivAt (fun t: ℝ => (applyRecord (V k j) (hV k j) s hs (γ (Multiplicative.ofAdd t))).val *ᵥ matrixRecord (V k j) s X) (matrixRecord (V k j) s (generatorAction32 h X)) 0
/-- Transport of charge -/ def ChargeAlongHistories (V: ParentDirections) : Prop :=
    (∀ k j u, relativeRecordAction u * linkRecordInclusion (V k j) = linkRecordInclusion (V k j) * relativeLinkAction u) ∧
    (∀ k j μ u, Commute (relativeLinkAction u) (linkStep V k j μ)) ∧ (∀ k j u, IsNeutral V k j (relativeLinkAction u) ∧
    ∀ N, IsNeutral V k j N → Commute (relativeLinkAction u) N) ∧ (∀ u X, act (relativeLinkAction u) (linkUpper X) = linkUpper ((u: ℂ) • X) ∧
    act (relativeLinkAction u) (linkLower Xᴴ) = linkLower (((u: ℂ) • X)ᴴ)) ∧
    HasDerivAt (fun t: ℝ => relativeLinkAction (GaugeStatements.phase t)) (Complex.I • relativeLinkCharge) 0 ∧ relativeLinkCharge.IsHermitian ∧
    ∀ k j (c: TypeAt V k j), Commute relativeLinkCharge (linkedType c.val) ∧ (∀ y: ℝ, ∃! P: LinkAction, IsProjection P ∧
    ∀ x: (LinkIndex × LinkIndex) → ℂ, P *ᵥ x = x ↔ linkedType c.val *ᵥ x = x ∧ relativeLinkCharge *ᵥ x = (y: ℂ) • x) ∧ ∃! d: TypeAt V k j, d.val = conjugateProjection c.val ∧
    c.val = conjugateProjection d.val ∧ sectorQuadratic V k j d = sectorQuadratic V k j c ∧
    ∀ X (y: ℝ), act (linkedType c.val) X = X → act relativeLinkCharge X = (y: ℂ) • X → act (linkedType d.val) Xᴴ = Xᴴ ∧ act relativeLinkCharge Xᴴ = (-y: ℂ) • Xᴴ
/-- Sector, kernel and generator conditions -/ def ParticlePackage (P: (k: ℕ) → Word k → Arc) : Prop :=
  let V := rowParents P
  CanonicalDefectDecomposition V ∧ Matched.DetectsAction V ∧ DetectsGenerators V ∧ (∀ k j, defectSpace V k j = ⊤ ∧ ∀ s: Fin 4, s ≠ 0 → MarkedComplete V k j s ∧ MarkedRepresentation (markedCompression (defectSpace V k j) s)) ∧
  Nonempty (Faithful32 ≃* (SMProduct ⧸ smRepresentation.ker)) ∧ Nonempty (smRepresentation.ker ≃* Multiplicative (ZMod 6)) ∧ Module.finrank ℝ (hermitianTrace (ι := Fin 3)).ker = 8 ∧ Module.finrank ℝ (hermitianTrace (ι := Fin 2)).ker = 3 ∧
  Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1 ∧ ChargeAlongHistories V ∧ ∃ hV: UnitaryDirections V, ActionsAlongHistories V hV (rowGeometry P)
end PalomarChallenge.Uniqueness.Joint
namespace PalomarChallenge.Uniqueness
open Part8Draft Part9Draft
variable {L : ℕ}
/-- All event probes distinguish tensors even when several words represent one event -/ theorem agreeOnEvents_iff (x: EventQuery L) (F G: Word L → EventMatrix) : AgreeOnEvents x F G ↔ F = G := by sorry
end PalomarChallenge.Uniqueness
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery
reset_aux_lemma_cache
/-- Two tables coincide exactly when their inverse phase readings agree at every word -/ theorem reciprocal_table_iff (P Q: (k: ℕ) → Word k → Arc) : (∀ k j, (phaseReading (column (Q k j)))⁻¹ = (phaseReading (column (P k j)))⁻¹) ↔ Q = P := by sorry
/-- Support updates -/ def Advances {I: Type} [Infinite I] (S: ℕ → FiniteSupport I) (move: ℕ → positionHilbert I → positionHilbert I) : Prop := (S 0).space = initialSupport I ∧ ∃ r: ∀ k, SupportAdvance (S k), (∀ k x, (r k).direction x = move k x) ∧ ∀ k, (S (k+1)).space = forwardSupport (S k).space (r k).direction
/-- Four-way refinement -/ def FourWay {I: Type} [Infinite I] (S: ℕ → FiniteSupport I) (move: ℕ → positionHilbert I → positionHilbert I) (V: ParentDirections) : Prop := Advances S move ∧ (∀ k, Module.finrank ℂ (S k).space = 2^k ∧ Module.finrank ℂ (Module.End ℂ (S k).space) = 4^k) ∧ AmbientWindowRealization I S V ∧ Matched.AllRecordUnitaries I S ∧ ∀ k j μ, alignedChild V k j μ = PalomarChallenge.liftWindow k (childWindow V k j μ)
/-- Parents, geometry and tensor -/ abbrev Output := (ParentDirections × EventRepresentation) × ((k: ℕ) → Word k → (L: ℕ) → Word L → EventMatrix)
/-- Output from the table -/ def decoded (P: (k: ℕ) → Word k → Arc) : Output := ((rowParents P,rowGeometry P),leafEinstein (rowGeometry P))
/-- Field identity, sectors and action tests -/ def Coupled (P: (k: ℕ) → Word k → Arc) : Prop :=
  let V := rowParents P
  let g := rowGeometry P
  LoopTest P ∧ FieldIdentity V g ∧ CanonicalDefectDecomposition V ∧ Matched.DetectsAction V ∧ Moving.DetectsGenerators V ∧ (∀ k j L (a κ: Word L → ℝ), AgreeOnEvents (g.events k j L)
      (fun η => leafRicci g k j L η - (a η * leafScalar g k j L η) • leafMetric g k j L η) (fun η => κ η • leafSource V g k j L η) ↔ ∀ η, a η = 1/2 ∧ κ η = 1) ∧ (∀ k j L m (ρ: Operator (Word L × Copies SourceIndex m)) (D: Set EventPoint) (α β: Fin 4),
    eventNumerator L m ρ (g.events k j L) (fun η => (leafEinstein g k j L η α β: ℂ)) D = eventNumerator L m ρ (g.events k j L) (fun η => (leafSource V g k j L η α β: ℂ)) D)
end PalomarChallenge.Uniqueness.Joint
namespace PalomarChallenge.Part9Draft.ExclusionChain
open Part8Draft ArcFamily RecordGeometry MeasurementRecovery
/-- Column at each word -/ abbrev Data := (k: ℕ) → Word k → ParentRecovery.Column
/-- Family of recorded columns -/ def columns (V: ParentDirections) : Data := fun k j => closedColumn (V k j)
/-- Unitary and geometric fit -/ structure Fits (C: Data) (V: ParentDirections) (g: EventRepresentation) : Prop where
  unitary: UnitaryDirections V
  data: columns V = C
  geometry: RealizesGeometry V g
  readings: ∀ k j, Reproduces (V k j) (fun μ => g.events k j 1 ((),μ))
  axes: ∀ k j v, g.tangent k j v = ∑ i, (v i: ℂ) • readAxes (V k j) i
variable {C : Data} {U V : ParentDirections} {g h : EventRepresentation}
end PalomarChallenge.Part9Draft.ExclusionChain
namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements ResponseHistory
open Part9Draft.ArcFamily Part9Draft.ParentRecovery Part9Draft.ExclusionChain
reset_aux_lemma_cache
/-! ## Uniqueness for a given history and recording -/
/-- Parents after phase alignment -/ def alignedDirections (V: ParentDirections) : ParentDirections := fun k j => alignedParent (V k j)
variable {A B I : Type} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
/-- Phase-aligned trial -/ def alignedTrial (t: Trial A B I) : Trial A B I := (t.1,t.2.1,t.2.2.1,alignedDirections t.2.2.2.1,t.2.2.2.2)
variable [Infinite I] {D : Type*} (f : List A → QState B) (W : ParentDirections)
/-- Match history and probes -/ def ProbeImplementation (t: Trial A B I) : Prop :=
  let V := t.2.2.2.1
  t.1.2.1.answer t.1.2.2 = f ∧ Advances t.2.1 t.2.2.1 ∧ UnitaryDirections V ∧ (∀ k j, SameProbes (V k j) (W k j)) ∧ Fits (columns (alignedDirections V)) (alignedDirections V) t.2.2.2.2
variable (Solves : D → Prop) (present : D → Trial A B I) (F : D → (k : ℕ) → Word k → (L : ℕ) → Word L → EventMatrix)
/-- Nonempty solution set with agreement for every solution -/ def RecordingAccepted: Prop := (∃ d, Solves d) ∧ UnitaryDirections W ∧ (∀ k j, RecordingPattern (W k j)) ∧ ∀ d, Solves d → ProbeImplementation f W (present d) ∧ ∀ k j L, AgreeOnEvents ((present d).2.2.2.2.events k j L) (F d k j L) (leafSource (alignedDirections (present d).2.2.2.1) (present d).2.2.2.2 k j L)
/-- Unitary, relative entry and ordered geometry tests -/ def RecordingDomain: Prop := UnitaryDirections W ∧ (∀ k j, RecordingPattern (W k j)) ∧ ∃ g, Fits (columns (alignedDirections W)) (alignedDirections W) g
/-- The domain is equivalent to closure and a unique compatible table -/ theorem recording_table_iff :
    RecordingDomain W ↔ ClosedMeasurement W ∧
    ∃! P, (∀ k j, SameProbes (W k j) (rowParents P k j)) ∧ LoopTest P := by sorry
/-- Original families satisfy the domain tests -/ theorem original_recording (p: Arc) : RecordingDomain (parent p) := by sorry
/-- Equal coherent data preserve acceptance of every law -/ theorem recording_invariance (V: ParentDirections) (hv: UnitaryDirections V) (hw: UnitaryDirections W) (h: ∀ k j, SameProbes (V k j) (W k j)) : RecordingAccepted f V Solves present F ↔ RecordingAccepted f W Solves present F := by sorry
/-- Every admissible recording has a realization -/ theorem domain_implementation (I: Type) [Infinite I] (h: RecordingDomain W) : ∃ t: Trial A B I, ProbeImplementation f W t := by sorry
/-- Common coupled predictions for every accepted law, with at least one realization -/ def CommonImage.{v} (I: Type) [Infinite I] (P: (k: ℕ) → Word k → Arc) : Prop :=
  (∀ k j (ω: QState (Operator WindowIndex)) (X: Operator (Fin 4 × WindowIndex)), ω.val ((closedColumn (W k j))ᴴ * X * closedColumn (W k j)) =
    ω.val ((closedColumn (rowParents P k j))ᴴ * X * closedColumn (rowParents P k j))) ∧ Coupled P ∧ ParticlePackage P ∧ (∀ Q, (∀ k j, (phaseReading (column (Q k j)))⁻¹ =
      (phaseReading (column (P k j)))⁻¹) ↔ decoded Q = decoded P) ∧ (∃ t: Trial A B I, ProbeImplementation f W t) ∧ ∀ (E: Type v) (S: E → Prop) (t: E → Trial A B I)
    (G: E → (k: ℕ) → Word k → (L: ℕ) → Word L → EventMatrix), RecordingAccepted f W S t G ↔ (∃ d, S d) ∧ ∀ d, S d → ProbeImplementation f W (t d) ∧
      FourWay (t d).2.1 (t d).2.2.1 (rowParents P) ∧ ((alignedTrial (t d)).2.2.2,G d) = decoded P
/-- For fixed data, the domain holds exactly when measurement closes and one unique table supplies the common image -/ theorem recording_uniqueness.{v} (I: Type) [Infinite I] :
    RecordingDomain W ↔ ClosedMeasurement W ∧ ∃! P, CommonImage.{v} f W I P := by sorry
end PalomarChallenge.Uniqueness.Joint
end
