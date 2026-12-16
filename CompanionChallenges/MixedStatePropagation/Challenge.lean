module
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup
@[expose] public section

/-!
# Mixed-state propagation in relational quantum frames

The problem is to determine how the orthogonal defect counts of a mixed state
change under a frame advance. The accompanying README explains the operators.
This statement uses the declaration names of the proofs in the root Solution module.
-/

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## Histories and comparison through a shared root -/

namespace BoundaryV2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex matrix on a finite basis. -/
abbrev Operator (ι : Type*) := Matrix ι ι ℂ

/-- A linear map on matrices in the matrix-unit basis. -/
abbrev Superoperator (ι : Type*) := Matrix (ι × ι) (ι × ι) ℂ

/-- The coefficient of a matrix at a pair of indices. -/
def vec (X : Operator ι) (α : ι × ι) : ℂ := X α.1 α.2

/-- Application of a superoperator to a matrix. -/
def act (S : Superoperator ι) (X : Operator ι) : Operator ι :=
  fun a b => (S *ᵥ vec X) (a, b)

/-- The map sending X to A X B. -/
def twoSided (A B : Operator ι) : Superoperator ι := A ⊗ₖ Bᵀ

/-- Left multiplication by a window matrix. -/
def leftAction (V : Operator ι) : Superoperator ι := twoSided V 1

/-- Outer product of the two vectorized matrices. -/
def rawOuter (A B : Operator ι) : Superoperator ι :=
  Matrix.vecMulVec (vec A) (star (vec B))

/-- The matrix unit in row a and column b. -/
def E (a b : ι) : Operator ι := Matrix.single a b 1

/-- Conjugation of X by U and its adjoint. -/
def adjointAction (U X : Matrix ι ι ℂ) : Matrix ι ι ℂ := U * X * Uᴴ

/-- Both products of U with its adjoint are the identity. -/
def IsMatrixUnitary (U : Matrix ι ι ℂ) : Prop :=
  Uᴴ * U = 1 ∧ U * Uᴴ = 1

/-- The matrix representing conjugation by U. -/
def barredUnitary (U : Matrix ι ι ℂ) : Superoperator ι :=
  twoSided U Uᴴ

/-- The loop comparing the two orders of applying A and B. -/
def matrixPlaquette (A B : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  A * B * Aᴴ * Bᴴ

/-- The four indices of the window basis. -/
abbrev WindowIndex := Fin 2 × Fin 2

/-- An operator on the four-dimensional window. -/
abbrev WindowOperator := Superoperator (Fin 2)

/-- The identity and three Pauli matrices in branch order. -/
def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![1, !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

/-- A length-k history of four possible outcomes per measurement. -/
def Word : ℕ → Type
  | 0 => Unit
  | k+1 => Word k × Fin 4

/-- The finite enumeration of histories of a fixed length. -/
instance wordFintype : (k : ℕ) → Fintype (Word k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := wordFintype k; inferInstanceAs (Fintype (Word k × Fin 4))

/-- Histories agree exactly when their successive outcomes agree. -/
instance wordDecidable : (k : ℕ) → DecidableEq (Word k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k+1 => letI := wordDecidable k; inferInstanceAs (DecidableEq (Word k × Fin 4))

theorem word_card (k : ℕ) : Fintype.card (Word k) = 4^k := by sorry

/-- Separation of a history into a prefix and a continuation. -/
def splitWord (k : ℕ) : (n : ℕ) → Word (k+n) ≃ Word k × Word n
  | 0 => { toFun := fun w => (w,()), invFun := Prod.fst, left_inv := fun _ => rfl,
           right_inv := fun ⟨_,()⟩ => rfl }
  | n+1 => ((splitWord k n).prodCongr (Equiv.refl (Fin 4))).trans (Equiv.prodAssoc _ _ _)

/-- The completed history obtained by appending eta to j. -/
def futureLeaf (k depth : ℕ) (j : Word k) (eta : Word depth) : Word (k + depth) :=
  (splitWord k depth).symm (j, eta)

/-- The Pauli action associated with one outcome. -/
def windowBranch (μ : Fin 4) : WindowOperator := leftAction (pauli μ)

/-- One unitary window for each finite history. -/
structure WindowUnitaryFamily where
  value : (k : ℕ) → Word k → WindowOperator
  unitary : ∀ k w, IsMatrixUnitary (value k w)

/-- The child action obtained by conjugating the parent by a branch action. -/
def derivedChildWindow (W : WindowUnitaryFamily)
    (k : ℕ) (w : Word k) (μ : Fin 4) : WindowOperator :=
  windowBranch μ * W.value k w * (windowBranch μ)ᴴ

/-- The product of child actions along the continuation from a root. -/
def sharedRootWindowTransport (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) : (depth : ℕ) → Word depth → WindowOperator
  | 0, _ => 1
  | Nat.succ depth, (eta, mu) =>
      derivedChildWindow W (k + depth) (futureLeaf k depth j eta) mu *
        sharedRootWindowTransport W k j depth eta

theorem sharedRootWindowTransport_unitary
    (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    ∀ (depth : ℕ) (eta : Word depth),
      IsMatrixUnitary (sharedRootWindowTransport W k j depth eta) := by sorry

theorem sharedRootWindow_comparison
    (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (sourceDepth targetDepth : ℕ)
    (ell : Word sourceDepth) (j : Word targetDepth) (X : WindowOperator) :
    adjointAction
        (sharedRootWindowTransport W k r targetDepth j *
          (sharedRootWindowTransport W k r sourceDepth ell)ᴴ)
        (adjointAction (sharedRootWindowTransport W k r sourceDepth ell) X) =
      adjointAction (sharedRootWindowTransport W k r targetDepth j) X := by sorry

end BoundaryV2

/-! ## Tree distance and Pauli–Fourier coordinates -/

namespace BoundaryV2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A history whose length may vary. -/
abbrev BranchWord := List (Fin 4)

/-- The number of edges between two histories through their common prefix. -/
def treeEdgeDistance : BranchWord → BranchWord → ℕ
  | [], b => b.length
  | a, [] => a.length
  | x :: a, y :: b =>
      if x = y then treeEdgeDistance a b else (x :: a).length + (y :: b).length

/-- The four real coordinates of an event. -/
abbrev EventPoint := Fin 4 → ℝ

/-- The sign obtained by commuting two Pauli matrices. -/
def pauliFourierCharacter (s eta : Fin 4) : ℝ :=
  if s = 0 ∨ eta = 0 ∨ s = eta then 1 else -1

theorem pauliFourierCharacter_eq_normalizedTrace (s eta : Fin 4) :
    (pauliFourierCharacter s eta : ℂ) =
      (2 : ℂ)⁻¹ * Matrix.trace
        ((pauli eta)ᴴ * pauli s * pauli eta * (pauli s)ᴴ) := by sorry

/-- The product of Pauli signs over the letters of two words. -/
def pauliFourierKernel : (depth : ℕ) → Word depth → Word depth → ℝ
  | 0, _, _ => 1
  | Nat.succ depth, (s, sigma), (eta, mu) =>
      pauliFourierKernel depth s eta * pauliFourierCharacter sigma mu

theorem pauliFourierKernel_orthogonality :
    ∀ (depth : ℕ) (s r : Word depth),
      ∑ eta : Word depth,
          pauliFourierKernel depth s eta * pauliFourierKernel depth r eta =
        if s = r then (4 ^ depth : ℝ) else 0 := by sorry

/-- Real expansion coefficients for each of the four coordinates. -/
abbrev PauliFourierAmplitude (depth : ℕ) := Fin 4 → Word depth → ℝ

/-- Evaluation of each coordinate expansion at a continuation. -/
def pauliFourierEventPosition (depth : ℕ)
    (a : PauliFourierAmplitude depth) (eta : Word depth) : EventPoint :=
  fun alpha => ∑ s : Word depth,
    a alpha s * pauliFourierKernel depth s eta

/-- The normalized transform of an event coordinate. -/
def pauliFourierCoefficient (depth : ℕ)
    (x : Word depth → EventPoint) : PauliFourierAmplitude depth :=
  fun alpha s => (4 ^ depth : ℝ)⁻¹ *
    ∑ eta : Word depth, x eta alpha * pauliFourierKernel depth s eta

theorem pauliFourier_reconstructs_eventMap
    (depth : ℕ) (x : Word depth → EventPoint) :
    pauliFourierEventPosition depth (pauliFourierCoefficient depth x) = x := by sorry

/-- One event coordinate as a diagonal observable on the history basis. -/
def coordinateObservable (x : ι → EventPoint) (α : Fin 4) : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (x i α : ℂ)

/-- The complex indicator of a region of event space. -/
noncomputable def eventIndicator (M : Set EventPoint) (p : EventPoint) : ℂ := by
  classical
  exact if p ∈ M then 1 else 0

/-- The projection onto all histories whose event lies in M. -/
noncomputable def eventProjector (x : ι → EventPoint) (M : Set EventPoint) :
    Matrix ι ι ℂ :=
  Matrix.diagonal fun i => eventIndicator M (x i)

/-- The finite image of a coordinate map. -/
noncomputable def eventSupport (x : ι → EventPoint) : Finset EventPoint := by
  classical
  exact Finset.univ.image x

/-- The regional projection for a Pauli–Fourier coordinate expansion. -/
noncomputable def pauliFourierEventProjector (depth : ℕ)
    (a : PauliFourierAmplitude depth) (M : Set EventPoint) :
    Matrix (Word depth) (Word depth) ℂ :=
  eventProjector (pauliFourierEventPosition depth a) M

theorem pauliFourierEventProjector_idempotent
    (depth : ℕ) (a : PauliFourierAmplitude depth) (M : Set EventPoint) :
    pauliFourierEventProjector depth a M *
        pauliFourierEventProjector depth a M =
      pauliFourierEventProjector depth a M := by sorry

end BoundaryV2

namespace PartVParticleTreeDistance
open BoundaryV2

/-- A fixed-length history in chronological list order. -/
def wordList : (n : ℕ) → Word n → BranchWord
  | 0, _ => []
  | n+1, (i,μ) => wordList n i ++ [μ]

/-- The signed change of distance to i after appending μ to j. -/
def change (j i : BranchWord) (μ : Fin 4) : ℤ :=
  (treeEdgeDistance (j++[μ]) i:ℤ)-(treeEdgeDistance j i:ℤ)

theorem change_cases (j i : BranchWord) (μ : Fin 4) :
    change j i μ=1 ∨ change j i μ = -1 := by sorry

/-- Tree distance from j as a diagonal observable. -/
def distance (j : BranchWord) (n : ℕ) : Operator (Word n) :=
  Matrix.diagonal fun i => (treeEdgeDistance j (wordList n i):ℂ)

/-- The new distance observable less the previous one. -/
def increment (j : BranchWord) (μ : Fin 4) (n : ℕ) : Operator (Word n) :=
  distance (j++[μ]) n-distance j n

theorem increment_square (j : BranchWord) (μ : Fin 4) (n : ℕ) :
    increment j μ n*increment j μ n=1 := by sorry

end PartVParticleTreeDistance

/-! ## Defects and the central projections of a window -/

namespace ChallengeIV
open BoundaryV2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A basis index of a boundary window. -/
abbrev Index := WindowIndex

/-- Matrices acting on a single window. -/
abbrev M := WindowOperator

/-- Endomorphisms of the space of window matrices. -/
abbrev EndM := Superoperator Index

/-- Unitary transformations on a window. -/
abbrev U4 := Matrix.unitaryGroup Index ℂ

/-- An unordered pair of distinct outcomes in increasing order. -/
abbrev Face := {p : Fin 4 × Fin 4 // p.1 < p.2}

/-- A branch action derived from the common parent V. -/
def child (V : U4) (μ : Fin 4) : M :=
  windowBranch μ * (V : M) * (windowBranch μ)ᴴ

/-- The loop comparing the two orders of the child actions. -/
def plaquette (V : U4) (μ ν : Fin 4) : M := matrixPlaquette (child V μ) (child V ν)

/-- The change of a matrix under conjugation around a loop. -/
def defect (V : U4) (μ ν : Fin 4) : EndM := barredUnitary (plaquette V μ ν) - 1

/-- The family of defects for ordered pairs of branches. -/
def allDefects (V : U4) (p : Fin 4 × Fin 4) : EndM := defect V p.1 p.2

/-- All matrices produced by the given defects. -/
def defectImages {κ : Type*} (D : κ → EndM) : Set M :=
  {Y | ∃ a X, Y = act (D a) X}

/-- The complex linear span of the defect images. -/
def defectSeed {κ : Type*} (D : κ → EndM) : Submodule ℂ M :=
  Submodule.span ℂ (defectImages D)

/-- Closure under the products X Yᴴ Z. -/
def IsTernaryClosed (E : Submodule ℂ M) : Prop :=
  ∀ ⦃X Y Z : M⦄, X ∈ E → Y ∈ E → Z ∈ E → X * Yᴴ * Z ∈ E

/-- Ternary closed subspaces containing the seed. -/
def ternaryCandidates (S : Submodule ℂ M) :
    Set (Submodule ℂ M) :=
  {E | S ≤ E ∧ IsTernaryClosed E}

/-- The smallest such closed subspace. -/
def ternaryHull (S : Submodule ℂ M) : Submodule ℂ M :=
  sInf (ternaryCandidates S)

/-- The ternary hull of the span of all defect images. -/
def completeDefectBimodule {κ : Type*} (D : κ → EndM) :
    Submodule ℂ M :=
  ternaryHull (defectSeed D)

/-- The diagonal projection selecting one eigenvalue. -/
def diagonalSpectralProjector {ι : Type*} [DecidableEq ι]
    (eigenvalue : ι → ℝ) (lambda : ℝ) : Operator ι :=
  Matrix.diagonal fun i => if eigenvalue i = lambda then 1 else 0

/-- The projection onto an eigenspace of a Hermitian matrix. -/
def hermitianSpectralProjector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Operator ι} (hA : A.IsHermitian) (lambda : ℝ) : Operator ι :=
  (hA.eigenvectorUnitary : Operator ι) *
    diagonalSpectralProjector hA.eigenvalues lambda *
    (hA.eigenvectorUnitary : Operator ι)ᴴ

/-- Sum of X Xᴴ over the matrix-unit images of one face defect. -/
def faceLeftGram (V : U4) (p : Face) : M :=
  ∑ a : Index × Index, let X := act (defect V p.val.1 p.val.2) (E a.1 a.2); X*Xᴴ

theorem faceLeftGram_positive (V : U4) (p : Face) : (faceLeftGram V p).PosSemidef := by sorry

/-- Left and right restriction to spectral subspaces of face Gram matrices. -/
def spectralCorner (V : U4) (p q : Face) (x y : ℝ) : EndM :=
  twoSided (hermitianSpectralProjector (faceLeftGram_positive V p).isHermitian x)
    (hermitianSpectralProjector (faceLeftGram_positive V q).isHermitian y)

/-- The star algebra generated by the spectral corners and loop actions. -/
def actualSectorAlgebra (V : U4) : StarSubalgebra ℂ EndM :=
  StarAlgebra.adjoin ℂ
    ({S | ∃ (p q : Face) (x y : ℝ), S = spectralCorner V p q x y} ∪
     {S | ∃ p : Face, S = barredUnitary (plaquette V p.val.1 p.val.2)})

/-- A nonzero orthogonal projection commuting with the whole algebra in which it lies. -/
structure IsCentralSectorProjection (A : StarSubalgebra ℂ (Operator ι))
    (P : Operator ι) : Prop where
  mem : P ∈ A
  selfadjoint : Pᴴ = P
  idempotent : P * P = P
  nonzero : P ≠ 0
  central : ∀ Y ∈ A, Commute P Y

/-- A central projection containing no smaller nonzero central projection. -/
def IsMinimalCentralSectorProjection (A : StarSubalgebra ℂ (Operator ι))
    (P : Operator ι) : Prop :=
  IsCentralSectorProjection A P ∧
    ∀ Q, IsCentralSectorProjection A Q → Q * P = Q → Q = P

theorem centralSectorResolution (A : StarSubalgebra ℂ (Operator ι)) :
    ∃ sectors : Finset (Operator ι),
      (∀ P, P ∈ sectors ↔ IsMinimalCentralSectorProjection (A) P) ∧
      (∑ P ∈ sectors, P = 1) ∧
      (∀ P ∈ sectors, ∀ Q ∈ sectors, P ≠ Q → P * Q = 0) := by sorry

theorem actual_sector_resolution (V : U4) :
    ∃ sectors : Finset EndM,
      (∀ P, P ∈ sectors ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) ∧
      (∑ P ∈ sectors, P = 1) ∧
      (∀ P ∈ sectors, ∀ Q ∈ sectors, P ≠ Q → P*Q=0) := by sorry

/-- An orthogonal family of projections summing to the specified support. -/
structure ProjectionResolution (κ ι : Type*) [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] where
  proj : κ → Operator ι
  support : Operator ι
  selfadjoint : ∀ a, (proj a)ᴴ = proj a
  orthogonal : ∀ a b, proj a * proj b = if a = b then proj a else 0
  sum_eq : ∑ a, proj a = support

end ChallengeIV

namespace PartVRetainedSource
open BoundaryV2 ChallengeIV

/-- All minimal central projections of the algebra. -/
def sectors (A : StarSubalgebra ℂ EndM) : Finset EndM :=
  (centralSectorResolution A).choose

/-- Some matrix generated by the defects has nonzero projection into the sector. -/
def active (V : U4) (P : EndM) : Prop :=
  ∃ X ∈ completeDefectBimodule (allDefects V), act P X≠0

/-- Minimal central projections that are active for this parent. -/
def retained (A : StarSubalgebra ℂ EndM) (V : U4) : Finset EndM := by
  classical
  exact (sectors A).filter (active V)

/-- Sum of the retained projections. -/
def support (A : StarSubalgebra ℂ EndM) (V : U4) : EndM := ∑ P∈retained A V,P

end PartVRetainedSource

namespace PartVCompleteTypeResolution
open BoundaryV2 ChallengeIV PartVRetainedSource

/-- A sector in the complete central resolution, including inactive sectors. -/
abbrev CompleteSector (A : StarSubalgebra ℂ EndM) := ↥(sectors A)

end PartVCompleteTypeResolution

namespace PartVSupportedSectorMatch
open BoundaryV2 ChallengeIV
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A nonzero central projection in a specified set of operators. -/
structure CentralIn (S : Set (Operator ι)) (P : Operator ι) : Prop where
  mem : P∈S
  selfadjoint : Pᴴ=P
  idempotent : P*P=P
  nonzero : P≠0
  central : ∀ X∈S,Commute P X

/-- A minimal nonzero central projection relative to this set. -/
def MinimalCentralIn (S : Set (Operator ι)) (P : Operator ι) : Prop :=
  CentralIn S P ∧ ∀ Q,CentralIn S Q → Q*P=Q → Q=P

end PartVSupportedSectorMatch

namespace PartVRetainedSectorMatch
open BoundaryV2 ChallengeIV PartVSupportedSectorMatch PartVRetainedSource
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Compression of an algebra to the projection S. -/
def cut (A : StarSubalgebra ℂ (Operator κ)) (S : Operator κ) : Set (Operator κ) :=
  {Q | ∃ X∈A,S*X*S=Q}

theorem actual_retained_minimal (A : StarSubalgebra ℂ EndM) (V : U4) (P : EndM) :
    MinimalCentralIn (cut A (support A V)) P ↔
      IsMinimalCentralSectorProjection A P ∧ P*support A V=P := by sorry

end PartVRetainedSectorMatch

/-! ## A projector tests one occurrence. Its sum counts all occurrences. -/

namespace PartVOccurrenceProducts
open BoundaryV2 ChallengeIV

/-- Indices of a tensor product with one factor per occurrence. -/
def Copies (ι : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => ι × Copies ι n

/-- Finite enumeration of the tensor basis. -/
instance copiesFintype (ι : Type) [Fintype ι] (n : ℕ) : Fintype (Copies ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (ι × Copies ι n))

/-- Decidable equality of tensor indices. -/
instance copiesDecidableEq (ι : Type) [DecidableEq ι] (n : ℕ) :
    DecidableEq (Copies ι n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (ι × Copies ι n))

/-- The same linear map applied to each occurrence. -/
def copyMap {ι κ : Type} (F : Matrix κ ι ℂ) : (n : ℕ) →
    Matrix (Copies κ n) (Copies ι n) ℂ
  | 0 => (1:Operator Unit)
  | n+1 => F ⊗ₖ copyMap F n

/-- The matrix-unit basis of a single occurrence. -/
abbrev Source := Index × Index

end PartVOccurrenceProducts

namespace PartVTypeCounts
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRetainedSource

/-- An active central sector of the parent. -/
abbrev Sector (A : StarSubalgebra ℂ EndM) (V : U4) :=
  {P : EndM // P ∈ retained A V}

/-- Sum of the single-occurrence tests for the sector P. -/
def count (P : EndM) : (m : ℕ) → Operator (Copies Source m)
  | 0 => 0
  | m+1 => P ⊗ₖ (1:Operator (Copies Source m)) +
      (1:Operator Source) ⊗ₖ count P m

/-- The product projection for a prescribed list of sector labels. -/
def jointSector (A : StarSubalgebra ℂ EndM) (V : U4) :
    (m : ℕ) → Copies (Sector A V) m → Operator (Copies Source m)
  | 0, _ => 1
  | m+1, q => q.1.val ⊗ₖ jointSector A V m q.2

/-- Number of positions with the specified sector label. -/
def occurrenceMultiplicity (A : StarSubalgebra ℂ EndM) (V : U4) (P : Sector A V) :
    (m : ℕ) → Copies (Sector A V) m → ℕ
  | 0, _ => 0
  | m+1, q => (if P=q.1 then 1 else 0) + occurrenceMultiplicity A V P m q.2

theorem count_on_joint_sector (A : StarSubalgebra ℂ EndM) (V : U4)
    (P : Sector A V) (m : ℕ) (q : Copies (Sector A V) m) :
    count P.val m * jointSector A V m q =
      (occurrenceMultiplicity A V P m q : ℂ) • jointSector A V m q := by sorry

end PartVTypeCounts

namespace PartV6JointMomentumFactors
open BoundaryV2 ChallengeIV PartVOccurrenceProducts

/-- Equality of indices for a collection of occurrences. -/
local instance sourceCopyEq (n : ℕ) : DecidableEq (Copies Source n) := copiesDecidableEq _ n

/-- Sum of observables acting separately on their respective factors. -/
def siteSum : (n : ℕ) → (Fin n → EndM) → Operator (Copies Source n)
  | 0, _ => 0
  | n+1, A => A 0 ⊗ₖ (1:Operator (Copies Source n))+
      (1:EndM) ⊗ₖ siteSum n (fun i => A i.succ)

/-- Pulling back a number operator transports each occurrence test. -/
theorem siteSum_conjugate (U : Matrix.unitaryGroup Source ℂ)
    (n : ℕ) (A : Fin n → EndM) :
    adjointAction (copyMap (U:EndM) n)ᴴ (siteSum n A)=
      siteSum n (fun i => adjointAction (U:EndM)ᴴ (A i)) := by sorry

/-- Change of a number operator as the sum of the changes of its occurrence tests. -/
theorem siteSum_change (U : Matrix.unitaryGroup Source ℂ)
    (n : ℕ) (A B : Fin n → EndM) :
    adjointAction (copyMap (U:EndM) n)ᴴ (siteSum n B)-siteSum n A=
      siteSum n (fun i => adjointAction (U:EndM)ᴴ (B i)-A i) := by sorry

end PartV6JointMomentumFactors

/-! ## Regional counts, event coordinates and incidence -/

namespace PartVRegionalCount
open BoundaryV2
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An operator acting separately on each history block. -/
def recordOperator (A : ι → Operator κ) : Operator (ι × κ) :=
  fun p q => if p.1=q.1 then A p.1 p.2 q.2 else 0

/-- The block of the joint operator at a single history. -/
def diagonalBlock (R : Operator (ι × κ)) (η : ι) : Operator κ :=
  R.submatrix (fun a => (η,a)) (fun a => (η,a))

/-- The record observable restricted to histories in the region M. -/
def regional (x : ι → EventPoint) (A : ι → Operator κ) (M : Set EventPoint) :
    Operator (ι × κ) :=
  recordOperator (fun η => eventIndicator M (x η) • A η)

/-- Trace of the regional observable against the given state. -/
def value (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (M : Set EventPoint) : ℂ := (R*regional x A M).trace

theorem value_leaf_sum (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (M : Set EventPoint) :
    value R x A M =
      ∑ η : ι,eventIndicator M (x η)*(diagonalBlock R η*A η).trace := by sorry

theorem value_additive (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (M N : Set EventPoint) (h : Disjoint M N) :
    value R x A (M∪N)=value R x A M+value R x A N := by sorry

end PartVRegionalCount

namespace PartVEventStep
open BoundaryV2 PartVRegionalCount
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Selection of a single event, leaving occurrence factors untouched. -/
def projection (x : ι → EventPoint) (p : EventPoint) : Operator (ι × κ) :=
  eventProjector (fun a : ι × κ => x a.1) {p}

/-- One coordinate acting on the history factor of the joint space. -/
def coordinate (x : ι → EventPoint) (α : Fin 4) : Operator (ι × κ) :=
  coordinateObservable (fun a : ι × κ => x a.1) α

/-- Part of U connecting the specified input and output events. -/
def eventBlock (xMinus xPlus : ι → EventPoint) (U : Operator (ι × κ))
    (q p : EventPoint) : Operator (ι × κ) :=
  projection xPlus q*U*projection xMinus p

theorem coordinate_change_block (xMinus xPlus : ι → EventPoint)
    (U : Operator (ι × κ)) (q p : EventPoint) (α : Fin 4) :
    projection xPlus q*(coordinate xPlus α*U-U*coordinate xMinus α)*
      projection xMinus p=
      ((q α:ℂ)-(p α:ℂ)) • eventBlock xMinus xPlus U q p := by sorry

theorem event_count_reconstruction (xMinus xPlus : ι → EventPoint)
    (U R : Operator (ι × κ)) (A : ι → Operator κ) (q : EventPoint) :
    value (adjointAction U R) xPlus A {q}=
      ∑ p∈BoundaryV2.eventSupport xMinus,
        ∑ p'∈BoundaryV2.eventSupport xMinus,
          (eventBlock xMinus xPlus U q p*R*
            (eventBlock xMinus xPlus U q p')ᴴ*recordOperator A).trace := by sorry

end PartVEventStep

namespace PartVCarrierAdvance
open BoundaryV2 ChallengeIV

/-- Transport from a source history back to a shared root and out to the observer. -/
def relative (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) : M :=
  sharedRootWindowTransport W k r d j *
    (sharedRootWindowTransport W k r s ell)ᴴ

/-- Relative transport on the space of window matrices. -/
def operatorFlow (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) : EndM :=
  barredUnitary (relative W k r s d ell j)

/-- The observable or density transported to the observer. -/
def information (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (A : EndM) : EndM :=
  adjointAction (operatorFlow W k r s d ell j) A

/-- Transport of the rank-one density associated with X. -/
def carrierDensity (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (X : M) : EndM :=
  information W k r s d ell j (rawOuter X X)

/-- The joint coordinate projection at the local origin. -/
def zeroEvent (x : Index × Index → EventPoint) : EndM := eventProjector x {0}

/-- The part of the transported density selected at the origin. -/
def incident (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d)
    (x : Index × Index → EventPoint) (X : M) : EndM :=
  zeroEvent x * carrierDensity W k r s d ell j X * zeroEvent x

theorem incident_nonzero_iff_weight (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d)
    (x : Index × Index → EventPoint) (X : M) :
    incident W k r s d ell j x X≠0 ↔
      (incident W k r s d ell j x X).trace≠0 := by sorry

end PartVCarrierAdvance

/-! ## A change in the count and a change in the selected event -/

namespace PartV6ConditionalEventBalance
open BoundaryV2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Compression of a state to the range of a projection. -/
def selected (P R : Operator ι) : Operator ι := P*R*P

theorem selected_trace (U : Matrix.unitaryGroup ι ℂ) (P R : Operator ι) :
    (selected P (adjointAction (U:Operator ι) R)).trace=
      (selected (adjointAction (U:Operator ι)ᴴ P) R).trace := by sorry

theorem selected_observable_comparison (U : Matrix.unitaryGroup ι ℂ)
    (Pm Pp R Om Op : Operator ι) :
    (selected Pp (adjointAction (U:Operator ι) R)*Op).trace-
      (selected Pm R*Om).trace =
      (selected (adjointAction (U:Operator ι)ᴴ Pp) R*
        (adjointAction (U:Operator ι)ᴴ Op-Om)).trace+
      ((selected (adjointAction (U:Operator ι)ᴴ Pp) R-selected Pm R)*Om).trace := by sorry

end PartV6ConditionalEventBalance

/-! ## Conservation for all states and all nonzero transitions -/

namespace PartVInteractionBalance
open BoundaryV2 ChallengeIV
variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The transition from input sector a to output sector b. -/
def block (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) (a : α) : Operator ι := Q.proj b*U*P.proj a

/-- The squared transition operator on input sector a. -/
def diagonalTerm (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) (a : α) : Operator ι :=
  (block P Q U b a)ᴴ*block P Q U b a

/-- Cross terms from distinct input sectors reaching b. -/
def coherence (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (b : β) : Operator ι :=
  ∑ a,∑ a',if a=a' then 0 else (block P Q U b a)ᴴ*block P Q U b a'

/-- An observable assigning the given value to each sector. -/
def weighted (P : ProjectionResolution α ι) (n : α → ℂ) : Operator ι :=
  ∑ a,n a • P.proj a

theorem density_weighted_balance
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (R : Operator ι) (nMinus : α → ℂ) (nPlus : β → ℂ) :
    (adjointAction (U:Operator ι) R*weighted Q nPlus).trace-
      (R*weighted P nMinus).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q (U:Operator ι) b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q (U:Operator ι) b).trace := by sorry

theorem conserved_iff_block_selection
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (nMinus : α → ℂ) (nPlus : β → ℂ) :
    adjointAction (U:Operator ι)ᴴ (weighted Q nPlus)=weighted P nMinus ↔
      ∀ b a,(nPlus b-nMinus a) • block P Q (U:Operator ι) b a=0 := by sorry

theorem neutral_weighted_preserved (P : ProjectionResolution α ι)
    (U : Matrix.unitaryGroup ι ℂ)
    (h : ∀ a,Commute (U:Operator ι) (P.proj a)) (n : α → ℂ) :
    adjointAction (U:Operator ι)ᴴ (weighted P n)=weighted P n := by sorry

end PartVInteractionBalance

namespace PartVDerivedConservation
open BoundaryV2 ChallengeIV PartVInteractionBalance
variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- A nonzero transition between an input and an output sector. -/
def edge (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) : Sum α β → Sum α β → Prop
  | Sum.inl a,Sum.inr b => block P Q U b a≠0
  | _,_ => False

/-- Connection by a chain of nonzero transitions in either direction. -/
def linked (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) := Relation.EqvGen (edge P Q U)

/-- The two lists of values viewed on the disjoint union of the sector labels. -/
def weights (nMinus : α → ℂ) (nPlus : β → ℂ) : Sum α β → ℂ
  | Sum.inl a => nMinus a
  | Sum.inr b => nPlus b

/-- A sector observable is conserved precisely when its values agree on each connected component. -/
theorem conserved_iff_linked_constant
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (nMinus : α → ℂ) (nPlus : β → ℂ) :
    adjointAction (U:Operator ι)ᴴ (weighted Q nPlus)=weighted P nMinus ↔
      ∀ x y,linked P Q (U:Operator ι) x y →
        weights nMinus nPlus x=weights nMinus nPlus y := by sorry

end PartVDerivedConservation

namespace JointOccurrences
open BoundaryV2 ChallengeIV PartVInteractionBalance
variable {ι α Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
  [DecidableEq Ω] (P : ProjectionResolution α ι) (q : α → Ω)

/-- Projection onto all assignments with the given joint label. -/
def joint (v : Ω) := ∑ a ∈ Finset.univ.filter (fun a => q a = v), P.proj a

theorem count_on_joint (v : Ω) (n : Ω → ℂ) :
    joint P q v * weighted P (n ∘ q) = n v • joint P q v := by sorry

theorem positive_iff (R : Operator ι) (hR : R.PosSemidef) (v : Ω) :
    0 < (R * joint P q v).trace ↔
      ∃ a, q a = v ∧ 0 < (R * P.proj a).trace := by sorry

end JointOccurrences

/-! ## Successive comparisons and the finite expansion of a count -/

namespace PartVInteractionSequence
open BoundaryV2
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The product of an operator list with the rightmost factor acting first. -/
def ordered : List (Operator ι) → Operator ι
  | [] => 1
  | U::us => U*ordered us

/-- Ordered products selected by expanding each map as identity plus its change. -/
def terms : List (Operator ι) → List (Operator ι)
  | [] => [1]
  | U::us => terms us ++ (terms us).map (fun A => (U-1)*A)

theorem ordered_count (us : List (Operator ι)) (R N : Operator ι) :
    (adjointAction (ordered us) R*N).trace=
      ((terms us).map (fun A => ((terms us).map (fun B =>
        (A*R*Bᴴ*N).trace)).sum)).sum := by sorry

/-- The new observable pulled back by U, less the original observable. -/
def response (U A B : Operator ι) : Operator ι := adjointAction Uᴴ B-A

/-- The first n updates, with later updates multiplying on the left. -/
def chronological (U : ℕ → Operator ι) : ℕ → Operator ι
  | 0 => 1
  | n+1 => U n*chronological U n

theorem response_telescope (U N : ℕ → Operator ι) (n : ℕ) :
    response (chronological U n) (N 0) (N n)=
      ∑ r∈Finset.range n,adjointAction (chronological U r)ᴴ
        (response (U r) (N r) (N (r+1))) := by sorry

end PartVInteractionSequence

namespace PartVResolvedDyson
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVInteractionSequence
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- One term obtained by resolving the sector after each update. -/
def component (P : ℕ → ProjectionResolution α ι) (U : ℕ → Operator ι) :
    (n : ℕ) → Copies α n → Operator ι
  | 0,_ => 1
  | n+1,q => (P (n+1)).proj q.1*U n*component P U n q.2

theorem event_count_reconstruct (P : ℕ → ProjectionResolution α ι)
    (hP : ∀ n,(P n).support=1) (U : ℕ → Operator ι) (n : ℕ)
    (R N E : Operator ι) :
    (E*adjointAction (chronological U n) R*Eᴴ*N).trace=
      ∑ q : Copies α n,∑ r : Copies α n,
        (E*component P U n q*R*(component P U n r)ᴴ*Eᴴ*N).trace := by sorry

end PartVResolvedDyson

namespace PartVProjectedDyson
open BoundaryV2 ChallengeIV PartVInteractionSequence PartVCompleteTypeResolution
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The change U minus identity compressed to the sector P. -/
def insertion (P U : Operator ι) : Operator ι := P*(U-1)*P

/-- The identity with the compressed change inserted. -/
def factor (P U : Operator ι) : Operator ι := 1+insertion P U

theorem ordered_projected_on_reducing_support (P : Operator ι) (hP : P*P=P)
    (us : List (Operator ι)) (h : ∀ U∈us,Commute U P) :
    ordered (us.map (factor P))*P=ordered us*P := by sorry

/-- On a central sector of one parent the projected plaquette product equals the full product. -/
theorem actual_type_dyson (V : U4) (c : CompleteSector (actualSectorAlgebra V))
    (ps : List Face) :
    ordered ((ps.map (fun p => barredUnitary (plaquette V p.val.1 p.val.2))).map
      (factor c.val))*c.val=
      ordered (ps.map (fun p => barredUnitary (plaquette V p.val.1 p.val.2)))*c.val := by sorry

end PartVProjectedDyson

end
