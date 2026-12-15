module
public import PartIVFusionV2
@[expose] public section

/-!
# Part IV · full one-window orbit domain and structural enumeration

At a fixed parent there are four possible child-window directions.  Each one
is a unitary `4 × 4` matrix and therefore determines, rather than independently
assigns, its action on the sixteen-dimensional matrix algebra.  This file
formalizes the central-phase kernel, simultaneous frame-gauge covariance, and
the finite list of abstract finite-dimensional TRO block signatures that fit
inside a four-dimensional left and right carrier.

No declaration in this file uses `axiom`, `sorry`, or `admit`.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

/-! ## IV.0 · The one-window orbit map -/

/-- The four `U(4)` child alignments available at one fixed parent.  The
sixteen coordinates on which each value acts are internal matrix coordinates,
not sixteen independently supplied directions. -/
abbrev OneWindowTuple := Fin 4 → BoundaryMatrix

/-- Independent central phases do not change any adjoint action. -/
def centralPhaseTwist (phase : Fin 4 → ℂ) (U : OneWindowTuple) :
    OneWindowTuple :=
  fun μ => Matrix.scalar (Fin 4) (phase μ) * U μ

/-- A common change of frame acts on all four directions by the same
conjugation. -/
def simultaneousFrameGauge (G : BoundaryMatrix) (U : OneWindowTuple) :
    OneWindowTuple :=
  fun μ => adjointAction G (U μ)

/-- The six oriented non-closure defects are obtained from pairs of the four
window directions.  The definition is also meaningful on the diagonal and in
the reversed orientation, so it is indexed by all ordered pairs. -/
def oneWindowDefect (U : OneWindowTuple) (p : Fin 4 × Fin 4) :
    BoundaryDefect :=
  actionNonclosureMatrix (U p.1) (U p.2)

theorem barredUnitary_centralPhase_mul
    (c : ℂ) (hc : star c * c = 1) (U : BoundaryMatrix) :
    barredUnitary (Matrix.scalar (Fin 4) c * U) = barredUnitary U := by
  rw [← barredUnitary_mul, barredUnitary_scalar c hc, one_mul]

/-- The exact `U(1)^4` kernel at the level of the complete defect family. -/
theorem oneWindowDefect_centralPhase
    (phase : Fin 4 → ℂ) (hphase : ∀ μ, star (phase μ) * phase μ = 1)
    (U : OneWindowTuple) :
    oneWindowDefect (centralPhaseTwist phase U) = oneWindowDefect U := by
  funext p
  change actionNonclosureMatrix
      (Matrix.scalar (Fin 4) (phase p.1) * U p.1)
      (Matrix.scalar (Fin 4) (phase p.2) * U p.2) =
    actionNonclosureMatrix (U p.1) (U p.2)
  rw [actionNonclosureMatrix, actionNonclosureMatrix,
    actionPlaquetteMatrix, actionPlaquetteMatrix,
    barredUnitary_centralPhase_mul (phase p.1) (hphase p.1),
    barredUnitary_centralPhase_mul (phase p.2) (hphase p.2)]

/-- The kernel of a single `U(4)` adjoint representation is exactly its
central scalar phase. -/
theorem oneWindow_adjoint_kernel_exact
    {U : BoundaryMatrix} (hU : IsMatrixUnitary U) :
    barredUnitary U = 1 ↔
      ∃ c : ℂ, U = Matrix.scalar (Fin 4) c ∧ star c * c = 1 := by
  exact barredUnitary_eq_one_iff_scalar_phase hU

theorem matrixPlaquette_simultaneousFrameGauge
    (G U V : BoundaryMatrix) (hG : IsMatrixUnitary G) :
    matrixPlaquette (adjointAction G U) (adjointAction G V) =
      adjointAction G (matrixPlaquette U V) := by
  have hcancel (A : BoundaryMatrix) : Gᴴ * (G * A) = A := by
    rw [← mul_assoc, hG.1, one_mul]
  simp only [matrixPlaquette, adjointAction, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, mul_assoc, hcancel]

/-- Pointwise non-closure is covariant under one simultaneous change of the
four-dimensional frame. -/
theorem windowNonclosure_simultaneousFrameGauge
    (G U V X : BoundaryMatrix) (hG : IsMatrixUnitary G) :
    windowNonclosure (adjointAction G U) (adjointAction G V)
        (adjointAction G X) =
      adjointAction G (windowNonclosure U V X) := by
  have hcancel (A : BoundaryMatrix) : Gᴴ * (G * A) = A := by
    rw [← mul_assoc, hG.1, one_mul]
  rw [windowNonclosure, windowNonclosure, windowPlaquette, windowPlaquette,
    matrixPlaquette_simultaneousFrameGauge G U V hG]
  simp only [adjointAction, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul,
    mul_assoc, hcancel]

/-- Every unitary plaquette non-closure map preserves the matrix adjoint.  This
is an additional restriction on the actual image inside the 55 ambient TRO
signatures. -/
theorem windowNonclosure_conjTranspose
    (U V X : BoundaryMatrix) :
    (windowNonclosure U V X)ᴴ = windowNonclosure U V Xᴴ := by
  simp only [windowNonclosure, Matrix.conjTranspose_sub, adjointAction,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]

def IsAdjointClosedSet (S : Set BoundaryMatrix) : Prop :=
  ∀ ⦃X : BoundaryMatrix⦄, X ∈ S → Xᴴ ∈ S

def IsAdjointClosedSubmodule (E : Submodule ℂ BoundaryMatrix) : Prop :=
  ∀ ⦃X : BoundaryMatrix⦄, X ∈ E → Xᴴ ∈ E

theorem span_adjointClosed
    {S : Set BoundaryMatrix} (hS : IsAdjointClosedSet S) :
    IsAdjointClosedSubmodule (Submodule.span ℂ S) := by
  intro X hX
  refine Submodule.span_induction (p := fun Y _ => Yᴴ ∈ Submodule.span ℂ S)
    ?_ ?_ ?_ ?_ hX
  · intro Y hY
    exact Submodule.subset_span (hS hY)
  · simp
  · intro Y Z _ _ hY hZ
    simpa using Submodule.add_mem (Submodule.span ℂ S) hY hZ
  · intro a Y _ hY
    simpa using Submodule.smul_mem (Submodule.span ℂ S) (star a) hY

theorem oneWindowDefectImages_adjointClosed (U : OneWindowTuple) :
    IsAdjointClosedSet (defectImages (oneWindowDefect U)) := by
  rintro Y ⟨p, X, rfl⟩
  refine ⟨p, Xᴴ, ?_⟩
  rw [oneWindowDefect, actionNonclosure_apply,
    actionNonclosure_apply, windowNonclosure_conjTranspose]

theorem oneWindowDefectSeed_adjointClosed (U : OneWindowTuple) :
    IsAdjointClosedSubmodule (defectSeed (oneWindowDefect U)) := by
  exact span_adjointClosed (oneWindowDefectImages_adjointClosed U)

theorem ternaryProducts_adjointClosed
    {E : Submodule ℂ BoundaryMatrix} (hE : IsAdjointClosedSubmodule E) :
    IsAdjointClosedSet (ternaryProducts E) := by
  rintro W ⟨X, hX, Y, hY, Z, hZ, rfl⟩
  refine ⟨Zᴴ, hE hZ, Yᴴ, hE hY, Xᴴ, hE hX, ?_⟩
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    mul_assoc]

theorem ternaryStep_adjointClosed
    {E : Submodule ℂ BoundaryMatrix} (hE : IsAdjointClosedSubmodule E) :
    IsAdjointClosedSubmodule (ternaryStep E) := by
  intro X hX
  rw [ternaryStep, Submodule.mem_sup] at hX ⊢
  obtain ⟨Y, hY, Z, hZ, rfl⟩ := hX
  refine ⟨Yᴴ, hE hY, Zᴴ, ?_, ?_⟩
  · exact span_adjointClosed (ternaryProducts_adjointClosed hE) hZ
  · simp

theorem ternaryIterate_adjointClosed
    {S : Submodule ℂ BoundaryMatrix} (hS : IsAdjointClosedSubmodule S) :
    ∀ r, IsAdjointClosedSubmodule (ternaryIterate S r)
  | 0 => hS
  | r + 1 => by
      rw [ternaryIterate_succ]
      exact ternaryStep_adjointClosed (ternaryIterate_adjointClosed hS r)

/-- The complete TRO generated by the actual one-window defects is necessarily
closed under matrix adjunction. -/
theorem completeOneWindowDefectBimodule_adjointClosed (U : OneWindowTuple) :
    IsAdjointClosedSubmodule (completeDefectBimodule (oneWindowDefect U)) := by
  obtain ⟨r, hr⟩ := ternaryIterate_stabilizes
    (defectSeed (oneWindowDefect U))
  have hstable :
      ternaryIterate (defectSeed (oneWindowDefect U)) (r + 1) =
        ternaryIterate (defectSeed (oneWindowDefect U)) r :=
    (hr (r + 1) (Nat.le_succ r)).symm
  rw [completeDefectBimodule,
    ← ternaryIterate_eq_hull_of_stable
      (defectSeed (oneWindowDefect U)) r hstable]
  exact ternaryIterate_adjointClosed (oneWindowDefectSeed_adjointClosed U) r

/-! ## IV.0(ii) · Spectral invariance on frame-gauge orbits -/

theorem quadraticDefectTerm_simultaneousFrameGauge
    (G X : BoundaryMatrix) (hG : IsMatrixUnitary G) :
    (adjointAction G X)ᴴ * adjointAction G X +
        adjointAction G X * (adjointAction G X)ᴴ =
      adjointAction G (Xᴴ * X + X * Xᴴ) := by
  have hcancel (A : BoundaryMatrix) : Gᴴ * (G * A) = A := by
    rw [← mul_assoc, hG.1, one_mul]
  simp only [adjointAction, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_add, Matrix.add_mul,
    mul_assoc, hcancel]

theorem quadraticDefectMatrix_simultaneousFrameGauge
    {κ : Type*} [Fintype κ]
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (X : κ → BoundaryMatrix) :
    quadraticDefectMatrix (fun s => adjointAction G (X s)) =
      adjointAction G (quadraticDefectMatrix X) := by
  classical
  rw [quadraticDefectMatrix, quadraticDefectMatrix]
  calc
    ∑ s, ((adjointAction G (X s))ᴴ * adjointAction G (X s) +
        adjointAction G (X s) * (adjointAction G (X s))ᴴ) =
        ∑ s, adjointAction G ((X s)ᴴ * X s + X s * (X s)ᴴ) := by
          apply Finset.sum_congr rfl
          intro s _
          exact quadraticDefectTerm_simultaneousFrameGauge G (X s) hG
    _ = adjointAction G
        (∑ s, ((X s)ᴴ * X s + X s * (X s)ᴴ)) := by
          simp only [adjointAction, Finset.mul_sum, Finset.sum_mul]

theorem quadraticDefectMatrix_frameGauge_charpoly
    {κ : Type*} [Fintype κ]
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (X : κ → BoundaryMatrix) :
    (quadraticDefectMatrix (fun s => adjointAction G (X s))).charpoly =
      (quadraticDefectMatrix X).charpoly := by
  rw [quadraticDefectMatrix_simultaneousFrameGauge G hG X,
    adjointAction, Matrix.charpoly_mul_comm]
  simp only [← mul_assoc, hG.1, one_mul]

theorem quadraticDefectMatrix_frameGauge_roots
    {κ : Type*} [Fintype κ]
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (X : κ → BoundaryMatrix) :
    (quadraticDefectMatrix (fun s => adjointAction G (X s))).charpoly.roots =
      (quadraticDefectMatrix X).charpoly.roots := by
  rw [quadraticDefectMatrix_frameGauge_charpoly G hG X]

/-! ## IV.0(iii) · The concrete six-plaquette quadratic spectrum -/

abbrev OrientedPlaquetteIndex :=
  {p : Fin 4 × Fin 4 // p.1 < p.2}

abbrev BoundaryMatrixUnitIndex := Fin 4 × Fin 4

abbrev OneWindowDefectSampleIndex :=
  OrientedPlaquetteIndex × BoundaryMatrixUnitIndex

/-- Apply each of the six oriented defects to every member of a supplied
matrix basis. -/
def oneWindowDefectSampleInBasis
    (U : OneWindowTuple)
    (basis : BoundaryMatrixUnitIndex → BoundaryMatrix)
    (s : OneWindowDefectSampleIndex) : BoundaryMatrix :=
  windowNonclosure (U s.1.1.1) (U s.1.1.2) (basis s.2)

def standardBoundaryMatrixUnit (a : BoundaryMatrixUnitIndex) :
    BoundaryMatrix :=
  Matrix.single a.1 a.2 1

def oneWindowDefectSample (U : OneWindowTuple) :
    OneWindowDefectSampleIndex → BoundaryMatrix :=
  oneWindowDefectSampleInBasis U standardBoundaryMatrixUnit

/-- Gauge transformation of the four windows together with the same
transformation of the matrix basis conjugates every defect sample. -/
theorem oneWindowDefectSampleInBasis_frameGauge
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (U : OneWindowTuple)
    (basis : BoundaryMatrixUnitIndex → BoundaryMatrix)
    (s : OneWindowDefectSampleIndex) :
    oneWindowDefectSampleInBasis (simultaneousFrameGauge G U)
        (fun a => adjointAction G (basis a)) s =
      adjointAction G (oneWindowDefectSampleInBasis U basis s) := by
  exact windowNonclosure_simultaneousFrameGauge
    G (U s.1.1.1) (U s.1.1.2) (basis s.2) hG

def oneWindowQuadraticInBasis
    (U : OneWindowTuple)
    (basis : BoundaryMatrixUnitIndex → BoundaryMatrix) : BoundaryMatrix :=
  quadraticDefectMatrix (oneWindowDefectSampleInBasis U basis)

def oneWindowQuadratic (U : OneWindowTuple) : BoundaryMatrix :=
  oneWindowQuadraticInBasis U standardBoundaryMatrixUnit

theorem oneWindowQuadraticInBasis_frameGauge
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (U : OneWindowTuple)
    (basis : BoundaryMatrixUnitIndex → BoundaryMatrix) :
    oneWindowQuadraticInBasis (simultaneousFrameGauge G U)
        (fun a => adjointAction G (basis a)) =
      adjointAction G (oneWindowQuadraticInBasis U basis) := by
  have hs :
      oneWindowDefectSampleInBasis (simultaneousFrameGauge G U)
          (fun a => adjointAction G (basis a)) =
        fun s => adjointAction G (oneWindowDefectSampleInBasis U basis s) := by
    funext s
    exact oneWindowDefectSampleInBasis_frameGauge G hG U basis s
  rw [oneWindowQuadraticInBasis, oneWindowQuadraticInBasis, hs]
  exact quadraticDefectMatrix_simultaneousFrameGauge G hG
    (oneWindowDefectSampleInBasis U basis)

theorem oneWindowQuadraticInBasis_frameGauge_roots
    (G : BoundaryMatrix) (hG : IsMatrixUnitary G)
    (U : OneWindowTuple)
    (basis : BoundaryMatrixUnitIndex → BoundaryMatrix) :
    (oneWindowQuadraticInBasis (simultaneousFrameGauge G U)
      (fun a => adjointAction G (basis a))).charpoly.roots =
        (oneWindowQuadraticInBasis U basis).charpoly.roots := by
  rw [oneWindowQuadraticInBasis_frameGauge G hG U basis]
  rw [adjointAction, Matrix.charpoly_mul_comm]
  simp only [← mul_assoc, hG.1, one_mul]

theorem oneWindowQuadratic_roots
    (U : OneWindowTuple) :
    (oneWindowQuadratic U).charpoly.roots =
      Multiset.map
        (RCLike.ofReal ∘
          (quadraticDefectMatrix_posSemidef
            (oneWindowDefectSample U)).isHermitian.eigenvalues)
        Finset.univ.val := by
  exact (quadraticDefectMatrix_posSemidef
    (oneWindowDefectSample U)).isHermitian.roots_charpoly_eq_eigenvalues

/-- Each one-window orbit representative has four real nonnegative quadratic
roots on the complete boundary carrier, counted with multiplicity.  The
type-resolved neutral compression in IV.3 has the already-proved three roots. -/
theorem oneWindowQuadratic_root_count (U : OneWindowTuple) :
    (oneWindowQuadratic U).charpoly.roots.card = 4 := by
  rw [IsAlgClosed.card_roots_eq_natDegree]
  simp [oneWindowQuadratic, oneWindowQuadraticInBasis]

/-! ## IV.0(iv) · Finite structural block signatures -/

/-- A finite-dimensional TRO summand `M_(leftDim,rightDim) ⊗ I_multiplicity`.
Its concrete left and right carrier costs are `leftDim * multiplicity` and
`rightDim * multiplicity`. -/
structure TROBlock where
  leftDim : ℕ
  rightDim : ℕ
  multiplicity : ℕ
  deriving DecidableEq, Repr

def TROBlock.leftCost (b : TROBlock) : ℕ := b.leftDim * b.multiplicity
def TROBlock.rightCost (b : TROBlock) : ℕ := b.rightDim * b.multiplicity

/-- Every nonzero abstract block whose left and right carrier costs fit inside
four dimensions. -/
def allSmallTROBlocks : List TROBlock :=
  (List.range 4).flatMap fun l =>
    (List.range 4).flatMap fun r =>
      (List.range 4).map fun q =>
        { leftDim := l + 1, rightDim := r + 1,
          multiplicity := q + 1 : TROBlock }

def admissibleTROBlocks : List TROBlock :=
  allSmallTROBlocks.filter fun b =>
    b.leftCost ≤ 4 && b.rightCost ≤ 4

theorem admissibleTROBlocks_count : admissibleTROBlocks.length = 22 := by
  decide

/-- Canonical multiset enumeration: for every admissible primitive block,
choose its multiplicity as a direct summand as often as the remaining left and
right carrier dimensions permit. -/
def enumerateTROSignatures : List TROBlock → ℕ → ℕ → List (List TROBlock)
  | [], _, _ => [[]]
  | b :: bs, leftRemaining, rightRemaining =>
      let maxCopies := Nat.min
        (leftRemaining / b.leftCost) (rightRemaining / b.rightCost)
      (List.range (maxCopies + 1)).flatMap fun copies =>
        (enumerateTROSignatures bs
          (leftRemaining - copies * b.leftCost)
          (rightRemaining - copies * b.rightCost)).map fun tail =>
            List.replicate copies b ++ tail

/-- All nonzero abstract TRO representation signatures whose two carrier
supports fit in `C^4`.  Reachability from the window-defect map is a subsequent
image test, not built into this finite ambient enumeration. -/
def admissibleTROSignatures : List (List TROBlock) :=
  (enumerateTROSignatures admissibleTROBlocks 4 4).filter fun s => !s.isEmpty

theorem admissibleTROSignatures_count :
    admissibleTROSignatures.length = 55 := by
  decide

def TROSignature.leftCost (s : List TROBlock) : ℕ :=
  (s.map TROBlock.leftCost).sum

def TROSignature.rightCost (s : List TROBlock) : ℕ :=
  (s.map TROBlock.rightCost).sum

def signatureSupportCount (left right : ℕ) : ℕ :=
  (admissibleTROSignatures.filter fun s =>
    decide (TROSignature.leftCost s = left ∧
      TROSignature.rightCost s = right)).length

/-- Complete distribution of the 55 ambient signatures by their nonzero left
and right support dimensions. -/
theorem signatureSupportCounts :
    signatureSupportCount 1 1 = 1 ∧
    signatureSupportCount 1 2 = 1 ∧
    signatureSupportCount 1 3 = 1 ∧
    signatureSupportCount 1 4 = 1 ∧
    signatureSupportCount 2 1 = 1 ∧
    signatureSupportCount 2 2 = 3 ∧
    signatureSupportCount 2 3 = 2 ∧
    signatureSupportCount 2 4 = 4 ∧
    signatureSupportCount 3 1 = 1 ∧
    signatureSupportCount 3 2 = 2 ∧
    signatureSupportCount 3 3 = 6 ∧
    signatureSupportCount 3 4 = 6 ∧
    signatureSupportCount 4 1 = 1 ∧
    signatureSupportCount 4 2 = 4 ∧
    signatureSupportCount 4 3 = 6 ∧
    signatureSupportCount 4 4 = 15 := by
  decide

def rank32Block : TROBlock :=
  { leftDim := 3, rightDim := 2, multiplicity := 1 }

def rank32AmbientSignatures : List (List TROBlock) :=
  admissibleTROSignatures.filter fun s => decide (rank32Block ∈ s)

/-- Exactly three ambient structural signatures contain a complete `(3,2)`
block.  This is an ambient enumeration; the window-defect image still decides
which of the three occur. -/
theorem rank32AmbientSignatures_count : rank32AmbientSignatures.length = 3 := by
  decide

/-- The grade-one matter carrier singled out in IV.4 is precisely the ambient
signature containing complete `(1,2)` and `(3,2)` blocks. -/
def commonRank32MatterSignature : List TROBlock :=
  [{ leftDim := 1, rightDim := 2, multiplicity := 1 }, rank32Block]

theorem commonRank32MatterSignature_is_admissible :
    commonRank32MatterSignature ∈ admissibleTROSignatures := by
  decide

def TROBlock.transpose (b : TROBlock) : TROBlock :=
  { leftDim := b.rightDim, rightDim := b.leftDim,
    multiplicity := b.multiplicity }

def TROSignature.blockCount (b : TROBlock) (s : List TROBlock) : ℕ :=
  (s.filter fun a => decide (a = b)).length

/-- A structural signature is compatible with adjoint closure when every
rectangular block occurs with the same multiplicity as its transposed block. -/
def TROSignature.IsAdjointClosed (s : List TROBlock) : Bool :=
  admissibleTROBlocks.all fun b =>
    decide (TROSignature.blockCount b s =
      TROSignature.blockCount b.transpose s)

def adjointClosedAmbientSignatures : List (List TROBlock) :=
  admissibleTROSignatures.filter TROSignature.IsAdjointClosed

/-- Adjoint closure reduces the 55 ambient signatures to 23. -/
theorem adjointClosedAmbientSignatures_count :
    adjointClosedAmbientSignatures.length = 23 := by
  decide

/-- No adjoint-closed TRO signature fitting in a four-dimensional carrier can
contain a complete rank-`(3,2)` block: its rank-`(2,3)` adjoint partner would
make both carrier costs at least five. -/
theorem rank32_absent_from_adjointClosedAmbientSignatures :
    ∀ s ∈ adjointClosedAmbientSignatures, rank32Block ∉ s := by
  decide

theorem commonRank32MatterSignature_not_adjointClosed :
    commonRank32MatterSignature ∉ adjointClosedAmbientSignatures := by
  decide

/-- The complete rank `(3,2)` rectangular corner is one of the finite ambient
structural candidates. -/
theorem rank32_complete_block_is_admissible :
    rank32Block ∈ admissibleTROBlocks := by
  decide

end
end BoundaryV2
















