module
public import PartVFiniteGradeInclusion
@[expose] public section

/-! V.4(i) with genuinely variable m_ell. The occurrence columns and
counts are those already derived for each parent. Their direct sum is
represented at one finite grade; its density operator is uniquely fixed
by restriction of the generated closed history operator. No independent
history states or new particle factors are supplied. -/
namespace PartVVariableOccurrenceApplication
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVInteractionBalance
open PartVInteractionApplication PartVParticleSupport PartVRepresentedSource
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m
local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m
local instance configEq (V : U4) (m : ℕ) : DecidableEq (Copies (ParticleSector V) m) :=
  copiesDecidableEq _ m

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev RecordSpace (m : ι → ℕ) := Sigma (fun i => Copies FullRecord (m i))
abbrev SourceSpace (m : ι → ℕ) := Sigma (fun i => Copies Source (m i))
abbrev Label (V : ι → U4) (m : ι → ℕ) :=
  Sigma (fun i => Option (Copies (ParticleSector (V i)) (m i)))

def sourceColumn (V : ι → U4) (m : ι → ℕ) : Matrix (RecordSpace m) (SourceSpace m) ℂ :=
  Matrix.blockDiagonal' (fun i => PartVSourcePauliFrame.pauliOccurrenceInclusion (V i) (m i))

theorem sourceColumn_gram (V : ι → U4) (m : ι → ℕ) :
    (sourceColumn V m)ᴴ*sourceColumn V m=1 := by
  rw [sourceColumn,Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
  have hi : (fun i => (PartVSourcePauliFrame.pauliOccurrenceInclusion (V i) (m i))ᴴ*
      PartVSourcePauliFrame.pauliOccurrenceInclusion (V i) (m i))=
      (1:∀ i,Operator (Copies Source (m i))) := by
    funext i
    exact PartVSourcePauliFrame.pauliOccurrenceInclusion_gram _ _
  rw [hi,Matrix.blockDiagonal'_one]

def resolution (V : ι → U4) (m : ι → ℕ) :
    ProjectionResolution (Label V m) (RecordSpace m) :=
  PartVDependentResolution.resolution
    (fun i => occurrenceResolution (actualSectorAlgebra (V i)) (V i) (m i))
    (fun _ => occurrence_support _ _ _)

def weights (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ι → ℕ) :
    Label V m → ℂ := fun z => weight (V z.1) (c z.1) (m z.1) z.2

def regionalCount (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ι → ℕ)
    (x : ι → EventPoint) (M : Set EventPoint) : Operator (RecordSpace m) :=
  Matrix.blockDiagonal' (fun i => eventIndicator M (x i) • count (V i) (c i) (m i))

theorem variable_count_spectral (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ι → ℕ)
    (x : ι → EventPoint) (M : Set EventPoint) :
    weighted (resolution V m)
      (fun z => eventIndicator M (x z.1)*weights V c m z)=regionalCount V c m x M := by
  unfold weights
  rw [resolution,PartVDependentResolution.weighted_resolution
    (fun i => occurrenceResolution (actualSectorAlgebra (V i)) (V i) (m i))
    (fun _ => occurrence_support _ _ _)
    (fun i q => eventIndicator M (x i)*weight (V i) (c i) (m i) q)]
  unfold regionalCount
  congr 1
  funext i
  change weighted (occurrenceResolution (actualSectorAlgebra (V i)) (V i) (m i))
    (fun q => eventIndicator M (x i)*weight (V i) (c i) (m i) q)=
      eventIndicator M (x i) • count (V i) (c i) (m i)
  rw [← represented_count_spectral (V i) (c i) (m i)]
  simp only [weighted,Finset.smul_sum,smul_smul]

def commonCount (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ι → ℕ)
    (x : ι → EventPoint) (M : Set EventPoint) :=
  PartVFiniteGradeInclusion.represented (regionalCount V c m x M)

def commonInclusion (V : ι → U4) (m : ι → ℕ) :
    Matrix (Word (PartVFiniteGradeInclusion.grade (RecordSpace m))) (SourceSpace m) ℂ :=
  PartVFiniteGradeInclusion.column (RecordSpace m)*
    Matrix.blockDiagonal' (fun i => inclusion (V i) (m i))

theorem commonInclusion_gram (V : ι → U4) (m : ι → ℕ) :
    (commonInclusion V m)ᴴ*commonInclusion V m=
      Matrix.blockDiagonal' (fun i => copiedSupport (V i) (m i)) := by
  unfold commonInclusion
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (Matrix.blockDiagonal' (fun i => inclusion (V i) (m i)))ᴴ*
        ((PartVFiniteGradeInclusion.column (RecordSpace m))ᴴ*
          PartVFiniteGradeInclusion.column (RecordSpace m))*
        Matrix.blockDiagonal' (fun i => inclusion (V i) (m i)) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [PartVFiniteGradeInclusion.column_gram,Matrix.mul_one,
        Matrix.blockDiagonal'_conjTranspose,← Matrix.blockDiagonal'_mul]
      congr 1
      funext i
      exact inclusion_gram _ _

/-- These are precisely the individually derived occurrence columns,
followed only by their common coordinate extension. -/
theorem common_count_is_actual_inclusion (V : ι → U4)
    (c : ∀ i,ParticleSector (V i)) (m : ι → ℕ) (x : ι → EventPoint)
    (M : Set EventPoint) :
    commonCount V c m x M=commonInclusion V m*
      Matrix.blockDiagonal' (fun i => eventIndicator M (x i) •
        PartVTypeCounts.count (c i).val (m i))*(commonInclusion V m)ᴴ := by
  unfold commonCount commonInclusion PartVFiniteGradeInclusion.represented
  rw [Matrix.conjTranspose_mul,Matrix.blockDiagonal'_conjTranspose]
  have he : Matrix.blockDiagonal' (fun i => inclusion (V i) (m i))*
      Matrix.blockDiagonal' (fun i => eventIndicator M (x i) •
        PartVTypeCounts.count (c i).val (m i))*
      Matrix.blockDiagonal' (fun i => (inclusion (V i) (m i))ᴴ)=
      regionalCount V c m x M := by
    rw [← Matrix.blockDiagonal'_mul,← Matrix.blockDiagonal'_mul]
    unfold regionalCount
    congr 1
    funext i
    simp only [count,PartVRepresentedResolution.represented,Matrix.mul_smul,Matrix.smul_mul]
  calc
    _ = PartVFiniteGradeInclusion.column (RecordSpace m)*
        (Matrix.blockDiagonal' (fun i => inclusion (V i) (m i))*
          Matrix.blockDiagonal' (fun i => eventIndicator M (x i) •
            PartVTypeCounts.count (c i).val (m i))*
          Matrix.blockDiagonal' (fun i => (inclusion (V i) (m i))ᴴ))*
        (PartVFiniteGradeInclusion.column (RecordSpace m))ᴴ := by rw [he]
    _ = _ := by simp only [Matrix.mul_assoc]

def commonResolution (V : ι → U4) (m : ι → ℕ) :=
  PartVRepresentedResolution.complete (resolution V m) rfl
    (PartVFiniteGradeInclusion.column (RecordSpace m)) PartVFiniteGradeInclusion.column_gram

def commonWeights (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ι → ℕ)
    (x : ι → EventPoint) (M : Set EventPoint) : Option (Label V m) → ℂ :=
  PartVRepresentedResolution.completedWeight
    (fun z => eventIndicator M (x z.1)*weights V c m z)

theorem common_count_spectral (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ι → ℕ)
    (x : ι → EventPoint) (M : Set EventPoint) :
    weighted (commonResolution V m) (commonWeights V c m x M)=commonCount V c m x M := by
  rw [commonResolution,commonWeights,PartVRepresentedResolution.completed_count]
  rw [variable_count_spectral]
  rfl

def generatedCommon (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (m : ι → ℕ) :=
  PartVGeneratedState.selectedSuffix W k (PartVFiniteGradeInclusion.grade (RecordSpace m)) j

def generatedRestriction (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (m : ι → ℕ) :=
  PartVFiniteGradeInclusion.restricted (generatedCommon W k j m)

theorem generatedRestriction_positive (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (m : ι → ℕ) : (generatedRestriction W k j m).PosSemidef :=
  PartVFiniteGradeInclusion.restricted_positive _ (PartVGeneratedState.selected_positive _ _ _ _)

/-- V.1 fixes the entire joint restriction, not just its diagonal blocks.
There is no separately supplied density operator for each history. -/
theorem generatedRestriction_unique (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (m : ι → ℕ) (Q : Operator (RecordSpace m)) :
    (∀ A : Operator (RecordSpace m),(Q*A).trace=
      (generatedCommon W k j m*PartVFiniteGradeInclusion.represented A).trace) ↔
      Q=generatedRestriction W k j m := PartVFiniteGradeInclusion.unique_restriction _ _

theorem generated_variable_count (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ι → ℕ)
    (x : ι → EventPoint) (M : Set EventPoint) :
    (generatedCommon W k j m*commonCount V c m x M).trace=
      (generatedRestriction W k j m*weighted (resolution V m)
        (fun z => eventIndicator M (x z.1)*weights V c m z)).trace := by
  rw [variable_count_spectral]
  exact (PartVFiniteGradeInclusion.exact_pairing _ _).symm

/-- Complete the represented comparison by the identity off its range.
This is exactly zero extension of the operator coordinates; no state is
tensor-padded, and no participant is added. -/
theorem common_comparison_unitary (m : ι → ℕ)
    (U : Matrix.unitaryGroup (RecordSpace m) ℂ) :
    IsMatrixUnitary (PartVFiniteGradeInclusion.represented (U:Operator (RecordSpace m))+
      (1-PartVFiniteGradeInclusion.column (RecordSpace m)*
        (PartVFiniteGradeInclusion.column (RecordSpace m))ᴴ)) :=
  PartVFiniteGradeInclusion.complete_unitary U

theorem generated_variable_balance (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (VMinus VPlus : ι → U4) (cMinus : ∀ i,ParticleSector (VMinus i))
    (cPlus : ∀ i,ParticleSector (VPlus i)) (m : ι → ℕ)
    (U : Matrix.unitaryGroup (RecordSpace m) ℂ)
    (xMinus xPlus : ι → EventPoint) (M : Set EventPoint) :
    let R := generatedRestriction W k j m
    let P := resolution VMinus m
    let Q := resolution VPlus m
    let nMinus := fun z => eventIndicator M (xMinus z.1)*weights VMinus cMinus m z
    let nPlus := fun z => eventIndicator M (xPlus z.1)*weights VPlus cPlus m z
    (adjointAction (U:Operator (RecordSpace m)) R*regionalCount VPlus cPlus m xPlus M).trace-
      (R*regionalCount VMinus cMinus m xMinus M).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q U b).trace := by
  dsimp only
  have ht := density_weighted_balance (resolution VMinus m) (resolution VPlus m)
    rfl rfl U (generatedRestriction W k j m)
    (fun z => eventIndicator M (xMinus z.1)*weights VMinus cMinus m z)
    (fun z => eventIndicator M (xPlus z.1)*weights VPlus cPlus m z)
  rw [variable_count_spectral,variable_count_spectral] at ht
  exact ht

/-- This version permits every global unitary in the common grade,
including mixing with its representation complement. Completeness and
zero count on that complement are derived, not assumed as selection rules. -/
theorem arbitrary_common_grade_balance (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (VMinus VPlus : ι → U4) (cMinus : ∀ i,ParticleSector (VMinus i))
    (cPlus : ∀ i,ParticleSector (VPlus i)) (m : ι → ℕ)
    (U : Matrix.unitaryGroup (Word (PartVFiniteGradeInclusion.grade (RecordSpace m))) ℂ)
    (xMinus xPlus : ι → EventPoint) (M : Set EventPoint) :
    let R := generatedCommon W k j m
    let P := commonResolution VMinus m
    let Q := commonResolution VPlus m
    let nMinus := commonWeights VMinus cMinus m xMinus M
    let nPlus := commonWeights VPlus cPlus m xPlus M
    (adjointAction (U:Operator _) R*commonCount VPlus cPlus m xPlus M).trace-
      (R*commonCount VMinus cMinus m xMinus M).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q U b).trace := by
  dsimp only
  have ht := density_weighted_balance (commonResolution VMinus m) (commonResolution VPlus m)
    rfl rfl U (generatedCommon W k j m)
    (commonWeights VMinus cMinus m xMinus M) (commonWeights VPlus cPlus m xPlus M)
  rw [common_count_spectral,common_count_spectral] at ht
  exact ht











end
end PartVVariableOccurrenceApplication
