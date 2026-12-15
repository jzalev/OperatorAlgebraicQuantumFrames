module
public import PartVSupportedSectorMatch
public import ParentDerivedAlgebra
@[expose] public section

/-! Match the actual complete Part-IV block representation with Part V's
receiving Pauli coordinates. The same parent supplies all blocks, both
linking orientations, and all tensor factors. No support invariance of
an independently selected record class is assumed. -/
namespace PartVActualRepresentationMatch
open BoundaryV2 ChallengeIV PartVSourceInclusion PartVSourcePauliFrame
open PartVOccurrenceProducts PartVRegionalCount PartVSupportedSectorMatch
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def rawColumn (V : U4) : Matrix (Fin 4 × Index) Index ℂ :=
  fun p q => WindowPauliDilation.effect V p.1 p.2 q

def receivingFrame : Operator (Fin 4 × Index) :=
  recordOperator (fun μ => (windowBranch μ)ᴴ)

theorem receivingFrame_unitary : IsMatrixUnitary receivingFrame := by
  constructor
  · rw [receivingFrame,record_star,record_mul]
    ext ⟨μ,i⟩ ⟨ν,j⟩
    simp only [Matrix.conjTranspose_conjTranspose,(windowBranch_unitary μ).2,
      recordOperator,Matrix.one_apply,Prod.mk.injEq]
    by_cases h : μ=ν <;> simp [h]
  · rw [receivingFrame,record_star,record_mul]
    ext ⟨μ,i⟩ ⟨ν,j⟩
    simp only [Matrix.conjTranspose_conjTranspose,(windowBranch_unitary μ).1,
      recordOperator,Matrix.one_apply,Prod.mk.injEq]
    by_cases h : μ=ν <;> simp [h]

theorem closed_column_match (V : U4) : closedColumn V=receivingFrame*rawColumn V := by
  ext ⟨μ,i⟩ j
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,receivingFrame,recordOperator,
    rawColumn,closedColumn,PartVPropagation.branchStep]
  simp

theorem rawColumn_gram (V : U4) : (rawColumn V)ᴴ*rawColumn V=1 := by
  have h := closedColumn_gram V
  rw [closed_column_match,Matrix.conjTranspose_mul] at h
  simpa only [Matrix.mul_assoc,← Matrix.mul_assoc receivingFrameᴴ receivingFrame,
    receivingFrame_unitary.1,Matrix.one_mul] using h

def completeFrame : Operator (Fin 4 × Index) := recordBasis*receivingFrame

theorem completeFrame_unitary : IsMatrixUnitary completeFrame := by
  constructor
  · simp only [completeFrame,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc recordBasisᴴ recordBasis,recordBasis_unitary.1,
      Matrix.one_mul,receivingFrame_unitary.1]
  · simp only [completeFrame,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc receivingFrame receivingFrameᴴ,receivingFrame_unitary.2,
      Matrix.one_mul,recordBasis_unitary.2]

theorem pauli_inclusion_match (V : U4) :
    pauliInclusion V=operatorLift completeFrame*operatorLift (rawColumn V) := by
  rw [pauliInclusion,sourceInclusion,closed_column_match,operatorLift_mul,
    completeFrame,operatorLift_mul,Matrix.mul_assoc]

theorem raw_amplitude_matches_full (V : U4) (X : M) (a b : Fin 4) (i j : Index) :
    (rawColumn V*X*(rawColumn V)ᴴ) (a,i) (b,j)=DilationDefectImage.full V X a b i j := by
  rw [DilationDefectImage.full_block,WindowPauliDilation.full_record]
  simp only [rawColumn,Matrix.mul_apply,Matrix.conjTranspose_apply]

/-- Both linking orientations are carried by the same closed column. -/
def linkingColumn (V : U4) :
    Matrix (Fin 2 × (Fin 4 × Index)) (Fin 2 × Index) ℂ :=
  (1:Operator (Fin 2)) ⊗ₖ rawColumn V

theorem linkingColumn_gram (V : U4) : (linkingColumn V)ᴴ*linkingColumn V=1 := by
  rw [linkingColumn,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,rawColumn_gram,Matrix.one_kronecker_one]

theorem linking_block_match (V : U4)
    (X : Operator (Fin 2 × Index)) (a b : Fin 2) (p q : Fin 4 × Index) :
    (linkingColumn V*X*(linkingColumn V)ᴴ) (a,p) (b,q)=
      (rawColumn V*X.submatrix (fun i => (a,i)) (fun j => (b,j))*(rawColumn V)ᴴ) p q := by
  simp only [linkingColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,Fintype.sum_prod_type,Matrix.one_apply,
    Matrix.submatrix_apply]
  fin_cases b <;> simp

def generators (V : U4) : Set EndM :=
  ({S | ∃ (p q : Face) (x y : ℝ),S=ChallengeIV.spectralCorner V p q x y} ∪
   {S | ∃ (p q r : Face) (x y x' y' : ℝ),
     S=ParentDerivedAlgebra.connection V p q r x y x' y'})

theorem source_algebra_match (V : U4) :
    StarAlgebra.adjoin ℂ (generators V)=actualSectorAlgebra V :=
  ParentDerivedAlgebra.actual_transition_algebra V

theorem actual_represented_algebra (V : U4) :
    NonUnitalStarAlgebra.adjoin ℂ
      (insert (pauliInclusion V*(pauliInclusion V)ᴴ)
        ((PartVRepresentedResolution.represented (pauliInclusion V)) '' generators V))=
      image (actualSectorAlgebra V) (pauliInclusion V) (pauliInclusion_gram V) := by
  rw [← image_adjoin,source_algebra_match]

theorem actual_represented_sectors (V : U4) (Q : Operator FullRecord) :
    MinimalCentralIn
      (NonUnitalStarAlgebra.adjoin ℂ
        (insert (pauliInclusion V*(pauliInclusion V)ᴴ)
          ((PartVRepresentedResolution.represented (pauliInclusion V)) '' generators V)) : Set _) Q ↔
      ∃ P,IsMinimalCentralSectorProjection (actualSectorAlgebra V) P ∧
        PartVRepresentedResolution.represented (pauliInclusion V) P=Q := by
  rw [actual_represented_algebra]
  exact all_minimal _ _ (pauliInclusion_gram V) Q






end
end PartVActualRepresentationMatch
