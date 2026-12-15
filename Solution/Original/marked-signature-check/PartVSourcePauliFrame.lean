module
public import PartVRepresentedSource
@[expose] public section

/-! The complete record has a matrix-unit window index. Before identifying
it with the Pauli word register, change that window index to the existing
Pauli frame on both sides. No state is normalized in this change of basis. -/
namespace PartVSourcePauliFrame
open BoundaryV2 ChallengeIV PartVSourceInclusion PartVOccurrenceProducts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

def boundaryBasis : M := windowToBoundary.symm windowPauliFrameᴴ

theorem boundaryBasis_unitary : IsMatrixUnitary boundaryBasis := by
  let e := windowToBoundary.symm
  have hs (A : M4) : e Aᴴ=(e A)ᴴ := by ext i j; rfl
  have h := isMatrixUnitary_adjoint windowPauliFrame_unitary
  change IsMatrixUnitary (e windowPauliFrameᴴ)
  constructor
  · rw [← hs,← map_mul,h.1,map_one]
  · rw [← hs,← map_mul,h.2,map_one]

def recordBasis : Operator (Fin 4 × Index) := (1:Operator (Fin 4)) ⊗ₖ boundaryBasis

theorem recordBasis_unitary : IsMatrixUnitary recordBasis := by
  constructor <;>
    simp only [recordBasis,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,boundaryBasis_unitary.1,boundaryBasis_unitary.2,
      Matrix.one_mul,Matrix.one_kronecker_one]

def pauliInclusion (V : U4) : Matrix FullRecord Source ℂ :=
  operatorLift recordBasis*sourceInclusion V

theorem pauliInclusion_gram (V : U4) : (pauliInclusion V)ᴴ*pauliInclusion V=1 := by
  rw [pauliInclusion,Matrix.conjTranspose_mul]
  calc
    _ = (sourceInclusion V)ᴴ*((operatorLift recordBasis)ᴴ*operatorLift recordBasis)*
        sourceInclusion V := by simp only [Matrix.mul_assoc]
    _ = 1 := by
      rw [operatorLift_gram _ recordBasis_unitary.1,Matrix.mul_one,sourceInclusion_gram]

theorem pauliInclusion_action (V : U4) (X : M) :
    pauliInclusion V*ᵥ vec X=
      vec (recordBasis*(closedColumn V*X*(closedColumn V)ᴴ)*recordBasisᴴ) := by
  rw [pauliInclusion,← Matrix.mulVec_mulVec,sourceInclusion_action,operatorLift_action]

def pauliOccurrenceInclusion (V : U4) (m : ℕ) :
    Matrix (Copies FullRecord m) (Copies Source m) ℂ := copyMap (pauliInclusion V) m

theorem pauliOccurrenceInclusion_gram (V : U4) (m : ℕ) :
    (pauliOccurrenceInclusion V m)ᴴ*pauliOccurrenceInclusion V m=1 :=
  copyMap_gram _ (pauliInclusion_gram V) m




end
end PartVSourcePauliFrame
