module
public import PartVGeneratedStepLink
@[expose] public section

/-! The four child comparisons are one complete controlled unitary. Pulling
that known comparison through the actual Pauli dilation determines the
incoming coordinates. It is not an assumed intertwining equation. -/
namespace PartVCarrierDilationMatch
open BoundaryV2 ChallengeIV PartV3ClosedEntanglement
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

def control (U : Fin 4 → Operator κ) : Operator (Fin 4 × κ) :=
  fun p q => if p.1=q.1 then U p.1 p.2 q.2 else 0

theorem control_block (U : Fin 4 → Operator κ) (R : Operator (Fin 4 × κ))
    (μ ν : Fin 4) :
    block (adjointAction (control U) R) μ ν=
      U μ*block R μ ν*(U ν)ᴴ := by
  ext a b
  simp [block,adjointAction,control,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,apply_ite]

theorem control_unitary (U : Fin 4 → Matrix.unitaryGroup κ ℂ) :
    IsMatrixUnitary (control (fun μ => (U μ:Operator κ))) := by
  let e := Matrix.reindexRingEquiv ℂ (Equiv.prodComm κ (Fin 4))
  have he : control (fun μ => (U μ:Operator κ))=
      e (Matrix.blockDiagonal (fun μ => (U μ:Operator κ))) := rfl
  have hs (A : Operator (κ × Fin 4)) : e Aᴴ=(e A)ᴴ := by ext i j; rfl
  have hu1 (μ : Fin 4) : (U μ:Operator κ)ᴴ*(U μ:Operator κ)=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp (U μ).property).1
  have hu2 (μ : Fin 4) : (U μ:Operator κ)*(U μ:Operator κ)ᴴ=1 := by
    simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp (U μ).property).2
  have h1 : (Matrix.blockDiagonal (fun μ => (U μ:Operator κ)))ᴴ*
      Matrix.blockDiagonal (fun μ => (U μ:Operator κ))=1 := by
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    simp only [hu1]
    exact Matrix.blockDiagonal_one
  have h2 : Matrix.blockDiagonal (fun μ => (U μ:Operator κ))*
      (Matrix.blockDiagonal (fun μ => (U μ:Operator κ)))ᴴ=1 := by
    rw [Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    simp only [hu2]
    exact Matrix.blockDiagonal_one
  constructor
  · rw [he,← hs,← map_mul,h1,map_one]
  · rw [he,← hs,← map_mul,h2,map_one]

def incomingComparison (V : U4) (U : Fin 4 → Operator κ) : Operator (Fin 4 × κ) :=
  (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ*control U*
    (pauliDirection V ⊗ₖ (1:Operator κ))

theorem window_unitary (V : U4) :
    IsMatrixUnitary (pauliDirection V ⊗ₖ (1:Operator κ)) := by
  constructor <;>
    simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,(pauliDirection_unitary V).1,
      (pauliDirection_unitary V).2,Matrix.one_mul,Matrix.one_kronecker_one]

theorem incomingComparison_unitary (V : U4) (U : Fin 4 → Matrix.unitaryGroup κ ℂ) :
    IsMatrixUnitary (incomingComparison V (fun μ => (U μ:Operator κ))) :=
  isMatrixUnitary_mul
    (isMatrixUnitary_mul (isMatrixUnitary_adjoint (window_unitary V)) (control_unitary U))
    (window_unitary V)

def matchedInput (V : U4) (U : Fin 4 → Operator κ) (R : Operator (Fin 4 × κ)) :=
  adjointAction (incomingComparison V U) R

theorem aligned_match (V : U4) (U : Fin 4 → Operator κ)
    (R : Operator (Fin 4 × κ)) :
    aligned V (matchedInput V U R)=adjointAction (control U) (aligned V R) := by
  unfold aligned matchedInput incomingComparison
  rw [adjointAction_comp,adjointAction_comp]
  congr 1
  calc
    _ = ((pauliDirection V ⊗ₖ (1:Operator κ))*
        (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ)*control U*
        (pauliDirection V ⊗ₖ (1:Operator κ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [(window_unitary V).2,Matrix.one_mul]

theorem matching_all_blocks (V : U4) (U : Fin 4 → Operator κ)
    (R : Operator (Fin 4 × κ)) (μ ν : Fin 4) :
    (pauliBranch V μ ⊗ₖ (1:Operator κ))*matchedInput V U R*
      (pauliBranch V ν ⊗ₖ (1:Operator κ))ᴴ=
        Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
          (U μ*block (aligned V R) μ ν*(U ν)ᴴ) := by
  rw [actual_receiving_block,aligned_match,control_block]

theorem matching_selected_child (V : U4) (U : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (R : Operator (Fin 4 × κ)) (μ : Fin 4) :
    (closedWithRetained V * Matrix.single (0:Fin 4) 0
      (matchedInput V (fun ν => (U ν:Operator κ)) R) * (closedWithRetained V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × κ))) μ μ=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
        adjointAction (U μ:Operator κ) (block (aligned V R) μ μ) := by
  rw [closed_output_block,aligned_match,control_block]
  rfl

theorem matching_input_unique (V : U4) (U : Fin 4 → Operator κ)
    (R Q : Operator (Fin 4 × κ))
    (h : complete V Q=complete V (matchedInput V U R)) : Q=matchedInput V U R := by
  have he (X : Operator (Fin 4 × κ)) :
      (column V)ᴴ*complete V X*column V=X := by
    calc
      _ = ((column V)ᴴ*column V)*X*((column V)ᴴ*column V) := by
        simp only [complete,Matrix.mul_assoc]
      _ = X := by rw [column_gram,Matrix.one_mul,Matrix.mul_one]
  exact (he Q).symm.trans ((congrArg (fun T => (column V)ᴴ*T*column V) h).trans (he _))






end
end PartVCarrierDilationMatch
