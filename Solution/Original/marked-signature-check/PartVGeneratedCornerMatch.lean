module
public import PartVForcedIncomingRestriction
@[expose] public section

/-! Identify the receiving temporal-corner expression with the original
generated global corner, after the specified prefix and source restriction.
This closes the distinction between an arbitrary supported output and the
output actually obtained from Omega. -/
namespace PartVGeneratedCornerMatch
open BoundaryV2 ChallengeIV PartVPropagation PartVReceivingFrame
open PartVGeneratedState PartVActualSourceState PartV3ClosedEntanglement
open PartVForcedIncomingRestriction PartVCarrierDilationMatch
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

local instance sourceCopyEq (m : ℕ) : DecidableEq
    (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) :=
  PartVOccurrenceProducts.copiesDecidableEq _ m

def shuffle : ((Fin 4 × κ) × Fin 4) ≃ Fin 4 × (Fin 4 × κ) where
  toFun p := (p.1.1,(p.2,p.1.2))
  invFun p := ((p.1,p.2.2),p.2.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def place := Matrix.reindexRingEquiv ℂ (shuffle (κ:=κ))

theorem place_star (X : Operator ((Fin 4 × κ) × Fin 4)) :
    place Xᴴ=(place X)ᴴ := by ext i j; rfl

def corner (P : M4) (R : Operator (Fin 4 × κ)) :
    Operator (Fin 4 × (Fin 4 × κ)) := place (R ⊗ₖ P)

def lift (T : Operator (Fin 4 × κ)) : Operator (Fin 4 × (Fin 4 × κ)) :=
  place (T ⊗ₖ (1:M4))

theorem lift_action (T R : Operator (Fin 4 × κ)) (P : M4) :
    adjointAction (lift T) (corner P R)=corner P (adjointAction T R) := by
  simp only [lift,corner,adjointAction,← place_star,← map_mul,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem temporal_basis_action (R : Operator (Fin 4 × κ)) :
    adjointAction (place ((1:Operator (Fin 4 × κ)) ⊗ₖ windowPauliFrameᴴ))
      (corner (windowToBoundary (pauliLine 0)) R)=
        corner (Matrix.single (0:Fin 4) 0 (1:ℂ)) R := by
  simp only [corner,adjointAction,← place_star,← map_mul,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  have he := boundaryInPauliCoordinates_pauliLine 0
  simp only [boundaryInPauliCoordinates,adjointAction,
    Matrix.conjTranspose_conjTranspose,boundaryMatrixUnit] at he
  rw [Matrix.conjTranspose_conjTranspose,he]

theorem corner_receiving (S : Operator (Fin 4 × κ)) :
    corner (Matrix.single (0:Fin 4) 0 (1:ℂ)) S=receivingOutput S := by
  ext ⟨μ,⟨i,a⟩⟩ ⟨ν,⟨j,b⟩⟩
  have he := complete_block (1:U4) (incoming (1:U4) S) μ ν i j a b
  rw [complete_restriction,aligned_incoming] at he
  change S (μ,a) (ν,b)*Matrix.single (0:Fin 4) 0 (1:ℂ) i j = _
  rw [he]
  simp only [Matrix.kroneckerMap_apply,block,Matrix.submatrix_apply]
  ring

def historyCoordinate (k : ℕ) (j : Word k) (L m : ℕ)
    (p : Fin 4 × (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m)) :
    Word (k+((1+L)+4*m)) :=
  PartVHistoryConsistency.append k ((1+L)+4*m) j
    (futureCoordinates (1+L) m (firstWord L (p.1,p.2.1),p.2.2))

def selectedGlobal (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (L m : ℕ) :
    Operator (Fin 4 × (Fin 4 ×
      (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))) :=
  (state W (k+((1+L)+4*m))).submatrix
    (fun p => (historyCoordinate k j L m (p.1,p.2.2),windowIndexEquiv.symm p.2.1))
    (fun p => (historyCoordinate k j L m (p.1,p.2.2),windowIndexEquiv.symm p.2.1))

theorem state_factor (W : WindowUnitaryFamily) (n : ℕ) (hn : 0<n) :
    state W n=historyDensity W n (pauliLine 0) ⊗ₖ pauliLine 0 := by
  cases n with
  | zero => omega
  | succ n => exact state_current_corner W n

theorem selectedGlobal_corner (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) :
    selectedGlobal W k j L m=corner (windowToBoundary (pauliLine 0))
      (firstJointRecord W k j L m) := by
  unfold selectedGlobal
  rw [state_factor W _ (by omega)]
  ext ⟨μ,⟨i,⟨η,a⟩⟩⟩ ⟨ν,⟨v,⟨ξ,b⟩⟩⟩
  rfl

theorem selectedGlobal_receiving (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) :
    adjointAction
      (place ((1:Operator (Fin 4 ×
        (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))) ⊗ₖ
          windowPauliFrameᴴ)) (selectedGlobal W k j L m)=
      receivingOutput (firstJointRecord W k j L m) := by
  rw [selectedGlobal_corner,temporal_basis_action,corner_receiving]

theorem source_comparison_from_generated (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ)
    (Q T : Operator (Fin 4 ×
      (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))) :
    adjointAction (lift T)
      (adjointAction (lift Q)
        (adjointAction
          (place ((1:Operator (Fin 4 ×
            (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))) ⊗ₖ
              windowPauliFrameᴴ)) (selectedGlobal W k j L m)))=
      receivingOutput (adjointAction T (adjointAction Q (firstJointRecord W k j L m))) := by
  rw [selectedGlobal_corner,temporal_basis_action,lift_action,lift_action,corner_receiving]

theorem lift_unitary (T : Operator (Fin 4 × κ)) (hT : IsMatrixUnitary T) :
    IsMatrixUnitary (lift T) := by
  constructor <;>
    simp only [lift,← place_star,← map_mul,Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hT.1,hT.2,
      Matrix.one_mul,Matrix.one_kronecker_one,map_one]

/-- The actual generated global corner is on the right. The incoming
operator on the left is its unique V.1 trace restriction, so recovery
is a statement about that same generated contribution. -/
theorem generated_corner_recovered (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (V : U4)
    (Q T : Operator (Fin 4 ×
      (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))) :
    complete V (incoming V
      (adjointAction T (adjointAction Q (firstJointRecord W k j L m))))=
    adjointAction (lift T)
      (adjointAction (lift Q)
        (adjointAction
          (place ((1:Operator (Fin 4 ×
            (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))) ⊗ₖ
              windowPauliFrameᴴ)) (selectedGlobal W k j L m))) := by
  rw [source_comparison_from_generated,complete_restriction]






end
end PartVGeneratedCornerMatch
