module
public import PartVCarrierDilationMatch
public import PartVActualSourceState
@[expose] public section

/-! V.1 determines the incoming operator by trace agreement on the actual
blank-column inclusion. The receiving temporal corner is the one already
derived in V.0. Recovery and the V.2 child comparison then follow as
identities; no matching equation is supplied as a premise. -/
namespace PartVForcedIncomingRestriction
open BoundaryV2 ChallengeIV PartV3ClosedEntanglement PartVRepresentedSource
open PartVCarrierDilationMatch
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

local instance sourceCopyEq (m : ℕ) : DecidableEq
    (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) :=
  PartVOccurrenceProducts.copiesDecidableEq _ m

def receivingMap : Matrix (Fin 4 × (Fin 4 × κ)) (Fin 4 × κ) ℂ :=
  (1:Operator (Fin 4)) ⊗ₖ insertTemporal

def receivingOutput (S : Operator (Fin 4 × κ)) : Operator (Fin 4 × (Fin 4 × κ)) :=
  receivingMap*S*receivingMapᴴ

def incoming (V : U4) (S : Operator (Fin 4 × κ)) : Operator (Fin 4 × κ) :=
  restriction (column V) (receivingOutput S)

theorem receivingMap_gram :
    (receivingMap (κ:=κ))ᴴ*receivingMap (κ:=κ)=1 := by
  rw [receivingMap,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,insertTemporal_gram,Matrix.one_mul,
    Matrix.one_kronecker_one]

theorem incoming_formula (V : U4) (S : Operator (Fin 4 × κ)) :
    incoming V S=adjointAction (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ S := by
  unfold incoming restriction receivingOutput
  rw [column_eq,Matrix.conjTranspose_mul]
  calc
    _ = (pauliDirection V ⊗ₖ (1:Operator κ))ᴴ*
        ((receivingMap (κ:=κ))ᴴ*receivingMap)*S*
        ((receivingMap (κ:=κ))ᴴ*receivingMap)*
        (pauliDirection V ⊗ₖ (1:Operator κ)) := by
      simp only [receivingMap,Matrix.mul_assoc]
    _ = _ := by
      simp only [receivingMap_gram,Matrix.mul_one,adjointAction,
        Matrix.conjTranspose_conjTranspose]

theorem aligned_incoming (V : U4) (S : Operator (Fin 4 × κ)) :
    aligned V (incoming V S)=S := by
  rw [incoming_formula]
  exact congrFun (adjointAction_adjoint_inverse (window_unitary V)).2 S

theorem incoming_unique (V : U4) (S Q : Operator (Fin 4 × κ)) :
    (∀ A : Operator (Fin 4 × κ),(Q*A).trace=
      (receivingOutput S*(column V*A*(column V)ᴴ)).trace) ↔ Q=incoming V S :=
  restriction_unique _ _ Q

theorem complete_restriction (V : U4) (S : Operator (Fin 4 × κ)) :
    complete V (incoming V S)=receivingOutput S := by
  rw [PartV3SeparableTransfer.complete_eq_insert,aligned_incoming]
  rfl

theorem incoming_positive (V : U4) (S : Operator (Fin 4 × κ))
    (hS : S.PosSemidef) : (incoming V S).PosSemidef := by
  exact restriction_positive _ _ (by
    simpa only [receivingOutput,Matrix.conjTranspose_conjTranspose] using
      hS.conjTranspose_mul_mul_same (receivingMap (κ:=κ))ᴴ)

theorem forced_child_match (V : U4) (U : Fin 4 → Operator κ)
    (S : Operator (Fin 4 × κ)) (μ ν : Fin 4) :
    (closedWithRetained V * Matrix.single (0:Fin 4) 0
      (incoming V (adjointAction (control U) S)) * (closedWithRetained V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × κ))) μ ν=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ (U μ*block S μ ν*(U ν)ᴴ) := by
  rw [closed_output_block,aligned_incoming,control_block]

/-- The comparison on every child is the actual next comparison from the
same parent family, extended only by identity on the remaining history. -/
theorem actual_next_child_match (W : WindowUnitaryFamily) (k d L : ℕ)
    (r : Word k) (j : Word d)
    (S : Operator (Fin 4 × (Word L × (Index × Index)))) (μ : Fin 4) :
    let V := PartVPropagation.parent W (k+d) (futureLeaf k d r j)
    let U := fun ν => PartVCarrierHistory.liftCarrier (σ:=Word L)
      (PartVActualCarrierAdvance.nextComparison W k d r j ν:EndM)
    (closedWithRetained V * Matrix.single (0:Fin 4) 0
      (incoming V (adjointAction (control U) S)) * (closedWithRetained V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × (Word L × (Index × Index))))) μ μ=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ adjointAction (U μ) (block S μ μ) := by
  dsimp only
  rw [forced_child_match]
  rfl

def childComparisons (m L : ℕ)
    (G : Matrix.unitaryGroup (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup
      (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ) :
    Fin 4 → Matrix.unitaryGroup
      (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ :=
  fun μ => ⟨PartVCarrierHistory.liftCarrier (σ:=Word L) (↑(H μ*star G)),
    Unitary.mem_iff.mpr (by
      have hp := PartVCarrierHistory.liftCarrier_unitary (σ:=Word L) (H μ*star G)
      exact ⟨by simpa only [Matrix.star_eq_conjTranspose] using hp.1,
        by simpa only [Matrix.star_eq_conjTranspose] using hp.2⟩)⟩

/-- Apply the equality to the actual generated, source-compressed joint
record. Only the unitary frame representatives from the setup are inputs;
there is no density-operator or matching-equality premise. -/
theorem actual_generated_source_match (A : StarSubalgebra ℂ EndM) (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup
      (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup
      (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ)
    (μ ν : Fin 4) :
    let S := PartVActualSourceState.retainedContribution A W h ell k j L m F G
    let U := fun a => ((childComparisons m L G H a):
      Operator (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))
    let V := PartVPropagation.parent W k j
    (closedWithRetained V * Matrix.single (0:Fin 4) 0
      (incoming V (adjointAction (control U) S)) * (closedWithRetained V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator
        (Fin 4 × (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m)))) μ ν=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ (U μ*block S μ ν*(U ν)ᴴ) := by
  dsimp only
  exact forced_child_match _ _ _ μ ν

theorem actual_generated_incoming_positive (A : StarSubalgebra ℂ EndM) (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup
      (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup
      (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ) :
    let S := PartVActualSourceState.retainedContribution A W h ell k j L m F G
    let U := fun a => ((childComparisons m L G H a):
      Operator (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))
    (incoming (PartVPropagation.parent W k j) (adjointAction (control U) S)).PosSemidef := by
  dsimp only
  apply incoming_positive
  have hp := PartVActualSourceState.retainedContribution_positive A W h ell k j L m F G
  simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
    hp.conjTranspose_mul_mul_same (control (fun a =>
        ((childComparisons m L G H a):Operator
          (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))))ᴴ

/-- This endpoint uses the existing V.2 childDescription itself, rather
than a second operator merely resembling its formula. S is already in
the current frame, so its initial comparison is the identity. -/
theorem actual_v2_v3_match (A : StarSubalgebra ℂ EndM) (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup
      (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup
      (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m) ℂ)
    (μ : Fin 4) :
    let S := PartVActualSourceState.retainedContribution A W h ell k j L m F G
    let U := fun a => ((childComparisons m L G H a):
      Operator (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m))
    let V := PartVPropagation.parent W k j
    (closedWithRetained V * Matrix.single (0:Fin 4) 0
      (incoming V (adjointAction (control U) S)) * (closedWithRetained V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator
        (Fin 4 × (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.FullRecord m)))) μ μ=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
        PartVCarrierHistory.childDescription S 1 (H μ*star G) μ := by
  dsimp only
  rw [forced_child_match,PartVCarrierHistory.childDescription_eq_ordered]
  simp only [Submonoid.coe_mul,Submonoid.coe_one,Matrix.mul_one]
  rfl








end
end PartVForcedIncomingRestriction
