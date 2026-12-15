module
public import PartVVariableOccurrenceClosedStep
@[expose] public section

/-! Apply variable occurrence counts to the EXISTING V.2 joint source.
The ambient index and source density are fixed before choosing coordinates
for the direct sum. No dimension bound is used as an extra time advance. -/
namespace PartVVariableOccurrenceActualSource
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVInteractionBalance
open PartVVariableOccurrenceApplication PartVInteractionApplication
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m
local instance configEq (V : U4) (m : ℕ) :
    DecidableEq (Copies (PartVParticleSupport.ParticleSector V) m) :=
  copiesDecidableEq _ m

/-- A finite family always fits in a common finite comparison. This is
only an existence bound for coordinates; the application below keeps
the given n and original V.2 source, instead of prescribing an advance. -/
theorem exists_common_coordinates (L : ℕ) (m : ι → ℕ) :
    ∃ n : ℕ,Nonempty (RecordSpace m ↪ (Word L × Copies FullRecord n)) := by
  let d := Fintype.card (RecordSpace m)
  have hc : d≤Fintype.card (Word L × Copies FullRecord d) := by
    rw [Fintype.card_prod,word_card,Fintype.card_congr (PartVActualSourceState.orderedWord d),
      word_card]
    calc
      d ≤ 4^d := (d.lt_pow_self (by decide : 1<4)).le
      _ ≤ 4^(4*d) := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ 4^L*4^(4*d) := by
        have hp : 1≤4^L := Nat.one_le_pow _ _ (by decide)
        simpa only [one_mul] using Nat.mul_le_mul_right (4^(4*d)) hp
  exact ⟨d,⟨(Fintype.equivFin (RecordSpace m)).toEmbedding.trans
    ((Fin.castLEEmb hc).trans
      (Fintype.equivFin (Word L × Copies FullRecord d)).symm.toEmbedding)⟩⟩

def placedCount (V : ι → U4) (c : ∀ i,PartVParticleSupport.ParticleSector (V i))
    (m : ι → ℕ) (e : RecordSpace m ↪ κ) (x : ι → EventPoint) (M : Set EventPoint) :
    Operator κ :=
  let E := PartVFiniteGradeInclusion.coordinateColumn e
  E*regionalCount V c m x M*Eᴴ

def placedResolution (V : ι → U4) (m : ι → ℕ) (e : RecordSpace m ↪ κ) :=
  PartVRepresentedResolution.complete (resolution V m) rfl
    (PartVFiniteGradeInclusion.coordinateColumn e) (PartVFiniteGradeInclusion.coordinate_gram e)

theorem placed_count_spectral (V : ι → U4) (c : ∀ i,PartVParticleSupport.ParticleSector (V i))
    (m : ι → ℕ) (e : RecordSpace m ↪ κ) (x : ι → EventPoint) (M : Set EventPoint) :
    weighted (placedResolution V m e) (commonWeights V c m x M)=placedCount V c m e x M := by
  rw [placedResolution,commonWeights,PartVRepresentedResolution.completed_count,
    variable_count_spectral]
  rfl

/-- The input is the original joint operator restricted by V.1. All of
its cross-history blocks remain in that restriction. -/
theorem restriction_unique (m : ι → ℕ) (e : RecordSpace m ↪ κ) (R : Operator κ)
    (Q : Operator (RecordSpace m)) :
    (∀ A : Operator (RecordSpace m),(Q*A).trace=
      (R*(PartVFiniteGradeInclusion.coordinateColumn e*A*
        (PartVFiniteGradeInclusion.coordinateColumn e)ᴴ)).trace) ↔
      Q=(PartVFiniteGradeInclusion.coordinateColumn e)ᴴ*R*
        PartVFiniteGradeInclusion.coordinateColumn e :=
  PartVRepresentedSource.restriction_unique _ _ _

theorem placed_count_pairing (V : ι → U4) (c : ∀ i,PartVParticleSupport.ParticleSector (V i))
    (m : ι → ℕ) (e : RecordSpace m ↪ κ) (x : ι → EventPoint)
    (M : Set EventPoint) (R : Operator κ) :
    (R*placedCount V c m e x M).trace=
      (((PartVFiniteGradeInclusion.coordinateColumn e)ᴴ*R*
        PartVFiniteGradeInclusion.coordinateColumn e)*regionalCount V c m x M).trace :=
  (PartVRepresentedSource.restriction_trace _ _ _).symm

def actualClosedBlock (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (L n : ℕ)
    (U : Fin 4 → Matrix.unitaryGroup (Word L × Copies FullRecord n) ℂ) (mu : Fin 4) :=
  let V := PartVPropagation.parent W k j
  let S := PartVActualSourceState.firstJointRecord W k j L n
  (PartV3ClosedEntanglement.closedWithRetained V*Matrix.single (0:Fin 4) 0
    (PartVForcedIncomingRestriction.incoming V
      (adjointAction (PartVCarrierDilationMatch.control
        (fun a => (U a:Operator (Word L × Copies FullRecord n)))) S))*
    (PartV3ClosedEntanglement.closedWithRetained V)ᴴ :
    Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × (Word L × Copies FullRecord n)))) mu mu

theorem actual_closed_block_eq (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (L n : ℕ)
    (U : Fin 4 → Matrix.unitaryGroup (Word L × Copies FullRecord n) ℂ) (mu : Fin 4) :
    actualClosedBlock W k j L n U mu=Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
      adjointAction (U mu:Operator (Word L × Copies FullRecord n))
        (PartV3ClosedEntanglement.block (PartVActualSourceState.firstJointRecord W k j L n) mu mu) := by
  unfold actualClosedBlock
  rw [PartVForcedIncomingRestriction.forced_child_match]
  rfl

theorem actual_closed_variable_balance (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (L n : ℕ) (m : ι → ℕ) (e : RecordSpace m ↪ (Word L × Copies FullRecord n))
    (U : Fin 4 → Matrix.unitaryGroup (Word L × Copies FullRecord n) ℂ) (mu : Fin 4)
    (VMinus VPlus : ι → U4)
    (cMinus : ∀ i,PartVParticleSupport.ParticleSector (VMinus i))
    (cPlus : ∀ i,PartVParticleSupport.ParticleSector (VPlus i))
    (xMinus xPlus : ι → EventPoint) (M : Set EventPoint) :
    let R := PartV3ClosedEntanglement.block
      (PartVActualSourceState.firstJointRecord W k j L n) mu mu
    let P := placedResolution VMinus m e
    let Q := placedResolution VPlus m e
    let nMinus := commonWeights VMinus cMinus m xMinus M
    let nPlus := commonWeights VPlus cPlus m xPlus M
    (actualClosedBlock W k j L n U mu*
      ((1:Operator (Fin 4)) ⊗ₖ placedCount VPlus cPlus m e xPlus M)).trace-
      (R*placedCount VMinus cMinus m e xMinus M).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q (U mu) b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q (U mu) b).trace := by
  dsimp only
  rw [actual_closed_block_eq,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.trace_kronecker]
  have hblank : (Matrix.single (0:Fin 4) 0 (1:ℂ)).trace=1 := by simp
  simp only [hblank,one_mul]
  have ht := density_weighted_balance (placedResolution VMinus m e) (placedResolution VPlus m e)
    rfl rfl (U mu)
    (PartV3ClosedEntanglement.block (PartVActualSourceState.firstJointRecord W k j L n) mu mu)
    (commonWeights VMinus cMinus m xMinus M) (commonWeights VPlus cPlus m xPlus M)
  rw [placed_count_spectral,placed_count_spectral] at ht
  exact ht







end
end PartVVariableOccurrenceActualSource
