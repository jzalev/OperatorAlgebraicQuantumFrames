module
public import PartVVariableOccurrenceApplication
@[expose] public section

/-! The variable-occurrence comparison is applied to the literal closed
four-child dilation and a generated source corner. No incoming density,
range invariance or conservation equation is given as an extra premise. -/
namespace PartVVariableOccurrenceClosedStep
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVInteractionBalance
open PartVVariableOccurrenceApplication
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι : Type} [Fintype ι] [DecidableEq ι]

local instance configEq (V : U4) (m : ℕ) :
    DecidableEq (Copies (PartVParticleSupport.ParticleSector V) m) :=
  copiesDecidableEq _ m

abbrev Common (m : ι → ℕ) := Word (PartVFiniteGradeInclusion.grade (RecordSpace m))

def generatedFirst (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (m : ι → ℕ) :
    Operator (Fin 4 × Common m) :=
  (PartVGeneratedState.selectedSuffix W k
    (1+PartVFiniteGradeInclusion.grade (RecordSpace m)) j).submatrix
      (PartVActualSourceState.firstWord _) (PartVActualSourceState.firstWord _)

theorem generatedFirst_positive (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (m : ι → ℕ) : (generatedFirst W k j m).PosSemidef :=
  (PartVGeneratedState.selected_positive _ _ _ _).submatrix _

def incomingBlock (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (m : ι → ℕ) (mu : Fin 4) : Operator (Common m) :=
  PartV3ClosedEntanglement.block (generatedFirst W k j m) mu mu

theorem incomingBlock_positive (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (m : ι → ℕ) (mu : Fin 4) : (incomingBlock W k j m mu).PosSemidef :=
  (generatedFirst_positive W k j m).submatrix (fun a => (mu,a))

theorem full_dilation (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (m : ι → ℕ)
    (U : Fin 4 → Matrix.unitaryGroup (Common m) ℂ) (mu nu : Fin 4) :
    let V := PartVPropagation.parent W k j
    let S := generatedFirst W k j m
    (PartV3ClosedEntanglement.closedWithRetained V*Matrix.single (0:Fin 4) 0
      (PartVForcedIncomingRestriction.incoming V
        (adjointAction (PartVCarrierDilationMatch.control (fun a => (U a:Operator (Common m)))) S))*
      (PartV3ClosedEntanglement.closedWithRetained V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × Common m))) mu nu=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
        ((U mu:Operator (Common m))*PartV3ClosedEntanglement.block S mu nu*
          (U nu:Operator (Common m))ᴴ) := by
  dsimp only
  exact PartVForcedIncomingRestriction.forced_child_match _ _ _ mu nu

def closedBlock (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (m : ι → ℕ)
    (U : Fin 4 → Matrix.unitaryGroup (Common m) ℂ) (mu : Fin 4) :=
  let V := PartVPropagation.parent W k j
  let S := generatedFirst W k j m
  (PartV3ClosedEntanglement.closedWithRetained V*Matrix.single (0:Fin 4) 0
    (PartVForcedIncomingRestriction.incoming V
      (adjointAction (PartVCarrierDilationMatch.control (fun a => (U a:Operator (Common m)))) S))*
    (PartV3ClosedEntanglement.closedWithRetained V)ᴴ :
    Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × Common m))) mu mu

theorem closed_count (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (m : ι → ℕ)
    (U : Fin 4 → Matrix.unitaryGroup (Common m) ℂ) (mu : Fin 4)
    (V : ι → U4) (c : ∀ i,PartVParticleSupport.ParticleSector (V i))
    (x : ι → EventPoint) (M : Set EventPoint) :
    (closedBlock W k j m U mu*((1:Operator (Fin 4)) ⊗ₖ commonCount V c m x M)).trace=
      (adjointAction (U mu:Operator (Common m)) (incomingBlock W k j m mu)*
        commonCount V c m x M).trace := by
  rw [closedBlock,full_dilation,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.trace_kronecker]
  simp [incomingBlock,adjointAction]

/-- The counts may use different numbers of occurrence factors at
different histories. Both sides use the actual four-child closed block. -/
theorem closed_count_balance (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (m : ι → ℕ) (U : Fin 4 → Matrix.unitaryGroup (Common m) ℂ) (mu : Fin 4)
    (VMinus VPlus : ι → U4)
    (cMinus : ∀ i,PartVParticleSupport.ParticleSector (VMinus i))
    (cPlus : ∀ i,PartVParticleSupport.ParticleSector (VPlus i))
    (xMinus xPlus : ι → EventPoint) (M : Set EventPoint) :
    let R := incomingBlock W k j m mu
    let P := commonResolution VMinus m
    let Q := commonResolution VPlus m
    let nMinus := commonWeights VMinus cMinus m xMinus M
    let nPlus := commonWeights VPlus cPlus m xPlus M
    (closedBlock W k j m U mu*((1:Operator (Fin 4)) ⊗ₖ commonCount VPlus cPlus m xPlus M)).trace-
      (R*commonCount VMinus cMinus m xMinus M).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q (U mu) b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q (U mu) b).trace := by
  dsimp only
  rw [closed_count]
  have ht := density_weighted_balance (commonResolution VMinus m) (commonResolution VPlus m)
    rfl rfl (U mu) (incomingBlock W k j m mu)
    (commonWeights VMinus cMinus m xMinus M) (commonWeights VPlus cPlus m xPlus M)
  rw [common_count_spectral,common_count_spectral] at ht
  exact ht






end
end PartVVariableOccurrenceClosedStep
