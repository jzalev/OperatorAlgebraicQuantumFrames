module
public import PartVParticleInteraction
@[expose] public section

/-! Instantiate the complete comparison frames by the already derived
Part-II/III child-window recursion. The final balance has no independently
provided F,G,H frame family. -/
namespace PartVRecursiveInteraction
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVSourceInclusion
open PartVParticleSupport
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m
local instance configEq (V : U4) (m : ℕ) : DecidableEq (Copies (ParticleSector V) m) :=
  copiesDecidableEq _ m

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem copy_mul (A B : Operator ι) (m : ℕ) : copyMap (A*B) m=copyMap A m*copyMap B m := by
  induction m with
  | zero => simp [copyMap]
  | succ m ih =>
      simp only [copyMap,ih,Matrix.mul_kronecker_mul]

theorem copy_one (m : ℕ) : copyMap (1:Operator ι) m=1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [copyMap,ih,Matrix.one_kronecker_one]

theorem copy_star (U : Operator ι) (m : ℕ) :
    (copyMap U m)ᴴ=copyMap Uᴴ m := by
  induction m with
  | zero => simp [copyMap]
  | succ m ih =>
      change (U ⊗ₖ copyMap U m)ᴴ=Uᴴ ⊗ₖ copyMap Uᴴ m
      rw [Matrix.conjTranspose_kronecker,ih]

theorem copy_unitary (U : Operator ι) (hU : IsMatrixUnitary U) (m : ℕ) :
    IsMatrixUnitary (copyMap U m) := by
  constructor
  · exact copyMap_gram U hU.1 m
  · rw [copy_star,← copy_mul,hU.2,copy_one]

def recordAction (U : M) (m : ℕ) : Operator (Copies FullRecord m) :=
  copyMap (operatorLift ((1:Operator (Fin 4)) ⊗ₖ U)) m

theorem recordAction_one (m : ℕ) : recordAction (1:M) m=1 := by
  simp only [recordAction,Matrix.one_kronecker_one,operatorLift_one,copy_one]

theorem recordAction_mul (U V : M) (m : ℕ) :
    recordAction (U*V) m=recordAction U m*recordAction V m := by
  unfold recordAction
  rw [← copy_mul,← operatorLift_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul]

theorem recordAction_unitary (U : M) (hU : IsMatrixUnitary U) (m : ℕ) :
    IsMatrixUnitary (recordAction U m) := by
  have hA : IsMatrixUnitary ((1:Operator (Fin 4)) ⊗ₖ U) := by
    constructor <;> simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,hU.1,hU.2,Matrix.one_kronecker_one]
  have hB : IsMatrixUnitary (operatorLift ((1:Operator (Fin 4)) ⊗ₖ U)) := by
    constructor
    · exact operatorLift_gram _ hA.1
    · rw [← operatorLift_star,← operatorLift_mul,hA.2,operatorLift_one]
  exact copy_unitary _ hB m

def nextFrame (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (μ : Fin 4) (m : ℕ) :
    Matrix.unitaryGroup (Copies FullRecord m) ℂ :=
  ⟨recordAction (derivedChildWindow W k j μ) m,
    Unitary.mem_iff.mpr (recordAction_unitary _
      (derivedChildWindow_unitary W k j μ) m)⟩

def frame (W : WindowUnitaryFamily) : (k : ℕ) → Word k → (m : ℕ) →
    Matrix.unitaryGroup (Copies FullRecord m) ℂ
  | 0,_,_ => 1
  | k+1,(j,μ),m => nextFrame W k j μ m*frame W k j m

theorem frame_successor (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (μ : Fin 4) (m : ℕ) :
    (frame W (k+1) (j,μ) m : Operator (Copies FullRecord m))=
      recordAction (derivedChildWindow W k j μ) m*
        (frame W k j m : Operator (Copies FullRecord m)) := rfl

theorem actual_comparison (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (μ : Fin 4) (m : ℕ) :
    (frame W (k+1) (j,μ) m : Operator (Copies FullRecord m))*
      (frame W k j m : Operator (Copies FullRecord m))ᴴ=
      recordAction (derivedChildWindow W k j μ) m := by
  have hG : IsMatrixUnitary (frame W k j m : Operator (Copies FullRecord m)) :=
    Unitary.mem_iff.mp (frame W k j m).property
  rw [frame_successor,Matrix.mul_assoc,hG.2,Matrix.mul_one]

/-- This cumulative frame is exactly the established shared-root product,
extended to the represented occurrence space. It is not another dynamics. -/
theorem frame_matches_shared_root (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (d m : ℕ) (eta : Word d) :
    (frame W (k+d) (futureLeaf k d r eta) m : Operator (Copies FullRecord m))=
      recordAction (sharedRootWindowTransport W k r d eta) m*
        (frame W k r m : Operator (Copies FullRecord m)) := by
  induction d with
  | zero =>
      cases eta
      simp only [futureLeaf,splitWord,sharedRootWindowTransport,recordAction_one,
        Matrix.one_mul]
      rfl
  | succ d ih =>
      rcases eta with ⟨eta,mu⟩
      change (frame W ((k+d)+1) (futureLeaf k d r eta,mu) m:
        Operator (Copies FullRecord m))= _
      rw [frame_successor,sharedRootWindowTransport,recordAction_mul,ih]
      simp only [Matrix.mul_assoc]

theorem recursive_pointwise_balance (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ) (μ : Fin 4)
    (cMinus : ParticleSector (PartVPropagation.parent W k j))
    (cPlus : ParticleSector (PartVPropagation.parent W (k+1) (j,μ)))
    (x : Word L → EventPoint) :
    let F := frame W h ell m
    let G := frame W k j m
    let H := fun a => frame W (k+1) (j,a) m
    let S := contribution W h ell k j L m F G
    let R := PartVIncidentInteraction.incidentIncoming S μ x
    let U := PartVInteractionApplication.carrierUnitary L m G H μ
    let VMinus := PartVPropagation.parent W k j
    let VPlus := PartVPropagation.parent W (k+1) (j,μ)
    let P := PartVParticleInteraction.resolution VMinus L m
    let Q := PartVParticleInteraction.resolution VPlus L m
    let nMinus := fun z => weight VMinus cMinus m z.2
    let nPlus := fun z => weight VPlus cPlus m z.2
    (PartVCarrierHistory.incidentChild S 1 (H μ*star G) μ x*
      PartVRegionalCount.recordOperator (fun _ => PartVParticleSupport.count VPlus cPlus m)).trace-
      (R*PartVRegionalCount.recordOperator (fun _ => PartVParticleSupport.count VMinus cMinus m)).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*PartVInteractionBalance.diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*PartVInteractionBalance.coherence P Q U b).trace :=
  PartVParticleInteraction.actual_pointwise_balance W h ell k j L m
    (frame W h ell m) (frame W k j m) (fun a => frame W (k+1) (j,a) m)
    μ cMinus cPlus x




end
end PartVRecursiveInteraction
