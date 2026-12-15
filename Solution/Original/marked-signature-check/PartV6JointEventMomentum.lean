module
public import PartV6JointMomentumFactors
public import PartV6GeneratedCornerResponse
@[expose] public section

/-!
Construct all four momentum endpoints on ONE disjoint-factor occurrence
space. Local sectors are the actual retained central sectors. Each incident
slot uses the same W and its completed source parent, transported through
the existing shared root. The density operator is the generated joint
source, not a product of independently chosen density operators.

The finite component arrays expose the upstream temporal-basis realization.
This is the canonical fixed-count factor realization. Its identification
with the full linked IV.5 occurrence inclusions and their composite support
is not established just by these endpoint formulas or by a dimension count.
The result evaluates the supported balance residual. It does NOT set that
residual to zero on the full tensor space or assume its vanishing on the
actual event/composite support.
-/
namespace PartV6JointEventMomentum
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVPropagation
open PartV6CompletedLocalMomentum PartV6PropagatedIncidentCurrent
open PartV6JointMomentumFactors PartV6SpectralEventCurrent
open PartVRegionalCount PartVRegionalResponse PartV6MatchedEventMomentum
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance sourceCopyEq (n : ℕ) : DecidableEq (Copies Source n) := copiesDecidableEq _ n

abbrev Retained (V : U4) := ↥(ParentDerivedActiveResolution.activeSectors V)

def localMinus (V : U4) (v : ℝ) : EndM :=
  ∑ c : Retained V,parentCurrent V c.val 0 v

def localPlus (V : U4) (mu : Fin 4) (v : ℝ) : EndM :=
  ∑ c : Retained V,receivingCurrent V c.val mu v

def sourceSuffix (L : ℕ) (mu : Fin 4) (eta : Word L) : Word (1+L) :=
  futureLeaf 1 L ((),mu) eta

theorem source_parent_match (W : WindowUnitaryFamily) (k L : ℕ) (j : Word k)
    (mu : Fin 4) (eta : Word L) :
    PartV6PropagatedMassForce.sourceParent W k j (1+L) (sourceSuffix L mu eta)=
      completedParent W k L j mu eta :=
  PartVMomentumSourceMatch.completed_parent_eq W k L j mu eta

abbrev IncidentTypes (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (mu : Fin 4) :=
  (eta : Word L) → Fin m → Retained (completedParent W k L j mu eta)

def incidentMinus (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k) (mu : Fin 4)
    (c : IncidentTypes W k L m j mu) (v : Word L → Fin m → ℝ)
    (eta : Word L) (i : Fin m) : EndM :=
  carrierCurrent W k j (1+L) 0 (sourceSuffix L mu eta) () (c eta i).val (v eta i)

def incidentPlus (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k) (mu : Fin 4)
    (c : IncidentTypes W k L m j mu) (v : Word L → Fin m → ℝ)
    (eta : Word L) (i : Fin m) : EndM :=
  carrierCurrent W k j (1+L) 1 (sourceSuffix L mu eta) ((),mu) (c eta i).val (v eta i)

def incidentBase (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k) (mu : Fin 4)
    (c : IncidentTypes W k L m j mu) (eta : Word L) (i : Fin m) : EndM :=
  carrierCurrent W k j (1+L) 0 (sourceSuffix L mu eta) () (c eta i).val 1

theorem incident_component_evaluation (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (mu : Fin 4) (c : IncidentTypes W k L m j mu)
    (vm vp : Word L → Fin m → ℝ) (eta : Word L) (i : Fin m) :
    adjointAction (PartVActualCarrierAdvance.nextComparison W k 0 j () mu : EndM)ᴴ
        (incidentPlus W k L m j mu c vp eta i)-incidentMinus W k L m j mu c vm eta i=
      ((vp eta i-vm eta i:ℝ):ℂ) • incidentBase W k L m j mu c eta i :=
  carrier_component_change W k j (1+L) 0 (sourceSuffix L mu eta) () mu
    (c eta i).val (vm eta i) (vp eta i)

/-- The four endpoints, separately evaluated before forming the total. -/
def pLocalMinus (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (x : Word L → EventPoint) (v : ℝ) : Operator (Word L × Copies Source (m+1)) :=
  regional x (fun _ => localFactor m (localMinus (parent W k j) v)) {0}

def pLocalPlus (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k) (mu : Fin 4)
    (x : Word L → EventPoint) (v : ℝ) : Operator (Word L × Copies Source (m+1)) :=
  regional x (fun _ => localFactor m (localPlus (parent W k j) mu v)) {0}

def pIncidentMinus (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k) (mu : Fin 4)
    (x : Word L → EventPoint) (c : IncidentTypes W k L m j mu)
    (v : Word L → Fin m → ℝ) : Operator (Word L × Copies Source (m+1)) :=
  regional x (fun eta => incidentFactors m (incidentMinus W k L m j mu c v eta)) {0}

def pIncidentPlus (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k) (mu : Fin 4)
    (x : Word L → EventPoint) (c : IncidentTypes W k L m j mu)
    (v : Word L → Fin m → ℝ) : Operator (Word L × Copies Source (m+1)) :=
  regional x (fun eta => incidentFactors m (incidentPlus W k L m j mu c v eta)) {0}

theorem regional_step (W : WindowUnitaryFamily) (k L n : ℕ) (j : Word k)
    (mu : Fin 4) (x : Word L → EventPoint)
    (A B : Word L → Operator (Copies Source n)) :
    adjointAction (childComparison W k j L n mu : Operator (Word L × Copies Source n))ᴴ
        (regional x B {0})-regional x A {0}=
      regional x (fun eta =>
        adjointAction (copyMap
          (PartVActualCarrierAdvance.nextComparison W k 0 j () mu : EndM) n)ᴴ (B eta)-A eta) {0} := by
  rw [childComparison_record]
  simp only [regional,adjointAction,Matrix.conjTranspose_conjTranspose,
    record_star,record_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [← PartV6ConditionalMomentumStep.record_sub]
  congr 1
  funext eta
  exact (smul_sub _ _ _).symm

def localResidual (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (mu : Fin 4)
    (vm vp : ℝ) : EndM :=
  adjointAction (PartVActualCarrierAdvance.nextComparison W k 0 j () mu : EndM)ᴴ
    (localPlus (parent W k j) mu vp)-localMinus (parent W k j) vm

def evaluatedResidual (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k) (mu : Fin 4)
    (c : IncidentTypes W k L m j mu) (lm lp : ℝ)
    (vm vp : Word L → Fin m → ℝ) (eta : Word L) : Operator (Copies Source (m+1)) :=
  localFactor m (localResidual W k j mu lm lp)+
    incidentFactors m (fun i => ((vp eta i-vm eta i:ℝ):ℂ) •
      incidentBase W k L m j mu c eta i)

theorem regional_add (L n : ℕ) (x : Word L → EventPoint)
    (A B : Word L → Operator (Copies Source n)) :
    regional x A {0}+regional x B {0}=regional x (fun eta => A eta+B eta) {0} := by
  ext p q
  simp only [regional,recordOperator,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  split_ifs <;> simp [mul_add]

attribute [local irreducible] localMinus localPlus incidentMinus incidentPlus incidentBase

theorem four_endpoint_residual (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (mu : Fin 4) (x : Word L → EventPoint)
    (c : IncidentTypes W k L m j mu) (lm lp : ℝ) (vm vp : Word L → Fin m → ℝ) :
    let U := (childComparison W k j L (m+1) mu : Operator (Word L × Copies Source (m+1)))
    (adjointAction Uᴴ (pLocalPlus W k L m j mu x lp)-pLocalMinus W k L m j x lm)+
      (adjointAction Uᴴ (pIncidentPlus W k L m j mu x c vp)-
        pIncidentMinus W k L m j mu x c vm)=
      regional x (evaluatedResidual W k L m j mu c lm lp vm vp) {0} := by
  dsimp only
  unfold pLocalPlus pLocalMinus pIncidentPlus pIncidentMinus
  rw [regional_step,regional_step]
  rw [regional_add]
  apply congrArg (fun A : Word L → Operator (Copies Source (m+1)) => regional x A {0})
  funext eta
  rw [local_factor_change (PartVActualCarrierAdvance.nextComparison W k 0 j () mu) m,
    incident_factor_change (PartVActualCarrierAdvance.nextComparison W k 0 j () mu) m]
  have hi : (fun i => adjointAction
      (PartVActualCarrierAdvance.nextComparison W k 0 j () mu : EndM)ᴴ
      (incidentPlus W k L m j mu c vp eta i)-incidentMinus W k L m j mu c vm eta i)=
        (fun i => ((vp eta i-vm eta i:ℝ):ℂ) • incidentBase W k L m j mu c eta i) :=
    funext (fun i => incident_component_evaluation W k L m j mu c vm vp eta i)
  rw [hi]
  rfl

/-- Actual generated joint source and receiving-event selection. There
is no independent participant density matrix and no zero-balance input. -/
theorem actual_source_four_endpoint_pairing (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (mu : Fin 4) (a : PartV6ConditionalMomentumStep.EventCoefficientFamily)
    (c : IncidentTypes W k L m j mu) (lm lp : ℝ) (vm vp : Word L → Fin m → ℝ) :
    let x := pauliFourierEventPosition L (a (k+1) (j,mu) L)
    let R := incomingSource W k j L (m+1) mu
    let U := (childComparison W k j L (m+1) mu : Operator (Word L × Copies Source (m+1)))
    ((adjointAction U R)*(pLocalPlus W k L m j mu x lp+pIncidentPlus W k L m j mu x c vp)).trace-
      (R*(pLocalMinus W k L m j x lm+pIncidentMinus W k L m j mu x c vm)).trace=
        (R*regional x (evaluatedResidual W k L m j mu c lm lp vm vp) {0}).trace := by
  dsimp only
  rw [observable_change]
  have he := four_endpoint_residual W k L m j mu
    (pauliFourierEventPosition L (a (k+1) (j,mu) L)) c lm lp vm vp
  dsimp only at he
  have hs : ∀ U A B C D : Operator (Word L × Copies Source (m+1)),
      adjointAction Uᴴ (A+B)-(C+D)=
        (adjointAction Uᴴ A-C)+(adjointAction Uᴴ B-D) := by
    intro U A B C D
    simp only [adjointAction,Matrix.mul_add,Matrix.add_mul]
    abel
  rw [hs,he]







end
end PartV6JointEventMomentum
