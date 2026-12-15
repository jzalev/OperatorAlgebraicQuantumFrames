module
public import PartV6PropagatedIncidentCurrent
public import PartV6MassRootEvaluation
@[expose] public section

/-!
Disjoint factor copies are those of IV.4(i), not four child participants.
Compute their additive momentum operator before any event or composite
restriction. A zero result on this full space is NOT assumed or required
in place of the actual supported balance.
-/
namespace PartV6JointMomentumFactors
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalResponse
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance sourceCopyEq (n : ℕ) : DecidableEq (Copies Source n) := copiesDecidableEq _ n

theorem sub_kronecker {ι κ : Type*} (A B : Operator ι) (C : Operator κ) :
    (A-B) ⊗ₖ C=A ⊗ₖ C-B ⊗ₖ C := by
  ext i j
  exact sub_mul _ _ _

theorem kronecker_sub {ι κ : Type*} (A : Operator ι) (B C : Operator κ) :
    A ⊗ₖ (B-C)=A ⊗ₖ B-A ⊗ₖ C := by
  ext i j
  exact mul_sub _ _ _

def siteSum : (n : ℕ) → (Fin n → EndM) → Operator (Copies Source n)
  | 0, _ => 0
  | n+1, A => A 0 ⊗ₖ (1:Operator (Copies Source n))+
      (1:EndM) ⊗ₖ siteSum n (fun i => A i.succ)

theorem siteSum_sub (n : ℕ) (A B : Fin n → EndM) :
    siteSum n (fun i => A i-B i)=siteSum n A-siteSum n B := by
  induction n with
  | zero => simp only [siteSum,sub_self]
  | succ n ih =>
    simp only [siteSum,ih,sub_kronecker,kronecker_sub]
    abel

theorem siteSum_smul (n : ℕ) (A : Fin n → EndM) (z : ℂ) :
    siteSum n (fun i => z • A i)=z • siteSum n A := by
  induction n with
  | zero => simp only [siteSum,smul_zero]
  | succ n ih =>
    simp only [siteSum,ih,Matrix.smul_kronecker,Matrix.kronecker_smul,smul_add]

theorem siteSum_conjugate (U : Matrix.unitaryGroup Source ℂ)
    (n : ℕ) (A : Fin n → EndM) :
    adjointAction (copyMap (U:EndM) n)ᴴ (siteSum n A)=
      siteSum n (fun i => adjointAction (U:EndM)ᴴ (A i)) := by
  have hu : (U:EndM)ᴴ*(U:EndM)=1 := Unitary.coe_star_mul_self U
  induction n with
  | zero => simp [siteSum,adjointAction]
  | succ n ih =>
    have hc : (copyMap (U:EndM) n)ᴴ*copyMap (U:EndM) n=1 := copyMap_gram _ hu n
    change adjointAction ((U:EndM) ⊗ₖ copyMap (U:EndM) n)ᴴ
      (A 0 ⊗ₖ (1:Operator (Copies Source n))+
        (1:EndM) ⊗ₖ siteSum n (fun i => A i.succ))=
      adjointAction (U:EndM)ᴴ (A 0) ⊗ₖ (1:Operator (Copies Source n))+
        (1:EndM) ⊗ₖ siteSum n (fun i => adjointAction (U:EndM)ᴴ (A i.succ))
    simp only [adjointAction,Matrix.conjTranspose_conjTranspose] at ih ⊢
    simp only [Matrix.conjTranspose_kronecker,Matrix.mul_add,Matrix.add_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_one,hu,hc]
    rw [ih]

theorem siteSum_change (U : Matrix.unitaryGroup Source ℂ)
    (n : ℕ) (A B : Fin n → EndM) :
    adjointAction (copyMap (U:EndM) n)ᴴ (siteSum n B)-siteSum n A=
      siteSum n (fun i => adjointAction (U:EndM)ᴴ (B i)-A i) := by
  rw [siteSum_conjugate,siteSum_sub]

def localFactor (n : ℕ) (A : EndM) : Operator (Copies Source (n+1)) :=
  A ⊗ₖ (1:Operator (Copies Source n))

def incidentFactors (n : ℕ) (A : Fin n → EndM) : Operator (Copies Source (n+1)) :=
  (1:EndM) ⊗ₖ siteSum n A

theorem local_factor_change (U : Matrix.unitaryGroup Source ℂ)
    (n : ℕ) (A B : EndM) :
    adjointAction (copyMap (U:EndM) (n+1))ᴴ (localFactor n B)-localFactor n A=
      localFactor n (adjointAction (U:EndM)ᴴ B-A) := by
  have hu : (U:EndM)ᴴ*(U:EndM)=1 := Unitary.coe_star_mul_self U
  have hc := copyMap_gram (U:EndM) hu n
  change adjointAction ((U:EndM) ⊗ₖ copyMap (U:EndM) n)ᴴ
    (B ⊗ₖ (1:Operator (Copies Source n)))-A ⊗ₖ (1:Operator (Copies Source n))=
      (adjointAction (U:EndM)ᴴ B-A) ⊗ₖ (1:Operator (Copies Source n))
  simp only [adjointAction,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    Matrix.mul_one,hc,sub_kronecker]

theorem incident_factor_change (U : Matrix.unitaryGroup Source ℂ)
    (n : ℕ) (A B : Fin n → EndM) :
    adjointAction (copyMap (U:EndM) (n+1))ᴴ (incidentFactors n B)-incidentFactors n A=
      incidentFactors n (fun i => adjointAction (U:EndM)ᴴ (B i)-A i) := by
  have hu : (U:EndM)ᴴ*(U:EndM)=1 := Unitary.coe_star_mul_self U
  unfold incidentFactors
  simp only [adjointAction,Matrix.conjTranspose_conjTranspose]
  change ((U:EndM) ⊗ₖ copyMap (U:EndM) n)ᴴ*
    ((1:EndM) ⊗ₖ siteSum n B)*((U:EndM) ⊗ₖ copyMap (U:EndM) n)-_=_
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,Matrix.mul_one,hu,← kronecker_sub]
  congr 1
  simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using siteSum_change U n A B







end
end PartV6JointMomentumFactors
