module
public import PartVCarrierAdvance
@[expose] public section

/-!
C0426 message 63: local history advances while the remaining carrier
operator is still unresolved. The zero-event projector acts on the FUTURE
HISTORY register, with identity on the full accompanying carrier algebra.
It is not a freely chosen projector on the carrier's polarization space.
No product state, independent carrier motion, or assigned arrival time is
assumed. R below is the complete (possibly correlated) source/history
operator. The identities hold for every R, hence for the operator obtained
from the earlier closed-refinement construction.
-/
namespace PartVCarrierHistory
open BoundaryV2
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option linter.unusedSectionVars false

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def liftCarrier (U : Operator κ) : Operator (σ × κ) :=
  (1 : Operator σ) ⊗ₖ U

theorem liftCarrier_mul (U V : Operator κ) :
    liftCarrier (σ:=σ) (U*V)=liftCarrier U*liftCarrier V := by
  simp only [liftCarrier,← Matrix.mul_kronecker_mul,one_mul]

theorem liftCarrier_unitary (U : Matrix.unitaryGroup κ ℂ) :
    IsMatrixUnitary (liftCarrier (σ:=σ) (U:Operator κ)) := by
  have hU : IsMatrixUnitary (U:Operator κ) := Unitary.mem_iff.mp U.property
  constructor
  · simp only [liftCarrier,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,hU.1,one_mul,Matrix.one_kronecker_one]
  · simp only [liftCarrier,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,hU.2,one_mul,Matrix.one_kronecker_one]

def recordBlock (R : Operator (Fin 4 × (σ × κ))) (μ ν : Fin 4) :
    Operator (σ × κ) := R.submatrix (fun p => (μ,p)) (fun p => (ν,p))

/-- Every coherent next-record block is retained. -/
def completeMove (U : Operator κ) (R : Operator (Fin 4 × (σ × κ))) :
    Operator (Fin 4 × (σ × κ)) :=
  adjointAction ((1:Operator (Fin 4)) ⊗ₖ liftCarrier U) R

theorem completeMove_block (U : Operator κ)
    (R : Operator (Fin 4 × (σ × κ))) (μ ν : Fin 4) :
    recordBlock (completeMove U R) μ ν =
      adjointAction (liftCarrier (σ:=σ) U) (recordBlock R μ ν) := by
  ext p q
  simp [recordBlock,completeMove,adjointAction,Matrix.mul_apply,
    Fintype.sum_prod_type,Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,
    Matrix.one_apply,apply_ite]

/-- One local-frame update: select the next history symbol, reindex its
remaining suffix, and apply the EXISTING relative unitary V for that child. -/
def childDescription (R : Operator (Fin 4 × (σ × κ)))
    (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) : Operator (σ × κ) :=
  adjointAction (liftCarrier (σ:=σ) (V:Operator κ))
    (recordBlock (completeMove (U:Operator κ) R) μ μ)

theorem childDescription_eq_ordered (R : Operator (Fin 4 × (σ × κ)))
    (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) :
    childDescription R U V μ =
      adjointAction (liftCarrier (σ:=σ) ((V:Operator κ)*(U:Operator κ)))
        (recordBlock R μ μ) := by
  rw [childDescription,completeMove_block,adjointAction_comp,← liftCarrier_mul]

theorem childDescription_positive (R : Operator (Fin 4 × (σ × κ)))
    (hR : R.PosSemidef) (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) :
    (childDescription R U V μ).PosSemidef := by
  rw [childDescription_eq_ordered]
  have hp : (recordBlock R μ μ).PosSemidef := hR.submatrix _
  simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
    hp.conjTranspose_mul_mul_same
      (liftCarrier (σ:=σ) ((V:Operator κ)*(U:Operator κ)))ᴴ

/-- The actual receiving event map acts on the unresolved history labels.
The carrier factors are left intact by the geometric event projector. -/
def zeroEvent (x : σ → EventPoint) : Operator (σ × κ) :=
  eventProjector (fun p : σ × κ => x p.1) {0}

theorem zeroEvent_eq_history_tensor (x : σ → EventPoint) :
    zeroEvent (κ:=κ) x = eventProjector x {0} ⊗ₖ (1:Operator κ) := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  by_cases hη : η=ξ <;> by_cases ha : a=b <;>
    simp [zeroEvent,eventProjector,Matrix.kroneckerMap_apply,Prod.mk.injEq,hη,ha]

def incidentChild (R : Operator (Fin 4 × (σ × κ)))
    (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4)
    (xChild : σ → EventPoint) : Operator (σ × κ) :=
  zeroEvent xChild * childDescription R U V μ * zeroEvent xChild

theorem incidentChild_exact (R : Operator (Fin 4 × (σ × κ)))
    (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (xChild : σ → EventPoint) :
    incidentChild R U V μ xChild =
      (eventProjector xChild {0} ⊗ₖ (1:Operator κ)) *
        adjointAction (liftCarrier (σ:=σ) ((V:Operator κ)*(U:Operator κ)))
          (recordBlock R μ μ) *
        (eventProjector xChild {0} ⊗ₖ (1:Operator κ)) := by
  rw [incidentChild,childDescription_eq_ordered,zeroEvent_eq_history_tensor]

theorem incidentChild_positive (R : Operator (Fin 4 × (σ × κ)))
    (hR : R.PosSemidef) (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4)
    (xChild : σ → EventPoint) : (incidentChild R U V μ xChild).PosSemidef := by
  have hp : (zeroEvent (κ:=κ) xChild)ᴴ=zeroEvent xChild :=
    eventProjector_selfadjoint _ _
  simpa only [incidentChild,hp] using
    (childDescription_positive R hR U V μ).conjTranspose_mul_mul_same (zeroEvent xChild)

theorem incidentChild_nonzero_iff (R : Operator (Fin 4 × (σ × κ)))
    (hR : R.PosSemidef) (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4)
    (xChild : σ → EventPoint) :
    incidentChild R U V μ xChild≠0 ↔ (incidentChild R U V μ xChild).trace≠0 :=
  not_congr (incidentChild_positive R hR U V μ xChild).trace_eq_zero_iff.symm

/-- The source expression for every observable of the arriving part.
The selected next-record block is the full conditional operator, not a
previous zero-event compression. Thus a carrier is allowed to remain
nonlocal through arbitrarily many earlier local-frame updates. -/
theorem delivered_expectation (R : Operator (Fin 4 × (σ × κ)))
    (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4)
    (xChild : σ → EventPoint) (A : Operator (σ × κ)) :
    (incidentChild R U V μ xChild * A).trace =
      (recordBlock R μ μ *
        adjointAction
          (liftCarrier (σ:=σ) ((V:Operator κ)*(U:Operator κ)))ᴴ
          (zeroEvent xChild * A * zeroEvent xChild)).trace := by
  rw [incidentChild,childDescription_eq_ordered]
  let T := liftCarrier (σ:=σ) ((V:Operator κ)*(U:Operator κ))
  let P := zeroEvent (κ:=κ) xChild
  change ((P * adjointAction T (recordBlock R μ μ) * P) * A).trace = _
  calc
    _ = (recordBlock R μ μ * (Tᴴ * P * A * P * T)).trace := by
      unfold adjointAction
      have h := Matrix.trace_mul_comm (P*T)
        (recordBlock R μ μ * Tᴴ * P * A)
      simpa only [Matrix.mul_assoc] using h
    _ = _ := by simp only [T,P,adjointAction,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

/-- Positivity at the endpoint follows from a source algebra element,
not from a new assumed density or an independent carrier-state model.
Every positive source operator has such a Gram representation. -/
theorem source_endpoint (S : Operator (Fin 4 × (σ × κ)))
    (U V : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (xChild : σ → EventPoint) :
    (incidentChild (Sᴴ*S) U V μ xChild).PosSemidef ∧
      (incidentChild (Sᴴ*S) U V μ xChild≠0 ↔
        (incidentChild (Sᴴ*S) U V μ xChild).trace≠0) :=
  ⟨incidentChild_positive _ (Matrix.posSemidef_conjTranspose_mul_self S) U V μ xChild,
    incidentChild_nonzero_iff _ (Matrix.posSemidef_conjTranspose_mul_self S) U V μ xChild⟩







end
end PartVCarrierHistory
