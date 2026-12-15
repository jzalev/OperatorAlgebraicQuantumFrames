module
public import PartVRegionalFourier
@[expose] public section

/-! Event-space components of the existing selected step. They are obtained
by multiplying that step by the existing event spectral projections, not
by supplying a motion kernel. All incoming/output density coherences are
retained. The identities do NOT assert unit displacement along a particle
direction or give an event an inertial direction. -/
namespace PartVEventStep
open BoundaryV2 PartVRegionalCount
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def projection (x : ι → EventPoint) (p : EventPoint) : Operator (ι × κ) :=
  eventProjector (fun a : ι × κ => x a.1) {p}

def coordinate (x : ι → EventPoint) (α : Fin 4) : Operator (ι × κ) :=
  coordinateObservable (fun a : ι × κ => x a.1) α

theorem projection_star (x : ι → EventPoint) (p : EventPoint) :
    (projection (κ:=κ) x p)ᴴ=projection x p :=
  eventProjector_selfadjoint _ _

theorem projection_tensor (x : ι → EventPoint) (p : EventPoint) :
    projection (κ:=κ) x p=eventProjector x {p} ⊗ₖ (1:Operator κ) := by
  ext ⟨η,a⟩ ⟨ξ,b⟩
  by_cases hη : η=ξ <;> by_cases ha : a=b <;>
    simp [projection,eventProjector,Matrix.kroneckerMap_apply,
      Prod.mk.injEq,hη,ha]

theorem projection_resolution (x : ι → EventPoint) :
    (∑ p∈BoundaryV2.eventSupport x,projection (κ:=κ) x p)=1 := by
  classical
  ext a b
  by_cases h : a=b
  · subst b
    have hi := indicator_atomic x Set.univ a.1
    simpa [projection,eventProjector,eventIndicator,Matrix.one_apply] using hi
  · simp [projection,eventProjector,h]

theorem coordinate_projection (x : ι → EventPoint) (p : EventPoint) (α : Fin 4) :
    coordinate (κ:=κ) x α*projection x p=(p α:ℂ) • projection x p := by
  classical
  ext a b
  by_cases hab : a=b
  · subst b
    by_cases hp : x a.1=p
    · simp [coordinate,projection,coordinateObservable,eventProjector,
        Matrix.mul_diagonal,hp,eventIndicator]
    · simp [coordinate,projection,coordinateObservable,eventProjector,
        Matrix.mul_diagonal,hp,eventIndicator]
  · simp [coordinate,projection,coordinateObservable,eventProjector,
      Matrix.mul_diagonal,hab]

theorem projection_coordinate (x : ι → EventPoint) (p : EventPoint) (α : Fin 4) :
    projection (κ:=κ) x p*coordinate x α=(p α:ℂ) • projection x p := by
  rw [show projection (κ:=κ) x p*coordinate x α=
      coordinate x α*projection x p from by
    unfold projection coordinate coordinateObservable eventProjector
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    exact mul_comm _ _]
  exact coordinate_projection x p α

def eventBlock (xMinus xPlus : ι → EventPoint) (U : Operator (ι × κ))
    (q p : EventPoint) : Operator (ι × κ) :=
  projection xPlus q*U*projection xMinus p

theorem block_sum_incoming (xMinus xPlus : ι → EventPoint)
    (U : Operator (ι × κ)) (q : EventPoint) :
    (∑ p∈BoundaryV2.eventSupport xMinus,eventBlock xMinus xPlus U q p)=
      projection xPlus q*U := by
  unfold eventBlock
  rw [← Matrix.mul_sum,projection_resolution,Matrix.mul_one]

theorem reconstruct_step (xMinus xPlus : ι → EventPoint)
    (U : Operator (ι × κ)) :
    (∑ q∈BoundaryV2.eventSupport xPlus,
      ∑ p∈BoundaryV2.eventSupport xMinus,eventBlock xMinus xPlus U q p)=U := by
  simp_rw [block_sum_incoming]
  rw [← Matrix.sum_mul,projection_resolution,Matrix.one_mul]

theorem step_determined_by_event_blocks (xMinus xPlus : ι → EventPoint)
    (U V : Operator (ι × κ))
    (h : ∀ q p,eventBlock xMinus xPlus U q p=eventBlock xMinus xPlus V q p) : U=V := by
  rw [← reconstruct_step xMinus xPlus U,← reconstruct_step xMinus xPlus V]
  simp_rw [h]

/-- Full off-diagonal output block; incoming p != p' terms are retained. -/
theorem density_event_block (xMinus xPlus : ι → EventPoint)
    (U R : Operator (ι × κ)) (q q' : EventPoint) :
    projection xPlus q*adjointAction U R*projection xPlus q'=
      ∑ p∈BoundaryV2.eventSupport xMinus,
        ∑ p'∈BoundaryV2.eventSupport xMinus,
          eventBlock xMinus xPlus U q p*R*(eventBlock xMinus xPlus U q' p')ᴴ := by
  have he :
      (∑ p∈BoundaryV2.eventSupport xMinus,eventBlock xMinus xPlus U q p)*R*
        (∑ p'∈BoundaryV2.eventSupport xMinus,eventBlock xMinus xPlus U q' p')ᴴ =
      ∑ p∈BoundaryV2.eventSupport xMinus,
        ∑ p'∈BoundaryV2.eventSupport xMinus,
          eventBlock xMinus xPlus U q p*R*(eventBlock xMinus xPlus U q' p')ᴴ := by
    simp only [Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.mul_sum]
    exact Finset.sum_comm
  rw [← he,block_sum_incoming,block_sum_incoming]
  simp only [adjointAction,Matrix.conjTranspose_mul,projection_star,Matrix.mul_assoc]

theorem event_block_pairing (x : ι → EventPoint) (R : Operator (ι × κ))
    (A : ι → Operator κ) (q : EventPoint) :
    (projection x q*R*projection x q*recordOperator A).trace=value R x A {q} := by
  let P : Operator (ι × κ) := projection x q
  have hp : P*P=P := eventProjector_idempotent _ _
  have hc : P*recordOperator A=recordOperator A*P := by
    simpa only [P,projection_tensor] using event_selection_commutes x A {q}
  calc
    _ = (P*(R*P*recordOperator A)).trace := by simp only [P,Matrix.mul_assoc]
    _ = ((R*P*recordOperator A)*P).trace := Matrix.trace_mul_comm _ _
    _ = (R*(P*(recordOperator A*P))).trace := by simp only [Matrix.mul_assoc]
    _ = (R*(P*(P*recordOperator A))).trace := by rw [← hc]
    _ = (R*(P*recordOperator A)).trace := by rw [← Matrix.mul_assoc P,hp]
    _ = _ := by rw [value,regional_as_event_selection,← projection_tensor]

/-- The event-space count uses all incoming density coherences. The array
A can be the already represented occurrence count from V.4(i). -/
theorem event_count_reconstruction (xMinus xPlus : ι → EventPoint)
    (U R : Operator (ι × κ)) (A : ι → Operator κ) (q : EventPoint) :
    value (adjointAction U R) xPlus A {q}=
      ∑ p∈BoundaryV2.eventSupport xMinus,
        ∑ p'∈BoundaryV2.eventSupport xMinus,
          (eventBlock xMinus xPlus U q p*R*
            (eventBlock xMinus xPlus U q p')ᴴ*recordOperator A).trace := by
  rw [← event_block_pairing,density_event_block xMinus xPlus U R q q]
  simp only [Matrix.sum_mul,Matrix.trace_sum]

/-- Actual event-coordinate difference for each event component of U.
This is an identity, not a postulated velocity or unit-distance law. -/
theorem coordinate_change_block (xMinus xPlus : ι → EventPoint)
    (U : Operator (ι × κ)) (q p : EventPoint) (α : Fin 4) :
    projection xPlus q*(coordinate xPlus α*U-U*coordinate xMinus α)*
      projection xMinus p=
      ((q α:ℂ)-(p α:ℂ)) • eventBlock xMinus xPlus U q p := by
  calc
    _ = (projection xPlus q*coordinate xPlus α)*(U*projection xMinus p)-
        (projection xPlus q*U)*(coordinate xMinus α*projection xMinus p) := by
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
    _ = _ := by
      rw [projection_coordinate,coordinate_projection,Matrix.smul_mul,
        Matrix.mul_smul]
      simp only [eventBlock,Matrix.mul_assoc,sub_smul]

def displacement (xMinus xPlus : ι → EventPoint)
    (U : Operator (ι × κ)) (α : Fin 4) : Operator (ι × κ) :=
  adjointAction Uᴴ (coordinate xPlus α)-coordinate xMinus α

theorem displacement_factored (xMinus xPlus : ι → EventPoint)
    (U : Matrix.unitaryGroup (ι × κ) ℂ) (α : Fin 4) :
    displacement xMinus xPlus (U:Operator (ι × κ)) α=
      (U:Operator (ι × κ))ᴴ*
        (coordinate xPlus α*(U:Operator (ι × κ))-
          (U:Operator (ι × κ))*coordinate xMinus α) := by
  have hU : IsMatrixUnitary (U:Operator (ι × κ)) := Unitary.mem_iff.mp U.property
  simp only [displacement,adjointAction,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_sub,← Matrix.mul_assoc,hU.1,Matrix.one_mul]









end
end PartVEventStep
