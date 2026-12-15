module
public import PartV6MatchedEventMomentum
public import Mathlib.LinearAlgebra.Matrix.Rank
@[expose] public section

/-!
V.6(iii)(h): exact comparison of a receiving event selection with the
earlier snapshot's own selection. The proof uses the FULL density
operator: no diagonal-density, equal-coordinate, or closure premise.

The actual applications below use the existing generated source and
recursive child comparison. EventCoefficientFamily remains the universal
event-observable argument of that existing implementation, not a newly
proved realization of event geometry. No momentum cancellation is claimed.
-/
namespace PartV6ConditionalEventBalance
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVRegionalResponse PartVRegionalFourier PartV6ConditionalMomentumStep
open PartV6MatchedEventMomentum
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def selected (P R : Operator ι) : Operator ι := P*R*P

theorem conjugate_mul (U : Matrix.unitaryGroup ι ℂ) (A B : Operator ι) :
    adjointAction (U:Operator ι) (A*B)=
      adjointAction (U:Operator ι) A*adjointAction (U:Operator ι) B := by
  have hu : IsMatrixUnitary (U:Operator ι) := Unitary.mem_iff.mp U.property
  simp only [adjointAction,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (U:Operator ι)ᴴ (U:Operator ι),hu.1,Matrix.one_mul]

theorem conjugate_inverse (U : Matrix.unitaryGroup ι ℂ) (A : Operator ι) :
    adjointAction (U:Operator ι) (adjointAction (U:Operator ι)ᴴ A)=A := by
  have hu : IsMatrixUnitary (U:Operator ι) := Unitary.mem_iff.mp U.property
  rw [adjointAction_comp,hu.2]
  simp only [adjointAction,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

theorem inverse_conjugate (U : Matrix.unitaryGroup ι ℂ) (A : Operator ι) :
    adjointAction (U:Operator ι)ᴴ (adjointAction (U:Operator ι) A)=A := by
  have hu : IsMatrixUnitary (U:Operator ι) := Unitary.mem_iff.mp U.property
  rw [adjointAction_comp,hu.1]
  simp only [adjointAction,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]

omit [DecidableEq ι] in
theorem conjugate_sub (U A B : Operator ι) :
    adjointAction U (A-B)=adjointAction U A-adjointAction U B := by
  simp only [adjointAction,Matrix.mul_sub,Matrix.sub_mul]

theorem selected_update (U : Matrix.unitaryGroup ι ℂ) (P R : Operator ι) :
    selected P (adjointAction (U:Operator ι) R)=
      adjointAction (U:Operator ι)
        (selected (adjointAction (U:Operator ι)ᴴ P) R) := by
  simp only [selected,conjugate_mul,conjugate_inverse]

theorem selected_trace (U : Matrix.unitaryGroup ι ℂ) (P R : Operator ι) :
    (selected P (adjointAction (U:Operator ι) R)).trace=
      (selected (adjointAction (U:Operator ι)ᴴ P) R).trace := by
  rw [selected_update]
  exact trace_adjointAction (Unitary.mem_iff.mp U.property).1

/-- Exact two-snapshot identity. The two event selectors need not agree;
the observables need not commute with either selector. -/
theorem selected_observable_comparison (U : Matrix.unitaryGroup ι ℂ)
    (Pm Pp R Om Op : Operator ι) :
    (selected Pp (adjointAction (U:Operator ι) R)*Op).trace-
      (selected Pm R*Om).trace =
      (selected (adjointAction (U:Operator ι)ᴴ Pp) R*
        (adjointAction (U:Operator ι)ᴴ Op-Om)).trace+
      ((selected (adjointAction (U:Operator ι)ᴴ Pp) R-selected Pm R)*Om).trace := by
  rw [← observable_change (selected (adjointAction (U:Operator ι)ᴴ Pp) R)
    (U:Operator ι) Om Op,← selected_update]
  simp only [Matrix.sub_mul,Matrix.trace_sub]
  ring

omit [DecidableEq ι] in
theorem selected_weight (P R : Operator ι) (hP : P*P=P) :
    (selected P R).trace=(R*P).trace := by
  unfold selected
  rw [Matrix.trace_mul_comm (P*R) P,← Matrix.mul_assoc,hP,Matrix.trace_mul_comm]

theorem pulled_selection_idempotent (U : Matrix.unitaryGroup ι ℂ)
    (P : Operator ι) (hP : P*P=P) :
    adjointAction (U:Operator ι)ᴴ P*adjointAction (U:Operator ι)ᴴ P=
      adjointAction (U:Operator ι)ᴴ P := by
  have hu : IsMatrixUnitary (U:Operator ι)ᴴ :=
    isMatrixUnitary_adjoint (Unitary.mem_iff.mp U.property)
  let V : Matrix.unitaryGroup ι ℂ := ⟨(U:Operator ι)ᴴ,Unitary.mem_iff.mpr hu⟩
  change adjointAction (V:Operator ι) P*adjointAction (V:Operator ι) P=_
  rw [← conjugate_mul V P P,hP]

theorem selected_weight_comparison (U : Matrix.unitaryGroup ι ℂ)
    (Pm Pp R : Operator ι) (hm : Pm*Pm=Pm) (hp : Pp*Pp=Pp) :
    (selected Pp (adjointAction (U:Operator ι) R)).trace-
      (selected Pm R).trace=
      (R*(adjointAction (U:Operator ι)ᴴ Pp-Pm)).trace := by
  rw [selected_trace,selected_weight _ _ (pulled_selection_idempotent U Pp hp),
    selected_weight _ _ hm,Matrix.mul_sub,Matrix.trace_sub]

omit [DecidableEq ι] in
/-- A bound, deliberately not a claim that density rank equals event
support rank. No positivity or maximal-rank assumption is needed. -/
theorem selected_rank_bound (P R : Operator ι) :
    (selected P R).rank≤min P.rank R.rank := by
  apply le_min
  · exact (Matrix.rank_mul_le_left (P*R) P).trans (Matrix.rank_mul_le_left P R)
  · exact (Matrix.rank_mul_le_left (P*R) P).trans (Matrix.rank_mul_le_right P R)

/-- The event projector counts eigenlines in its event fibre, not the
rank of the selected density operator. -/
theorem event_projector_rank (x : ι → EventPoint) (Mregion : Set EventPoint) :
    (eventProjector x Mregion).rank=Nat.card {i // x i∈Mregion} := by
  classical
  simp [eventProjector,Matrix.rank_diagonal,eventIndicator,Nat.card_eq_fintype_card]

omit [DecidableEq ι] in
theorem total_change_pairing (R Dloc Dinc : Operator ι) :
    (R*Dloc).trace+(R*Dinc).trace=(R*(Dloc+Dinc)).trace := by
  rw [Matrix.mul_add,Matrix.trace_add]

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m

/-- Actual generated source, actual child unitary, receiving Pauli-Fourier
event selection; no pure-state or local closure hypothesis. -/
theorem actual_selected_trace (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Mregion : Set EventPoint) :
    (selected
      (selection (κ:=Copies Source 1)
        (pauliFourierEventPosition L (a (k+1) (j,mu) L)) Mregion)
      (afterDensity W k L j mu)).trace=
      (selectedSource W a k L j mu Mregion).trace := by
  rw [show selected _ (afterDensity W k L j mu)=
      adjointAction (childComparison W k j L 1 mu)
        (selectedSource W a k L j mu Mregion) from
      selected_density_update W a k L j mu Mregion]
  exact trace_adjointAction (Unitary.mem_iff.mp
    (childComparison W k j L 1 mu).property).1

theorem actual_observable_comparison (W : WindowUnitaryFamily)
    (a : EventCoefficientFamily) (k L : ℕ) (j : Word k) (mu : Fin 4)
    (Mregion : Set EventPoint) (Om Op : Operator (Word L × Copies Source 1)) :
    let U := childComparison W k j L 1 mu
    let R := incomingSource W k j L 1 mu
    let Pm := selection (κ:=Copies Source 1)
      (incomingPosition L (a k j (1+L)) mu) Mregion
    let Pp := selection (κ:=Copies Source 1)
      (pauliFourierEventPosition L (a (k+1) (j,mu) L)) Mregion
    (selected Pp (afterDensity W k L j mu)*Op).trace-(selected Pm R*Om).trace=
      (selected (adjointAction (U:Operator _)ᴴ Pp) R*
        (adjointAction (U:Operator _)ᴴ Op-Om)).trace+
      ((selected (adjointAction (U:Operator _)ᴴ Pp) R-selected Pm R)*Om).trace := by
  dsimp only
  exact selected_observable_comparison (childComparison W k j L 1 mu) _ _ _ Om Op

theorem actual_weight_comparison (W : WindowUnitaryFamily)
    (a : EventCoefficientFamily) (k L : ℕ) (j : Word k) (mu : Fin 4)
    (Mregion : Set EventPoint) :
    let U := childComparison W k j L 1 mu
    let R := incomingSource W k j L 1 mu
    let Pm := selection (κ:=Copies Source 1)
      (incomingPosition L (a k j (1+L)) mu) Mregion
    let Pp := selection (κ:=Copies Source 1)
      (pauliFourierEventPosition L (a (k+1) (j,mu) L)) Mregion
    (selected Pp (afterDensity W k L j mu)).trace-(selected Pm R).trace=
      (R*(adjointAction (U:Operator _)ᴴ Pp-Pm)).trace := by
  dsimp only
  exact selected_weight_comparison (childComparison W k j L 1 mu) _ _ _
    (selection_idempotent _ _) (selection_idempotent _ _)

theorem actual_momentum_pairing (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Pm Pp : Word L → EndM)
    (alpha : Fin 4) (Mregion : Set EventPoint) :
    matchedChange W a k L j mu Pm Pp alpha Mregion=
      (selectedSource W a k L j mu Mregion*
        (adjointAction (childComparison W k j L 1 mu : Operator _)ᴴ
          (recordOperator (afterMomentum W a k L j mu Pp alpha))-
            recordOperator (beforeMomentum W a k L j mu Pm alpha))).trace :=
  matched_change_pairing W a k L j mu Pm Pp alpha Mregion


















end
end PartV6ConditionalEventBalance
