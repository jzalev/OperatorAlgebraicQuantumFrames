module
public import PartV6ConditionalMomentumStep
@[expose] public section

/-!
V.5(i) distinguishes two comparisons:
  * two snapshots, with their OWN conditional event selections;
  * one matched occurrence, selected at the RECEIVING event on both sides.
This module relates them for the actual generated selected-step density.
It does not identify the two event-coordinate maps or assume closure.
-/
namespace PartV6MatchedEventMomentum
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVRegionalResponse PartVRegionalFourier PartV6SpectralEventCurrent
open PartV6ConditionalMomentumStep
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def selection (x : ι → EventPoint) (Mregion : Set EventPoint) : Operator (ι × κ) :=
  eventProjector x Mregion ⊗ₖ (1:Operator κ)

omit [Fintype ι] [Fintype κ] in
theorem selection_star (x : ι → EventPoint) (Mregion : Set EventPoint) :
    (selection (κ:=κ) x Mregion)ᴴ=selection x Mregion := by
  simp only [selection,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    eventProjector_selfadjoint]

theorem selection_idempotent (x : ι → EventPoint) (Mregion : Set EventPoint) :
    selection (κ:=κ) x Mregion*selection x Mregion=selection x Mregion := by
  simp only [selection,← Matrix.mul_kronecker_mul,eventProjector_idempotent,
    Matrix.one_mul]

/-- Sandwiching the density selects the same regional functional. No
dephasing between compatible histories within that event is performed. -/
theorem selected_pairing (R : Operator (ι × κ)) (x : ι → EventPoint)
    (A : ι → Operator κ) (Mregion : Set EventPoint) :
    (selection x Mregion*R*selection x Mregion*recordOperator A).trace =
      value R x A Mregion := by
  let Q : Operator (ι × κ) := selection x Mregion
  have hc : Q*recordOperator A=recordOperator A*Q :=
    event_selection_commutes x A Mregion
  have hq : Q*Q=Q := selection_idempotent x Mregion
  change (Q*R*Q*recordOperator A).trace = _
  calc
    _ = (R*(Q*recordOperator A)*Q).trace := by
      simpa only [Matrix.mul_assoc] using
        Matrix.trace_mul_comm Q (R*Q*recordOperator A)
    _ = (R*Q*(recordOperator A*Q)).trace := by simp only [Matrix.mul_assoc]
    _ = (R*Q*(Q*recordOperator A)).trace := by rw [← hc]
    _ = (R*(Q*Q)*recordOperator A).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hq]
      simp only [value,regional_as_event_selection,selection,Q,Matrix.mul_assoc]

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m

theorem childComparison_record (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (mu : Fin 4) :
    (childComparison W k j L m mu : Operator (Word L × Copies Source m)) =
      recordOperator (fun _ : Word L => copyMap
        (PartVActualCarrierAdvance.nextComparison W k 0 j () mu : EndM) m) := by
  ext p q
  by_cases h : p.1=q.1 <;>
    simp [childComparison,recordOperator,Matrix.kroneckerMap_apply,Matrix.one_apply,h]

theorem childComparison_selection (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (mu : Fin 4) (x : Word L → EventPoint)
    (Mregion : Set EventPoint) :
    selection x Mregion * (childComparison W k j L m mu :
        Operator (Word L × Copies Source m)) =
      (childComparison W k j L m mu : Operator (Word L × Copies Source m)) *
        selection x Mregion := by
  rw [childComparison_record]
  exact event_selection_commutes x _ Mregion

def selectedSource (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Mregion : Set EventPoint) :
    Operator (Word L × Copies Source 1) :=
  let Q : Operator (Word L × Copies Source 1) :=
    selection (pauliFourierEventPosition L (a (k+1) (j,mu) L)) Mregion
  Q*incomingSource W k j L 1 mu*Q

theorem selectedSource_positive (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Mregion : Set EventPoint) :
    (selectedSource W a k L j mu Mregion).PosSemidef := by
  simpa only [selectedSource,selection_star] using
    (incomingSource_positive W k j L 1 mu).conjTranspose_mul_mul_same
      (selection (pauliFourierEventPosition L (a (k+1) (j,mu) L)) Mregion)

/-- The incoming selection uses the RECEIVING coordinate map on the same
matched compatible components, as required in V.5(i). -/
theorem selected_density_update (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Mregion : Set EventPoint) :
    let Q : Operator (Word L × Copies Source 1) :=
      selection (pauliFourierEventPosition L (a (k+1) (j,mu) L)) Mregion
    Q*afterDensity W k L j mu*Q =
      adjointAction (childComparison W k j L 1 mu)
        (selectedSource W a k L j mu Mregion) := by
  intro Q
  let U : Operator (Word L × Copies Source 1) := childComparison W k j L 1 mu
  have hc : Q*U=U*Q := childComparison_selection W k L 1 j mu _ Mregion
  have hs : Qᴴ=Q := selection_star _ _
  have hd : Uᴴ*Q=Q*Uᴴ := by
    simpa only [Matrix.conjTranspose_mul,hs] using congrArg Matrix.conjTranspose hc
  change Q*(U*incomingSource W k j L 1 mu*Uᴴ)*Q =
    U*(Q*incomingSource W k j L 1 mu*Q)*Uᴴ
  calc
    _ = (Q*U)*incomingSource W k j L 1 mu*(Uᴴ*Q) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc,hd]; simp only [Matrix.mul_assoc]

def matchedChange (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Pm Pp : Word L → EndM)
    (alpha : Fin 4) (Mregion : Set EventPoint) : ℂ :=
  let xp := pauliFourierEventPosition L (a (k+1) (j,mu) L)
  value (afterDensity W k L j mu) xp (afterMomentum W a k L j mu Pp alpha) Mregion -
    value (incomingSource W k j L 1 mu) xp
      (beforeMomentum W a k L j mu Pm alpha) Mregion

theorem matched_change_pairing (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Pm Pp : Word L → EndM)
    (alpha : Fin 4) (Mregion : Set EventPoint) :
    matchedChange W a k L j mu Pm Pp alpha Mregion =
      (selectedSource W a k L j mu Mregion *
        (adjointAction (childComparison W k j L 1 mu :
          Operator (Word L × Copies Source 1))ᴴ
          (recordOperator (afterMomentum W a k L j mu Pp alpha)) -
            recordOperator (beforeMomentum W a k L j mu Pm alpha))).trace := by
  dsimp only [matchedChange]
  rw [← selected_pairing,← selected_pairing]
  rw [selected_density_update]
  exact observable_change _ _ _ _

/-- Difference between two-snapshot comparison and one-occurrence balance.
The correction uses the ACTUAL distinct conditional event projectors. -/
theorem snapshot_vs_matched (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (Pm Pp : Word L → EndM)
    (alpha : Fin 4) (Mm Mp : Set EventPoint) :
    fullChange W a k L j mu Pm Pp alpha Mm Mp =
      matchedChange W a k L j mu Pm Pp alpha Mp +
        (incomingSource W k j L 1 mu *
          ((selection (pauliFourierEventPosition L (a (k+1) (j,mu) L)) Mp -
            selection (incomingPosition L (a k j (1+L)) mu) Mm) *
              recordOperator (beforeMomentum W a k L j mu Pm alpha))).trace := by
  simp only [fullChange,matchedChange,value,beforeRegional,afterRegional,
    regional_as_event_selection,selection,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.trace_sub]
  abel










end
end PartV6MatchedEventMomentum
