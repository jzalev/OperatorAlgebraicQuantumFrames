module
public import Solution.MeasuredIntervals
@[expose] public section

/-!
# Child frame operators and event coordinates

D032 fixes an operator representative of each child frame. In the parent
coordinates it is the tensor product of Q with the Pauli matrix of the
recorded outcome. The trace inner product of D008 extracts its coefficients
in the four orthogonal extensions of Q. This calculation uses the actual
representatives of D030–D032. A rank-one projection by itself would lose
the phase of the operator spanning its range.

The coefficients give the same four readings as the recording blocks of
G008 and C028. At the next frame the calculation starts again in its own
basis. G025(a) transports the remaining terms back to the initial frame.
The resulting event map agrees with the one exhibited for G029 at every
finite continuation length. Different histories may have equal images.

S.III.3(ii,vi) fixes the ordered axes of comparison. At these axes it is
the reconstruction of the labelled children that excludes exchanging x
and z while keeping the operators fixed. An arbitrary diagonal observable
of D057 need not reconstruct those operators.
-/

namespace PalomarChallenge.ChildReading
open Part8Draft Part9Draft Part9Draft.ArcFamily Part9Draft.RecordGeometry
open Part9Draft.MeasurementRecovery Part9Draft.ParentRecovery MeasuredIntervals
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Hilbert–Schmidt coefficients of the child in the four extensions of Q. -/
def components (k : ℕ) (j : Word k) (μ : Fin 4) : EventPoint :=
  fun i => (Matrix.trace ((Q (k+1) (j,i))ᴴ * Q (k+1) (j,μ)) / (2:ℂ)^(k+1)).re

theorem components_value (k : ℕ) (j : Word k) (μ : Fin 4) :
    components k j μ = Pi.single μ 1 := by
  funext i
  rw [components, Q_pairing, Pi.single_apply]
  simp only [word_child_eq, Nat.cast_pow, Nat.cast_ofNat]
  split <;> simp

theorem components_read (k : ℕ) (j : Word k) (μ : Fin 4)
    {U : WindowOperator} (hu : IsMatrixUnitary U) :
    components k j μ = displacement (closedColumn U) μ :=
  (components_value k j μ).trans (displacement_eq hu μ).symm

theorem carrier_single (μ : Fin 4) : pauliCarrier (Pi.single μ 1) = pauli μ := by
  simp [pauliCarrier, Pi.single_apply, ite_smul]

theorem carrier_injective : Function.Injective pauliCarrier := by
  intro v w h
  have lin : LinearIndependent ℂ pauli := BoundaryV2.pauli_linearIndependent
  have ez : ∑ i, ((v i : ℂ) - (w i : ℂ)) • pauli i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr h
  have e := Fintype.linearIndependent_iff.mp lin _ ez
  funext i
  exact Complex.ofReal_injective (sub_eq_zero.mp (e i))

/-- A real vector reconstructs this child precisely when it is its coefficient vector. -/
theorem child_iff (k : ℕ) (j : Word k) (μ : Fin 4) (v : EventPoint) :
    Q k j ⊗ₖ pauliCarrier v = Q (k+1) (j,μ) ↔ v = components k j μ := by
  rw [components_value]
  change pauliExtension (Q k j) (pauliCarrier v) = pauliExtension (Q k j) (pauli μ) ↔ _
  rw [(pauliExtension_injective _ (Q_ne_zero k j)).eq_iff, ← carrier_single μ, carrier_injective.eq_iff]

/-- Agreement on the whole incoming space, regardless of the state of D033. -/
theorem same_child_iff_effects (k : ℕ) (j : Word k) {U : WindowOperator}
    (hu : IsMatrixUnitary U) (b : Fin 4 → EventPoint) :
    (∀ μ, Q k j ⊗ₖ pauliCarrier (b μ) = Q (k+1) (j,μ)) ↔ Reproduces U b := by
  rw [readings_iff hu, funext_iff]
  simp only [child_iff, components_read k j _ hu]

/-- Recover the first Pauli–Fourier row for each component. -/
theorem child_coefficients (k : ℕ) (j : Word k) (α s : Fin 4) :
    fourierCoefficient 1 (fun w => components k j w.2) α ((),s) =
      pauliCharacter s α / 4 := by
  have e : (fun w : Word 1 => components k j w.2) = Fourier.shortening := by
    funext w
    rcases w with ⟨⟨⟩,μ⟩
    exact (components_value k j μ).trans (Fourier.shortening_value μ).symm
  rw [e, Fourier.first_coefficient]

/-- Construct a path from the child coefficients in each local frame. -/
def fromChildren (T : Transports) : (n k : ℕ) → Word k → EventQuery n
  | 0, _, _, _ => 0
  | n+1, k, j, η =>
    let (μ,ξ) := splitFirst n η
    components k j μ + (T k j μ)⁻¹ *ᵥ fromChildren T n (k+1) (j,μ) ξ

theorem position (T : Transports) (n k : ℕ) (j : Word k) (η : Word n) :
    fromChildren T n k j η = rootedEventPosition T n k j η := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [← firstWord_splitFirst n η]
    simp only [fromChildren, rootedEventPosition, splitFirst_firstWord, components_value, ih]

/-- For the exhibited family the calculated path is exactly the event map. -/
theorem in_exhibit (p : Arc) (n k : ℕ) (j : Word k) (η : Word n) :
    fromChildren (geometry p).transport n k j η = (geometry p).events k j n η :=
  position _ n k j η

/-- Recover the D032 operator in the local basis before transporting a suffix.
No event coordinate, reading condition or metric is supplied as input. -/
theorem reconstructs (p : Arc) (k : ℕ) (j : Word k) (μ : Fin 4) :
    Q k j ⊗ₖ pauliCarrier ((geometry p).events k j 1 ((),μ)) = Q (k+1) (j,μ) := by
  rw [child_iff, ← in_exhibit]
  change components k j μ + ((geometry p).transport k j μ)⁻¹ *ᵥ (0 : EventPoint) = _
  rw [Matrix.mulVec_zero, add_zero]

/-- The exchange reads a different child already for the record x. -/
theorem wrong_child (p : Arc) (k : ℕ) (j : Word k) :
    Q k j ⊗ₖ pauliCarrier ((Exchange.alternative p).events k j 1 ((),1)) =
      Q (k+1) (j,3) ∧
    Q k j ⊗ₖ pauliCarrier ((Exchange.alternative p).events k j 1 ((),1)) ≠
      Q (k+1) (j,1) := by
  change Q k j ⊗ₖ pauliCarrier (Exchange.path p 1 ((),1)) = _ ∧
    Q k j ⊗ₖ pauliCarrier (Exchange.path p 1 ((),1)) ≠ _
  rw [Exchange.one, child_iff, ne_eq, child_iff, components_value, components_value]
  constructor
  · norm_num [Exchange.swapped]
  · intro e
    have e' := congrFun e 1
    norm_num [Exchange.swapped, Pi.single_apply] at e'

/-- Two representations of the same ordered action that encode the actual
children agree at every length, including at zero-weight records. -/
theorem unique_for_children {V : ParentDirections} {g h : EventRepresentation}
    (hg : RealizesGeometry V g) (hh : RealizesGeometry V h) (hi : g.tangent = h.tangent)
    (eg : ∀ k j μ, Q k j ⊗ₖ pauliCarrier (g.events k j 1 ((),μ)) = Q (k+1) (j,μ))
    (eh : ∀ k j μ, Q k j ⊗ₖ pauliCarrier (h.events k j 1 ((),μ)) = Q (k+1) (j,μ)) :
    g = h := by
  apply (one_step_complete hg hh hi).mpr
  intro k j μ
  exact ((child_iff k j μ _).mp (eg k j μ)).trans ((child_iff k j μ _).mp (eh k j μ)).symm

end
end PalomarChallenge.ChildReading

namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft
open scoped Matrix BigOperators Kronecker

/-- D032 and C028. The one-step coordinates recover all four labelled
children exactly when their coordinate observables reproduce the effects.
The equivalence applies to every unitary parent, without an input state. -/
theorem child_reading_iff (k : ℕ) (j : Word k) (U : WindowOperator) (hU : IsMatrixUnitary U)
    (b : Fin 4 → EventPoint) :
    (∀ μ, Q k j ⊗ₖ pauliCarrier (b μ) = Q (k+1) (j,μ)) ↔
      ∀ i, (∑ μ, (b μ i : ℂ) • measurementEffect U μ) = measurementEffect U i :=
  ChildReading.same_child_iff_effects k j hU b

end PalomarChallenge.GaugeStatements
