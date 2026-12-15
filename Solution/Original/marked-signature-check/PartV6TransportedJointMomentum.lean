module
public import PartV6JointEventMomentum
@[expose] public section

/-!
IV.5(iii) expresses incoming components in the RECEIVING event basis.
Restriction of the parent coordinate family to the selected first symbol
does not itself perform that component transformation. Here the prescribed
real matrix is applied to the temporal vector; the event selector on both
endpoints remains the independently computed RECEIVING selector.

The actual Bures realization of this matrix and the two local temporal
columns is upstream data still to derive. No conservation law, equality of
the two snapshots, or absolute coordinate of a history is imposed.
-/
namespace PartV6TransportedJointMomentum
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open PartV6SpectralEventCurrent PartV6ConditionalMomentumStep
open PartV6JointEventMomentum PartVRegionalCount PartVRegionalResponse
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance sourceCopyEq (n : ℕ) : DecidableEq (Copies Source n) := copiesDecidableEq _ n

def transportedCoefficients (F : Matrix (Fin 4) (Fin 4) ℝ) (L : ℕ)
    (a : PauliFourierAmplitude L) : PauliFourierAmplitude L :=
  fun alpha s => ∑ beta : Fin 4,F alpha beta*a beta s

theorem transported_positions (F : Matrix (Fin 4) (Fin 4) ℝ) (L : ℕ)
    (a : PauliFourierAmplitude L) (eta : Word L) (alpha : Fin 4) :
    pauliFourierEventPosition L (transportedCoefficients F L a) eta alpha=
      ∑ beta : Fin 4,F alpha beta*pauliFourierEventPosition L a eta beta := by
  simp only [pauliFourierEventPosition,transportedCoefficients,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro beta _
  apply Finset.sum_congr rfl
  intro s _
  ring

theorem transported_temporal_component (F : Matrix (Fin 4) (Fin 4) ℝ) (L : ℕ)
    (a : PauliFourierAmplitude L) (b : PauliFourierAmplitude (L+1))
    (eta : Word L) (alpha : Fin 4) :
    temporalDisplacement L (transportedCoefficients F L a)
        (transportedCoefficients F (L+1) b) eta alpha=
      ∑ beta : Fin 4,F alpha beta*temporalDisplacement L a b eta beta := by
  simp only [temporalDisplacement,transported_positions,mul_sub,
    ← Finset.sum_sub_distrib]

def beforeComponent (a : EventCoefficientFamily) (k L : ℕ) (j : Word k)
    (mu : Fin 4) (F : Matrix (Fin 4) (Fin 4) ℝ) (alpha : Fin 4) (eta : Word L) : ℝ :=
  ∑ beta : Fin 4,F alpha beta*temporalDisplacement L
    (incomingCoefficients a k L j mu) (incomingCoefficients a k (L+1) j mu) eta beta

def afterComponent (a : EventCoefficientFamily) (k L : ℕ) (j : Word k)
    (mu alpha : Fin 4) (eta : Word L) : ℝ :=
  temporalDisplacement L (a (k+1) (j,mu) L) (a (k+1) (j,mu) (L+1)) eta alpha

theorem before_component_from_fourier (a : EventCoefficientFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (F : Matrix (Fin 4) (Fin 4) ℝ)
    (alpha : Fin 4) (eta : Word L) :
    beforeComponent a k L j mu F alpha eta=
      temporalDisplacement L
        (transportedCoefficients F L (incomingCoefficients a k L j mu))
        (transportedCoefficients F (L+1) (incomingCoefficients a k (L+1) j mu)) eta alpha :=
  (transported_temporal_component F L _ _ eta alpha).symm

/-- The exact four-endpoint expression with the incoming vector genuinely
in the receiving basis. Local columns are kept as columns, not identified
with a fixed Pauli label or obtained from a spatial coordinate difference. -/
theorem receiving_basis_source_pairing (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (mu : Fin 4) (a : EventCoefficientFamily)
    (c : IncidentTypes W k L m j mu) (F : Matrix (Fin 4) (Fin 4) ℝ)
    (localIncoming localOutgoing : Fin 4 → ℝ) (alpha : Fin 4) :
    let x := pauliFourierEventPosition L (a (k+1) (j,mu) L)
    let R := incomingSource W k j L (m+1) mu
    let U := (childComparison W k j L (m+1) mu : Operator (Word L × Copies Source (m+1)))
    let lm := ∑ beta : Fin 4,F alpha beta*localIncoming beta
    let lp := localOutgoing alpha
    let vm := fun eta (_ : Fin m) => beforeComponent a k L j mu F alpha eta
    let vp := fun eta (_ : Fin m) => afterComponent a k L j mu alpha eta
    ((adjointAction U R)*(pLocalPlus W k L m j mu x lp+pIncidentPlus W k L m j mu x c vp)).trace-
      (R*(pLocalMinus W k L m j x lm+pIncidentMinus W k L m j mu x c vm)).trace=
        (R*regional x (evaluatedResidual W k L m j mu c lm lp vm vp) {0}).trace := by
  dsimp only
  exact actual_source_four_endpoint_pairing W k L m j mu a c _ _ _ _





end
end PartV6TransportedJointMomentum
