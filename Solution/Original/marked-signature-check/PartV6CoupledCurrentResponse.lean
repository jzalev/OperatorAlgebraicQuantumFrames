module
public import PartV6SpectralEventCurrent
public import PartVFullWindowForceResponse
public import PartVSourceDistanceResponse
public import ChallengeIV.IV5Forces
@[expose] public section

/-!
The current of PartV6SpectralEventCurrent in the COMPLETE closed record.

Both the source state and the coefficient operators come from the existing
construction. The event restriction is the Pauli-Fourier spectral projector.
All child-to-child blocks are retained. This establishes the response and
its coefficient expansion, not the independent source-current conservation
or a completed distance-decay/binding application.
-/
namespace PartV6CoupledCurrentResponse
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVSourceInclusion
open PartVClosedWindowGenerator PartV6SpectralEventCurrent
open PartVActualSourceState PartVSourcePauliFrame PartVFullWindowForceResponse
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def fullSource (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    Operator FullRecord :=
  (sourceRecord W k j 1).submatrix (fun s => (s,())) (fun s => (s,()))

theorem fullSource_positive (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) :
    (fullSource W k j).PosSemidef :=
  (sourceRecord_positive W k j 1).submatrix _

def eventPosition (a : PauliFourierAmplitude 4) : FullRecord → EventPoint :=
  fun s => pauliFourierEventPosition 4 a (fullRecordWord s)

def eventProjection (a : PauliFourierAmplitude 4) (Mregion : Set EventPoint) :
    Operator FullRecord := eventProjector (eventPosition a) Mregion

def representedCurrent (V : U4) (P : EndM) (v : ℝ) : Operator FullRecord :=
  pauliInclusion V * currentBlock V P v * (pauliInclusion V)ᴴ

theorem representedCurrent_hermitian (V : U4) (P : EndM) (v : ℝ) :
    (representedCurrent V P v).IsHermitian := by
  change (representedCurrent V P v)ᴴ = representedCurrent V P v
  simp only [representedCurrent, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (currentBlock_hermitian V P v).eq,
    Matrix.mul_assoc]

def restrictedSource (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (a : PauliFourierAmplitude 4) (Mregion : Set EventPoint) : EndM :=
  let V := PartVPropagation.parent W k j
  let Q := eventProjection a Mregion
  (pauliInclusion V)ᴴ * (Q * fullSource W k j * Q) * pauliInclusion V

theorem restrictedSource_positive (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (a : PauliFourierAmplitude 4) (Mregion : Set EventPoint) :
    (restrictedSource W k j a Mregion).PosSemidef := by
  have hQ : (eventProjection a Mregion)ᴴ = eventProjection a Mregion :=
    eventProjector_selfadjoint _ _
  have hR : (eventProjection a Mregion * fullSource W k j *
      eventProjection a Mregion).PosSemidef := by
    simpa only [hQ] using
      (fullSource_positive W k j).conjTranspose_mul_mul_same (eventProjection a Mregion)
  exact hR.conjTranspose_mul_mul_same _

/-- This constructs the event-conditioned spatial density by its exact
trace pairing. It does not assume that a freely chosen density is observed. -/
theorem actual_event_current_spectral (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) :
    let V := PartVPropagation.parent W k j
    let Q := eventProjection a Mregion
    (Q * fullSource W k j * Q * representedCurrent V P v).trace =
      spectralCurrentValue V P (restrictedSource W k j a Mregion) v := by
  intro V Q
  rw [representedCurrent]
  have ht :=
    PartVRepresentedSource.restriction_trace (pauliInclusion V)
      (Q * fullSource W k j * Q) (currentBlock V P v)
  rw [← ht]
  exact currentBlock_spectral_value _ _ _ _

/-- Express the derived full operator generator in the same Pauli
coordinates as sourceRecord. No independent interaction is supplied. -/
def pauliGenerator (H : M) : Operator FullRecord :=
  operatorLift recordBasis * onOperators H * (operatorLift recordBasis)ᴴ

theorem pauliGenerator_hermitian (H : M) (hH : H.IsHermitian) :
    (pauliGenerator H).IsHermitian := by
  change (pauliGenerator H)ᴴ = pauliGenerator H
  simp only [pauliGenerator, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, (onOperators_hermitian H hH).eq,
    Matrix.mul_assoc]

def coefficientGenerator (H : M) (a b : Fin 4) : Operator FullRecord :=
  let B := E a b ⊗ₖ coefficient H a b
  operatorLift recordBasis * (twoSided B 1 - twoSided 1 B) *
    (operatorLift recordBasis)ᴴ

theorem pauliGenerator_coefficients (H : M) :
    pauliGenerator H = ∑ a : Fin 4, ∑ b : Fin 4, coefficientGenerator H a b := by
  have h : onOperators H =
      ∑ a : Fin 4, ∑ b : Fin 4,
        (twoSided (E a b ⊗ₖ coefficient H a b) 1 -
          twoSided 1 (E a b ⊗ₖ coefficient H a b)) := by
    rw [onOperators, effective_tensor_expansion]
    ext p q
    simp only [twoSided, Matrix.kroneckerMap_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_sub_distrib]
  simp only [pauliGenerator, h, coefficientGenerator,
    Matrix.mul_sum, Matrix.sum_mul]

def response (rho O H : Operator FullRecord) : ℂ :=
  (rho * (Complex.I • (O * H - H * O))).trace

def generatedResponse (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) : ℂ :=
  let V := PartVPropagation.parent W k j
  let Q := eventProjection a Mregion
  response (fullSource W k j) (Q * representedCurrent V P v * Q) (pauliGenerator H)

/-- Fixed-observable response only. The finite spectral variation and
the moving support/source terms are separate, already explicit terms. -/
theorem generated_response_pairing (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) :
    let V := PartVPropagation.parent W k j
    let Q := eventProjection a Mregion
    (stateTangent (pauliGenerator H) (fullSource W k j) *
      (Q * representedCurrent V P v * Q)).trace =
        generatedResponse W k j P v a Mregion H := by
  exact tangent_pairing _ _ _

theorem response_sum (rho O : Operator FullRecord)
    (H : Fin 4 → Fin 4 → Operator FullRecord) :
    response rho O (∑ a, ∑ b, H a b) =
      ∑ a, ∑ b, response rho O (H a b) := by
  simp only [response, Matrix.mul_sum, Matrix.sum_mul,
    ← Finset.sum_sub_distrib, Finset.smul_sum, Matrix.trace_sum]

/-- All sixteen record blocks are fixed by the ONE parent variation. -/
theorem generated_response_coefficients (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) :
    let V := PartVPropagation.parent W k j
    let Q := eventProjection a Mregion
    generatedResponse W k j P v a Mregion H =
      ∑ b : Fin 4, ∑ c : Fin 4,
        response (fullSource W k j) (Q * representedCurrent V P v * Q)
          (coefficientGenerator H b c) := by
  dsimp only [generatedResponse]
  rw [pauliGenerator_coefficients, response_sum]

/-- Distance resolution of the already generated conditional source.
The propagated source state is not replaced by a diagonal mixture.
These blocks are not asserted to be an evaluated radial decay law. -/
def distanceResponse (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (P : EndM) (v : ℝ) (aSource aEvent : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) (r s : ℝ) : ℂ :=
  let V := PartVPropagation.parent W k j
  let Q := eventProjection aEvent Mregion
  let O := Q * representedCurrent V P v * Q
  PartVSourceDistanceResponse.transfer 1 1
    (Complex.I • (O * pauliGenerator H - pauliGenerator H * O))
    (fullSource W k j) (eventPosition aSource) r s

theorem generated_response_by_distance (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ)
    (aSource aEvent : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) :
    (∑ r ∈ PartVSourceDistanceResponse.sourceDistances (eventPosition aSource),
      ∑ s ∈ PartVSourceDistanceResponse.sourceDistances (eventPosition aSource),
        distanceResponse W k j P v aSource aEvent Mregion H r s) =
      generatedResponse W k j P v aEvent Mregion H := by
  unfold distanceResponse
  rw [PartVSourceDistanceResponse.full_source_distance_response]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.conjTranspose_one,
    generatedResponse, response]

theorem eventObservable_hermitian (V : U4) (P : EndM) (v : ℝ)
    (a : PauliFourierAmplitude 4) (Mregion : Set EventPoint) :
    (eventProjection a Mregion * representedCurrent V P v *
      eventProjection a Mregion).IsHermitian := by
  change (_ * _ * _)ᴴ = _
  simp only [Matrix.conjTranspose_mul, (representedCurrent_hermitian V P v).eq,
    show (eventProjection a Mregion)ᴴ = eventProjection a Mregion from
      eventProjector_selfadjoint _ _, Matrix.mul_assoc]

theorem distanceResponse_conjugate (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ)
    (aSource aEvent : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) (hH : H.IsHermitian) (r s : ℝ) :
    star (distanceResponse W k j P v aSource aEvent Mregion H r s) =
      distanceResponse W k j P v aSource aEvent Mregion H s r := by
  unfold distanceResponse
  apply PartVSourceDistanceResponse.transfer_conjugate
  · exact Matrix.isHermitian_one
  · exact ChallengeIV.symmetryMomentumVelocity_hermitian
      (eventObservable_hermitian _ _ _ _ _) (pauliGenerator_hermitian H hH)
  · exact (fullSource_positive W k j).isHermitian











end
end PartV6CoupledCurrentResponse
