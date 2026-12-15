module
public import PartV6OrientedSectorForces
public import PartV6PropagatedMassForce
@[expose] public section

/-!
The mass levels in the actual defect quadratic enter the momentum response
of the SAME oriented parent dilation. This connects the propagated mass
result to the generator response; it does not replace mass by eigenphases
of a unitary. Event selection is applied before evaluating the response.

No conservation law is assumed here. The result evaluates one contribution
to the full conditional momentum difference, whose moving event, source,
direction and spectral terms are retained in the preceding modules.
-/
namespace PartV6MassResolvedScattering
open BoundaryV2 ChallengeIV PartVPropagation PartVSourcePauliFrame PartVOccurrenceProducts
open PartV6SpectralEventCurrent PartV6CoupledCurrentResponse
open PartV6OrientedSectorForces PartVFullWindowForceResponse
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The restriction of the actual source tangent. This is a tangent,
not a positive density operator and not a separately chosen state. -/
def restrictedTangent (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (a : PauliFourierAmplitude 4) (Mregion : Set EventPoint)
    (G : Operator FullRecord) : EndM :=
  let V := parent W k j
  let Q := eventProjection a Mregion
  (pauliInclusion V)ᴴ*(Q*stateTangent G (fullSource W k j)*Q)*pauliInclusion V

theorem tangent_event_pairing (V : U4) (P : EndM) (v : ℝ)
    (Q R : Operator FullRecord) :
    (R*(Q*representedCurrent V P v*Q)).trace =
      (((pauliInclusion V)ᴴ*(Q*R*Q)*pauliInclusion V)*currentBlock V P v).trace := by
  have htrace : (R*(Q*representedCurrent V P v*Q)).trace =
      (Q*R*Q*representedCurrent V P v).trace := by
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (R*Q*representedCurrent V P v) Q
  rw [htrace,representedCurrent]
  exact (PartVRepresentedSource.restriction_trace (pauliInclusion V)
    (Q*R*Q) (currentBlock V P v)).symm

/-- Fixed-observable force, resolved by the ACTUAL intrinsic mass levels.
The weight derivative is obtained from the source generator, not supplied
as an eigenvalue-transfer or momentum-conservation hypothesis. -/
theorem force_mass_spectral (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (H : M) :
    let V := parent W k j
    generatedResponse W k j P v a Mregion H =
      spectralCurrentValue V P
        (restrictedTangent W k j a Mregion (pauliGenerator H)) v := by
  dsimp only
  rw [← generated_response_pairing]
  rw [tangent_event_pairing,currentBlock_spectral_value]
  rfl

/-- Each coupling block is evaluated on the same actual mass problem.
The individual blocks may be complex; conjugate blocks give a real sum. -/
theorem sector_force_mass_spectral (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M)
    (c d : SectorIndex (parent W k j)) :
    let V := parent W k j
    sectorForce W k j P v a Mregion T c d =
      spectralCurrentValue V P
        (restrictedTangent W k j a Mregion (couplingBlock V T c d)) v := by
  dsimp only [sectorForce,response]
  rw [← tangent_pairing,tangent_event_pairing,currentBlock_spectral_value]
  rfl

/-- One parent orientation supplies both the generator blocks and their
mass-weighted event response. All sector-to-sector coherences remain. -/
theorem oriented_scattering_mass_sum (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (P : EndM) (v : ℝ) (a : PauliFourierAmplitude 4)
    (Mregion : Set EventPoint) (T : M) :
    let V := parent W k j
    generatedResponse W k j P v a Mregion (orientedDirection V T) =
      ∑ c : SectorIndex V, ∑ d : SectorIndex V,
        ∑ lam ∈ Finset.univ.image (spatialQuadratic_pos V P).isHermitian.eigenvalues,
          ((Real.sqrt lam:ℂ)*(v:ℂ))*
            (sectorSpatial P (restrictedTangent W k j a Mregion
              (couplingBlock V T c d))*
                hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam).trace := by
  dsimp only
  rw [generated_force_sector_sum]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro d _
  exact sector_force_mass_spectral W k j P v a Mregion T c d





end
end PartV6MassResolvedScattering
