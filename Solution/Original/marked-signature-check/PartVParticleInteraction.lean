module
public import PartVParticleSupport
public import PartVDerivedConservation
public import PartVProjectedDyson
@[expose] public section

/-! The interaction application uses exactly IV.2(i)'s nonzero-defect
retention criterion. The full generated joint operator is restricted by
that support, with all coherent history and particle factors kept. -/
namespace PartVParticleInteraction
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVInteractionBalance PartVInteractionApplication PartVIncidentInteraction
open PartVDerivedConservation PartVParticleSupport
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m
local instance configEq (V : U4) (m : ℕ) : DecidableEq (Copies (ParticleSector V) m) :=
  copiesDecidableEq _ m

def resolution (V : U4) (L m : ℕ) :=
  tagged (ι:=Word L) (occurrenceResolution (actualSectorAlgebra V) V m)
    (occurrence_support (actualSectorAlgebra V) V m)

theorem count_spectral (V : U4) (c : ParticleSector V) (L m : ℕ) :
    weighted (resolution V L m) (fun z => weight V c m z.2)=
      recordOperator (fun _ : Word L => PartVParticleSupport.count V c m) := by
  have he := tagged_weighted (ι:=Word L)
    (occurrenceResolution (actualSectorAlgebra V) V m)
    (occurrence_support (actualSectorAlgebra V) V m)
    (weight V c m) (fun _ : Word L => (1:ℂ))
  rw [represented_count_spectral] at he
  simpa only [one_mul,one_smul,resolution] using he

theorem actual_incident_positive (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (μ : Fin 4) (x : Word L → EventPoint) :
    (incidentIncoming (contribution W h ell k j L m F G) μ x).PosSemidef := by
  have hp := (contribution_positive W h ell k j L m F G).submatrix (fun p => (μ,p))
  have hs : (PartVCarrierHistory.zeroEvent (κ:=Copies FullRecord m) x)ᴴ=
      PartVCarrierHistory.zeroEvent x := eventProjector_selfadjoint _ _
  simpa only [incidentIncoming,PartVCarrierHistory.recordBlock,hs] using
    hp.conjTranspose_mul_mul_same (PartVCarrierHistory.zeroEvent (κ:=Copies FullRecord m) x)

theorem actual_pointwise_balance (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4)
    (cMinus : ParticleSector (PartVPropagation.parent W k j))
    (cPlus : ParticleSector (PartVPropagation.parent W (k+1) (j,μ)))
    (x : Word L → EventPoint) :
    let S := contribution W h ell k j L m F G
    let R := incidentIncoming S μ x
    let U := carrierUnitary L m G H μ
    let VMinus := PartVPropagation.parent W k j
    let VPlus := PartVPropagation.parent W (k+1) (j,μ)
    let P := resolution VMinus L m
    let Q := resolution VPlus L m
    let nMinus := fun z => weight VMinus cMinus m z.2
    let nPlus := fun z => weight VPlus cPlus m z.2
    (PartVCarrierHistory.incidentChild S 1 (H μ*star G) μ x*
      recordOperator (fun _ => PartVParticleSupport.count VPlus cPlus m)).trace-
      (R*recordOperator (fun _ => PartVParticleSupport.count VMinus cMinus m)).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q U b).trace := by
  dsimp only
  rw [incident_comparison]
  simp only [Submonoid.coe_one,Matrix.mul_one]
  have ht := density_weighted_balance
    (resolution (PartVPropagation.parent W k j) L m)
    (resolution (PartVPropagation.parent W (k+1) (j,μ)) L m)
    rfl rfl (carrierUnitary L m G H μ)
    (incidentIncoming (contribution W h ell k j L m F G) μ x)
    (fun z => weight (PartVPropagation.parent W k j) cMinus m z.2)
    (fun z => weight (PartVPropagation.parent W (k+1) (j,μ)) cPlus m z.2)
  rw [count_spectral,count_spectral] at ht
  simpa only [carrierUnitary] using ht

/-- These balances are computed from the nonzero actual step components;
there is no hbalance, selected charge vector, or assumed conservation law. -/
theorem actual_conserved_components (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4)
    (x : Word L → EventPoint)
    (v : Sum (Word L × Option (Copies (ParticleSector (PartVPropagation.parent W k j)) m))
      (Word L × Option (Copies (ParticleSector (PartVPropagation.parent W (k+1) (j,μ))) m))) :
    let R := incidentIncoming (contribution W h ell k j L m F G) μ x
    let U := carrierUnitary L m G H μ
    let P := resolution (PartVPropagation.parent W k j) L m
    let Q := resolution (PartVPropagation.parent W (k+1) (j,μ)) L m
    (adjointAction (U:Operator (Word L × Copies FullRecord m)) R*
      weighted Q (fun b => componentWeight P Q U v (Sum.inr b))).trace-
      (R*weighted P (fun a => componentWeight P Q U v (Sum.inl a))).trace=0 :=
  component_density_balance _ _ rfl rfl _ _ v

/-- The same corrected source enters the literal full closed dilation.
No new model of particle propagation is substituted for V.2/V.3. -/
theorem actual_closed_source_match (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4) :
    let S := contribution W h ell k j L m F G
    let U := fun a => (carrierUnitary L m G H a : Operator (Word L × Copies FullRecord m))
    let V := PartVPropagation.parent W k j
    (PartV3ClosedEntanglement.closedWithRetained V * Matrix.single (0:Fin 4) 0
      (PartVForcedIncomingRestriction.incoming V
        (adjointAction (PartVCarrierDilationMatch.control U) S)) *
      (PartV3ClosedEntanglement.closedWithRetained V)ᴴ :
        Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × (Word L × Copies FullRecord m)))) μ μ=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
        PartVCarrierHistory.childDescription S 1 (H μ*star G) μ := by
  dsimp only
  rw [PartVForcedIncomingRestriction.forced_child_match]
  rw [PartVCarrierHistory.childDescription_eq_ordered]
  simp only [Submonoid.coe_one,Matrix.mul_one,carrierUnitary,adjointAction]
  rfl





end
end PartVParticleInteraction
