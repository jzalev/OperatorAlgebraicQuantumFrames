module
public import PartVActualFamilyInteraction
@[expose] public section

/-! History-dependent completed frames, actual particle supports and
counts are applied to the one generated joint operator. Off-diagonal
history and occurrence coherences are retained. Event incidence is tested
only at the receiving step. -/
namespace PartVHistoryParticleInteraction
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVInteractionBalance PartVInteractionApplication PartVParticleSupport
open PartVIncidentInteraction PartVActualFamilyInteraction PartVCarrierHistory
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem record_one : recordOperator (fun _ : ι => (1:Operator κ))=1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  by_cases hij : i=j <;> simp [recordOperator,Matrix.one_apply,Prod.mk.injEq,hij]

def historyUnitary (F : ι → Matrix.unitaryGroup κ ℂ) : Matrix.unitaryGroup (ι × κ) ℂ :=
  ⟨recordOperator (fun i => (F i:Operator κ)),Unitary.mem_iff.mpr (by
    constructor
    · change (recordOperator (fun i => (F i:Operator κ)))ᴴ*
        recordOperator (fun i => (F i:Operator κ))=1
      rw [record_star,record_mul]
      have hf (i : ι) : (F i:Operator κ)ᴴ*(F i:Operator κ)=1 :=
        (Unitary.mem_iff.mp (F i).property).1
      simpa only [hf] using (record_one (ι:=ι) (κ:=κ))
    · change recordOperator (fun i => (F i:Operator κ))*
        (recordOperator (fun i => (F i:Operator κ)))ᴴ=1
      rw [record_star,record_mul]
      have hf (i : ι) : (F i:Operator κ)*(F i:Operator κ)ᴴ=1 :=
        (Unitary.mem_iff.mp (F i).property).2
      simpa only [hf] using (record_one (ι:=ι) (κ:=κ)))⟩

theorem event_commutes (F : ι → Matrix.unitaryGroup κ ℂ) (x : ι → EventPoint)
    (M : Set EventPoint) :
    (eventProjector x M ⊗ₖ (1:Operator κ))*(historyUnitary F:Operator (ι × κ))=
      (historyUnitary F:Operator (ι × κ))*(eventProjector x M ⊗ₖ (1:Operator κ)) :=
  event_selection_commutes x (fun i => (F i:Operator κ)) M

theorem incident_history_comparison (S : Operator (Fin 4 × (ι × κ)))
    (F : ι → Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (x : ι → EventPoint) :
    zeroEvent x*adjointAction (historyUnitary F:Operator (ι × κ)) (recordBlock S μ μ)*
        zeroEvent x=
      adjointAction (historyUnitary F:Operator (ι × κ)) (incidentIncoming S μ x) := by
  let U : Operator (ι × κ) := historyUnitary F
  have hs : (zeroEvent (κ:=κ) x)ᴴ=zeroEvent x := eventProjector_selfadjoint _ _
  have hc : zeroEvent x*U=U*zeroEvent x := by
    rw [zeroEvent_eq_history_tensor]
    exact event_commutes F x {0}
  have hd : Uᴴ*zeroEvent x=zeroEvent x*Uᴴ := by
    simpa only [Matrix.conjTranspose_mul,hs] using congrArg Matrix.conjTranspose hc
  change zeroEvent x*(U*recordBlock S μ μ*Uᴴ)*zeroEvent x=
    U*(zeroEvent x*recordBlock S μ μ*zeroEvent x)*Uᴴ
  calc
    _ = (zeroEvent x*U)*recordBlock S μ μ*(Uᴴ*zeroEvent x) := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hc,hd]; simp only [Matrix.mul_assoc]

local instance recordCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m
local instance configEq (V : U4) (m : ℕ) : DecidableEq (Copies (ParticleSector V) m) :=
  copiesDecidableEq _ m

def familySupport (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (F G : Word L → Matrix.unitaryGroup (Copies FullRecord m) ℂ) :=
  recordOperator (fun eta => currentSupport (futureParents W k L j eta) m (F eta) (G eta))

theorem familySupport_star (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (F G : Word L → Matrix.unitaryGroup (Copies FullRecord m) ℂ) :
    (familySupport W k L m j F G)ᴴ=familySupport W k L m j F G := by
  rw [familySupport,record_star]
  congr 1
  funext eta
  exact currentSupport_star _ _ _ _

def generatedFamily (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (F G : Word L → Matrix.unitaryGroup (Copies FullRecord m) ℂ) :=
  let Q := (1:Operator (Fin 4)) ⊗ₖ familySupport W k L m j F G
  Q*PartVActualSourceState.firstJointRecord W k j L m*Q

theorem generatedFamily_positive (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (F G : Word L → Matrix.unitaryGroup (Copies FullRecord m) ℂ) :
    (generatedFamily W k L m j F G).PosSemidef := by
  let Q := (1:Operator (Fin 4)) ⊗ₖ familySupport W k L m j F G
  have hs : Qᴴ=Q := by simp only [Q,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,familySupport_star]
  simpa only [generatedFamily,hs] using
    (PartVActualSourceState.firstJointRecord_positive W k j L m).conjTranspose_mul_mul_same Q

/-- Every output pair of the closed dilation is retained, including
different child branches. The source is the generated family above. -/
theorem full_family_dilation (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (F G : Word L → Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Word L → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ ν : Fin 4) :
    let S := generatedFamily W k L m j F G
    let U := fun a => (historyUnitary (fun eta => H a eta*star (G eta)):
      Operator (Word L × Copies FullRecord m))
    let V := PartVPropagation.parent W k j
    (PartV3ClosedEntanglement.closedWithRetained V*Matrix.single (0:Fin 4) 0
      (PartVForcedIncomingRestriction.incoming V
        (adjointAction (PartVCarrierDilationMatch.control U) S))*
      (PartV3ClosedEntanglement.closedWithRetained V)ᴴ :
      Matrix (Fin 4) (Fin 4) (Operator (Fin 4 × (Word L × Copies FullRecord m)))) μ ν=
      Matrix.single (0:Fin 4) 0 (1:ℂ) ⊗ₖ
        (U μ*PartV3ClosedEntanglement.block S μ ν*(U ν)ᴴ) := by
  dsimp only
  exact PartVForcedIncomingRestriction.forced_child_match _ _ _ μ ν

theorem full_family_incident_balance (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (F G : Word L → Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Word L → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4)
    (VMinus VPlus : Word L → U4)
    (cMinus : ∀ eta,ParticleSector (VMinus eta))
    (cPlus : ∀ eta,ParticleSector (VPlus eta)) (x : Word L → EventPoint) :
    let S := generatedFamily W k L m j F G
    let R := incidentIncoming S μ x
    let U := historyUnitary (fun eta => H μ eta*star (G eta))
    let P := familyResolution VMinus m
    let Q := familyResolution VPlus m
    let nMinus := familyWeight VMinus cMinus m
    let nPlus := familyWeight VPlus cPlus m
    ((zeroEvent x*adjointAction (U:Operator (Word L × Copies FullRecord m))
        (recordBlock S μ μ)*zeroEvent x)*
      recordOperator (fun eta => count (VPlus eta) (cPlus eta) m)).trace-
      (R*recordOperator (fun eta => count (VMinus eta) (cMinus eta) m)).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q U b).trace := by
  dsimp only
  rw [incident_history_comparison]
  have ht := density_weighted_balance (familyResolution VMinus m)
    (familyResolution VPlus m) rfl rfl
    (historyUnitary (fun eta => H μ eta*star (G eta)))
    (incidentIncoming (generatedFamily W k L m j F G) μ x)
    (fun z => weight (VMinus z.1) (cMinus z.1) m z.2)
    (fun z => weight (VPlus z.1) (cPlus z.1) m z.2)
  rw [family_count_spectral,family_count_spectral] at ht
  simpa only [familyWeight] using ht






end
end PartVHistoryParticleInteraction
