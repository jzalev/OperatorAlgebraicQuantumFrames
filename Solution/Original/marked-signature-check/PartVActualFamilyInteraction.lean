module
public import PartVFamilyInteraction
public import PartVRecursiveInteraction
@[expose] public section

/-! Actual parent-derived particle algebras may vary between history
blocks. No common sector list, independent density operators, or selected
conservation law is required. All finite occurrence slots are kept jointly. -/
namespace PartVActualFamilyInteraction
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRegionalCount
open PartVInteractionBalance PartVInteractionApplication PartVParticleSupport
open PartVIncidentInteraction
open scoped Matrix BigOperators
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

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Config (V : U4) (m : ℕ) := Option (Copies (ParticleSector V) m)
abbrev FamilyConfig (V : ι → U4) (m : ℕ) := Sigma (fun i => Config (V i) m)

def familyResolution (V : ι → U4) (m : ℕ) :
    ProjectionResolution (FamilyConfig V m) (ι × Copies FullRecord m) :=
  PartVFamilyInteraction.resolution
    (fun i => occurrenceResolution (actualSectorAlgebra (V i)) (V i) m)
    (fun _ => occurrence_support _ _ _)

def familyWeight (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ℕ) :
    FamilyConfig V m → ℂ := fun z => weight (V z.1) (c z.1) m z.2

theorem family_count_spectral (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ℕ) :
    weighted (familyResolution V m) (fun z => weight (V z.1) (c z.1) m z.2)=
      recordOperator (fun i => count (V i) (c i) m) := by
  rw [familyResolution,PartVFamilyInteraction.weighted_resolution
    (fun i => occurrenceResolution (actualSectorAlgebra (V i)) (V i) m)
    (fun _ => occurrence_support _ _ _) (fun i => weight (V i) (c i) m)]
  congr 1
  funext i
  exact represented_count_spectral _ _ _

theorem family_regional_spectral (V : ι → U4) (c : ∀ i,ParticleSector (V i)) (m : ℕ)
    (x : ι → EventPoint) (M : Set EventPoint) :
    weighted (familyResolution V m)
      (fun z => eventIndicator M (x z.1)*weight (V z.1) (c z.1) m z.2)=
      regional x (fun i => count (V i) (c i) m) M := by
  rw [familyResolution,PartVFamilyInteraction.weighted_resolution
    (fun i => occurrenceResolution (actualSectorAlgebra (V i)) (V i) m)
    (fun _ => occurrence_support _ _ _)
    (fun i q => eventIndicator M (x i)*weight (V i) (c i) m q)]
  unfold regional
  congr 1
  funext i
  change weighted (occurrenceResolution (actualSectorAlgebra (V i)) (V i) m)
    (fun q => eventIndicator M (x i)*weight (V i) (c i) m q)=
      eventIndicator M (x i) • count (V i) (c i) m
  rw [← represented_count_spectral (V i) (c i) m]
  simp only [weighted,Finset.smul_sum,smul_smul]

/-- This is a literal receiving-origin balance for the generated density
operator. The two families of windows and their sectors are arbitrary;
their algebras, active supports and spectral counts are derived from them. -/
theorem actual_family_incident_balance (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ)
    (H : Fin 4 → Matrix.unitaryGroup (Copies FullRecord m) ℂ) (μ : Fin 4)
    (VMinus VPlus : Word L → U4)
    (cMinus : ∀ i,ParticleSector (VMinus i))
    (cPlus : ∀ i,ParticleSector (VPlus i)) (x : Word L → EventPoint) :
    let S := contribution W h ell k j L m F G
    let R := incidentIncoming S μ x
    let U := carrierUnitary L m G H μ
    let P := familyResolution VMinus m
    let Q := familyResolution VPlus m
    let nMinus := familyWeight VMinus cMinus m
    let nPlus := familyWeight VPlus cPlus m
    (PartVCarrierHistory.incidentChild S 1 (H μ*star G) μ x*
      recordOperator (fun i => count (VPlus i) (cPlus i) m)).trace-
      (R*recordOperator (fun i => count (VMinus i) (cMinus i) m)).trace=
      (∑ b,∑ a,(nPlus b-nMinus a)*(R*diagonalTerm P Q U b a).trace)+
        ∑ b,nPlus b*(R*coherence P Q U b).trace := by
  dsimp only
  rw [incident_comparison]
  simp only [Submonoid.coe_one,Matrix.mul_one]
  have ht := density_weighted_balance (familyResolution VMinus m)
    (familyResolution VPlus m) rfl rfl (carrierUnitary L m G H μ)
    (incidentIncoming (contribution W h ell k j L m F G) μ x)
    (fun z => weight (VMinus z.1) (cMinus z.1) m z.2)
    (fun z => weight (VPlus z.1) (cPlus z.1) m z.2)
  rw [family_count_spectral,family_count_spectral] at ht
  simpa only [carrierUnitary,familyWeight] using ht

/-- At every suffix, the window is evaluated from the completed leaf of
the existing family W. This names existing recursion data, not new windows. -/
def futureParents (W : WindowUnitaryFamily) (k L : ℕ) (j : Word k) : Word L → U4 :=
  fun eta => PartVPropagation.parent W (k+L) (futureLeaf k L j eta)

theorem actual_future_family_counts (W : WindowUnitaryFamily) (k L m : ℕ) (j : Word k)
    (c : ∀ eta,ParticleSector (futureParents W k L j eta)) :
    weighted (familyResolution (futureParents W k L j) m)
      (fun z => weight (futureParents W k L j z.1) (c z.1) m z.2)=
      recordOperator (fun eta => count (futureParents W k L j eta) (c eta) m) :=
  family_count_spectral _ _ _





end
end PartVActualFamilyInteraction
