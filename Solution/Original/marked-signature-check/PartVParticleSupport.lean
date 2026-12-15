module
public import PartVOrderedRepresentationMatch
public import ParentDerivedActiveResolution
@[expose] public section

/-! Particle retention uses IV.2(i)'s actual projected-defect test, already
implemented in ParentDerivedActiveResolution. Ternary-hull membership is
kept separate. No old enumeration row or proposed particle list is input. -/
namespace PartVParticleSupport
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVCompleteTypeResolution
open PartVInteractionApplication PartVInteractionBalance PartVRepresentedResolution
open PartVRetainedSectorMatch ParentDerivedGeneral
open PartVSupportedSectorMatch
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev ParticleSector (V : U4) := CompleteSector (actualSectorAlgebra V)
abbrev support (V : U4) : EndM := ParentDerivedActiveResolution.activeSupport V

local instance configEq (V : U4) (m : ℕ) : DecidableEq (Copies (ParticleSector V) m) :=
  copiesDecidableEq _ m

theorem support_mem (V : U4) : support V∈actualSectorAlgebra V :=
  ((ParentDerivedFullCommutant.exact_centre V _).mp
    (ParentDerivedActiveResolution.support_mem V)).1

theorem support_central (V : U4) (Y : EndM) (hY : Y∈actualSectorAlgebra V) :
    Commute (support V) Y :=
  ((ParentDerivedFullCommutant.exact_centre V _).mp
    (ParentDerivedActiveResolution.support_mem V)).2 Y hY

def tuple (V : U4) : (m : ℕ) → Copies (ParticleSector V) m → Prop
  | 0,_ => True
  | m+1,q => Active V q.1.val ∧ tuple V m q.2

local instance activeDecidable (V : U4) (P : EndM) : Decidable (Active V P) :=
  Classical.propDecidable _
local instance tupleDecidable (V : U4) (m : ℕ) (q : Copies (ParticleSector V) m) :
    Decidable (tuple V m q) := Classical.propDecidable _

def copiedSupport (V : U4) (m : ℕ) : Operator (Copies Source m) := copyMap (support V) m

theorem copiedSupport_star (V : U4) (m : ℕ) : (copiedSupport V m)ᴴ=copiedSupport V m := by
  induction m with
  | zero => simp [copiedSupport,copyMap]
  | succ m ih =>
      change (support V ⊗ₖ copiedSupport V m)ᴴ= _
      rw [Matrix.conjTranspose_kronecker,ParentDerivedActiveResolution.support_selfadj,ih]
      rfl

theorem copiedSupport_idem (V : U4) (m : ℕ) : copiedSupport V m*copiedSupport V m=copiedSupport V m := by
  induction m with
  | zero => simp [copiedSupport,copyMap]
  | succ m ih =>
      change (support V ⊗ₖ copiedSupport V m)*(support V ⊗ₖ copiedSupport V m)= _
      rw [← Matrix.mul_kronecker_mul,ParentDerivedActiveResolution.support_idem,ih]
      rfl

theorem support_on_sector (V : U4) (c : ParticleSector V) :
    support V*c.val=if Active V c.val then c.val else 0 := by
  have hc := ((PartVRetainedSource.sectors_spec (actualSectorAlgebra V)).1 c.val).mp c.property
  exact ParentDerivedActiveResolution.select V c.val
    ((ParentDerivedActiveResolution.mem_sectors V c.val).mpr hc)

theorem support_on_joint (V : U4) (m : ℕ) (q : Copies (ParticleSector V) m) :
    copiedSupport V m*joint (actualSectorAlgebra V) m q=
      if tuple V m q then joint (actualSectorAlgebra V) m q else 0 := by
  induction m with
  | zero => simp [copiedSupport,copyMap,joint,tuple]
  | succ m ih =>
      rcases q with ⟨c,q⟩
      change (support V ⊗ₖ copiedSupport V m)*(c.val ⊗ₖ joint (actualSectorAlgebra V) m q)= _
      rw [← Matrix.mul_kronecker_mul,support_on_sector,ih]
      by_cases hc : Active V c.val <;> by_cases hq : tuple V m q <;>
        simp [hc,hq,tuple,joint]

theorem joint_on_support (V : U4) (m : ℕ) (q : Copies (ParticleSector V) m) :
    joint (actualSectorAlgebra V) m q*copiedSupport V m=
      if tuple V m q then joint (actualSectorAlgebra V) m q else 0 := by
  have he := congrArg Matrix.conjTranspose (support_on_joint V m q)
  simpa only [Matrix.conjTranspose_mul,copiedSupport_star,joint_star,
    apply_ite,Matrix.conjTranspose_zero] using he

def multiplicity (V : U4) (c : ParticleSector V) (m : ℕ) (q : Copies (ParticleSector V) m) : ℕ :=
  if tuple V m q then PartVCompleteTypeResolution.multiplicity (actualSectorAlgebra V) c m q else 0

theorem count_spectral (V : U4) (c : ParticleSector V) (m : ℕ) :
    copiedSupport V m*PartVTypeCounts.count c.val m*copiedSupport V m=
      ∑ q : Copies (ParticleSector V) m,(multiplicity V c m q:ℂ) •
        joint (actualSectorAlgebra V) m q := by
  classical
  rw [count_spectral_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.mul_smul,Matrix.smul_mul,support_on_joint]
  by_cases hq : tuple V m q
  · simp only [hq,ite_true,joint_on_support,multiplicity]
  · simp [hq,multiplicity]

def inclusion (V : U4) (m : ℕ) : Matrix (Copies FullRecord m) (Copies Source m) ℂ :=
  PartVSourcePauliFrame.pauliOccurrenceInclusion V m*copiedSupport V m

theorem inclusion_supported (V : U4) (m : ℕ) : inclusion V m*copiedSupport V m=inclusion V m := by
  rw [inclusion,Matrix.mul_assoc,copiedSupport_idem]

theorem inclusion_gram (V : U4) (m : ℕ) : (inclusion V m)ᴴ*inclusion V m=copiedSupport V m := by
  rw [inclusion,Matrix.conjTranspose_mul]
  calc
    _ = (copiedSupport V m)ᴴ*
        ((PartVSourcePauliFrame.pauliOccurrenceInclusion V m)ᴴ*
          PartVSourcePauliFrame.pauliOccurrenceInclusion V m)*copiedSupport V m := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [PartVSourcePauliFrame.pauliOccurrenceInclusion_gram,copiedSupport_star,
      Matrix.mul_one,copiedSupport_idem]

def count (V : U4) (c : ParticleSector V) (m : ℕ) : Operator (Copies FullRecord m) :=
  PartVRepresentedResolution.represented (inclusion V m) (PartVTypeCounts.count c.val m)

def weight (V : U4) (c : ParticleSector V) (m : ℕ) : Option (Copies (ParticleSector V) m) → ℂ :=
  completedWeight (fun q => (multiplicity V c m q:ℂ))

theorem represented_count_spectral (V : U4) (c : ParticleSector V) (m : ℕ) :
    weighted (occurrenceResolution (actualSectorAlgebra V) V m) (weight V c m)=count V c m := by
  rw [occurrenceResolution,weight,completed_count]
  change PartVRepresentedResolution.represented
    (PartVSourcePauliFrame.pauliOccurrenceInclusion V m)
    (∑ q : Copies (ParticleSector V) m,(multiplicity V c m q:ℂ) •
      joint (actualSectorAlgebra V) m q)= _
  rw [← count_spectral]
  simp only [count,inclusion,PartVRepresentedResolution.represented,
    Matrix.conjTranspose_mul,copiedSupport_star,Matrix.mul_assoc]

theorem represented_particle_sectors (V : U4) (P : EndM) :
    MinimalCentralIn (setImage (cut (actualSectorAlgebra V) (support V))
      (PartVSourcePauliFrame.pauliInclusion V))
      (PartVRepresentedResolution.represented (PartVSourcePauliFrame.pauliInclusion V) P) ↔
      P∈ParentDerivedActiveResolution.activeSectors V := by
  rw [minimal_set_image_iff _ _ (PartVSourcePauliFrame.pauliInclusion_gram V),
    minimal_cut_iff _ _ _ (support_mem V) (ParentDerivedActiveResolution.support_selfadj V)
      (ParentDerivedActiveResolution.support_idem V) (support_central V)]
  have hh := ParentDerivedActiveResolution.supported_type V P
  constructor
  · rintro ⟨hp,hPS⟩
    have hSP : support V*P=P := by
      rw [(support_central V P hp.1.mem).eq,hPS]
    exact hh.mpr ⟨hp,hSP⟩
  · intro h
    obtain ⟨hp,hSP⟩ := hh.mp h
    exact ⟨hp,by rw [(hp.1.central _ (support_mem V)).eq,hSP]⟩

def sourceSupport (V : U4) (m : ℕ) : Operator (Copies FullRecord m) :=
  inclusion V m*(inclusion V m)ᴴ

theorem sourceSupport_star (V : U4) (m : ℕ) : (sourceSupport V m)ᴴ=sourceSupport V m := by
  simp only [sourceSupport,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem sourceSupport_idem (V : U4) (m : ℕ) : sourceSupport V m*sourceSupport V m=sourceSupport V m := by
  unfold sourceSupport
  calc
    _ = inclusion V m*((inclusion V m)ᴴ*inclusion V m)*(inclusion V m)ᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [inclusion_gram,inclusion_supported]

def currentSupport (V : U4) (m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) : Operator (Copies FullRecord m) :=
  adjointAction ((G:Operator (Copies FullRecord m))*(F:Operator (Copies FullRecord m))ᴴ)
    (sourceSupport V m)

theorem currentSupport_star (V : U4) (m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :
    (currentSupport V m F G)ᴴ=currentSupport V m F G := by
  simp only [currentSupport,adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,sourceSupport_star,Matrix.mul_assoc]

def contribution (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :=
  let Q := (1:Operator (Fin 4)) ⊗ₖ
    ((1:Operator (Word L)) ⊗ₖ currentSupport (PartVPropagation.parent W h ell) m F G)
  Q*PartVActualSourceState.firstJointRecord W k j L m*Q

theorem contribution_positive (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :
    (contribution W h ell k j L m F G).PosSemidef := by
  let Q := (1:Operator (Fin 4)) ⊗ₖ
    ((1:Operator (Word L)) ⊗ₖ currentSupport (PartVPropagation.parent W h ell) m F G)
  have hs : Qᴴ=Q := by simp [Q,Matrix.conjTranspose_kronecker,currentSupport_star]
  simpa only [contribution,hs] using
    (PartVActualSourceState.firstJointRecord_positive W k j L m).conjTranspose_mul_mul_same Q





end
end PartVParticleSupport
