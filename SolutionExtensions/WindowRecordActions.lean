module
public import ParentDerivedActiveResolution
public import PartIVRank32Z6V2
public import PartVActualRepresentationMatch
@[expose] public section

/-!
# Window actions on the retained records

These results compare the action on each operator and its adjoint with the
same unitary action on the complete record space in S.IV.4.
-/

namespace ParticleEnumeration.IsometricClosedAction
open BoundaryV2 ChallengeIV
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def represented (C : Matrix ι κ ℂ) (X : Operator κ) : Operator ι := C*X*Cᴴ

def projection (C : Matrix ι κ ℂ) : Operator ι := C*Cᴴ

def complement (C : Matrix ι κ ℂ) : Operator ι := 1-projection C

def lift (C : Matrix ι κ ℂ) (U : Operator κ) : Operator ι := represented C U+complement C

theorem recovery (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    Cᴴ*represented C X*C=X := by
  simp only [represented,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]
  exact Matrix.mul_one X

theorem represented_injective (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) :
    Function.Injective (represented C) := by
  intro X Y h
  have he := congrArg (fun Z => Cᴴ*Z*C) h
  simpa only [recovery C hC] using he

theorem represented_mul (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X Y : Operator κ) :
    represented C X*represented C Y=represented C (X*Y) := by
  simp only [represented,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]

theorem represented_star (C : Matrix ι κ ℂ) (X : Operator κ) :
    (represented C X)ᴴ=represented C Xᴴ := by
  simp only [represented,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem projection_star (C : Matrix ι κ ℂ) : (projection C)ᴴ=projection C := by
  simp [projection,Matrix.conjTranspose_mul]

theorem projection_left (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    projection C*represented C X=represented C X := by
  simp only [projection,represented,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]

theorem projection_right (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    represented C X*projection C=represented C X := by
  simp only [projection,represented,Matrix.mul_assoc,← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]

theorem complement_star (C : Matrix ι κ ℂ) : (complement C)ᴴ=complement C := by
  rw [complement,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,projection_star]

theorem complement_left (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    complement C*represented C X=0 := by
  rw [complement,Matrix.sub_mul,Matrix.one_mul,projection_left C hC,sub_self]

theorem complement_right (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X : Operator κ) :
    represented C X*complement C=0 := by
  rw [complement,Matrix.mul_sub,Matrix.mul_one,projection_right C hC,sub_self]

theorem lift_star (C : Matrix ι κ ℂ) (U : Operator κ) : (lift C U)ᴴ=lift C Uᴴ := by
  rw [lift,Matrix.conjTranspose_add,represented_star,complement_star]
  rfl

theorem lifted_twoSided (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (U V X : Operator κ) :
    lift C U*represented C X*(lift C V)ᴴ=represented C (U*X*Vᴴ) := by
  rw [lift_star]
  simp only [lift,Matrix.add_mul,Matrix.mul_add,complement_left C hC,
    complement_right C hC,represented_mul C hC,add_zero]

theorem lifted_adjoint (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (U X : Operator κ) :
    adjointAction (lift C U) (represented C X)=represented C (adjointAction U X) :=
  lifted_twoSided C hC U U X

/-- A source commutant condition is preserved through this same inclusion. -/
theorem represented_commute_iff (C : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (X Y : Operator κ) :
    Commute (represented C X) (represented C Y) ↔ Commute X Y := by
  change represented C X*represented C Y=represented C Y*represented C X ↔ X*Y=Y*X
  rw [represented_mul C hC,represented_mul C hC]
  exact (represented_injective C hC).eq_iff

/-- Equal source actions give equal supported ambient lifts, not merely
two unrelated implementers on two comparison spaces. -/
theorem same_lift_of_matched_frames (C : Matrix ι κ ℂ)
    (T U V : Operator κ) (hT : IsMatrixUnitary T) (hmatch : V*T=T*U) :
    lift (C*Tᴴ) V=lift C U := by
  have hv : Tᴴ*V*T=U := by
    rw [Matrix.mul_assoc,hmatch,← Matrix.mul_assoc,hT.1,Matrix.one_mul]
  have hp : projection (C*Tᴴ)=projection C := by
    simp only [projection,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᴴ T,hT.1,Matrix.one_mul]
  unfold lift
  rw [show complement (C*Tᴴ)=complement C by rw [complement,hp]; rfl]
  congr 1
  simpa only [represented,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc] using congrArg (represented C) hv

end
end ParticleEnumeration.IsometricClosedAction

namespace ParticleEnumeration.ActualRecordedAction
open BoundaryV2 ChallengeIV PartVSourceInclusion PartVSourcePauliFrame
open PartVOccurrenceProducts PartVActualRepresentationMatch
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

def actualColumn (V : U4) : Matrix (Fin 4 × Index) Index ℂ :=
  completeFrame*rawColumn V

theorem actualColumn_isometry (V : U4) : (actualColumn V)ᴴ*actualColumn V=1 := by
  simp only [actualColumn,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc completeFrameᴴ completeFrame,completeFrame_unitary.1,Matrix.one_mul,
    rawColumn_gram]

end
end ParticleEnumeration.ActualRecordedAction

namespace ParticleEnumeration.ActualLinkedRecordPhase
open BoundaryV2 ChallengeIV PartVSourcePauliFrame PartVActualRepresentationMatch
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def control (u : unitary ℂ) : Operator (Fin 2) := Matrix.diagonal ![(u:ℂ),1]

def phase (ι : Type*) [DecidableEq ι] (u : unitary ℂ) : Operator (Fin 2 × ι) :=
  control u ⊗ₖ (1:Operator ι)

def upper (X : Operator ι) : Operator (Fin 2 × ι) := Matrix.single (0:Fin 2) 1 1 ⊗ₖ X

def lower (X : Operator ι) : Operator (Fin 2 × ι) := Matrix.single (1:Fin 2) 0 1 ⊗ₖ X

theorem control_unitary (u : unitary ℂ) : IsMatrixUnitary (control u) := by
  constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [control,Matrix.mul_apply,Matrix.diagonal_apply]
  · exact u.property.1
  · exact u.property.2

theorem phase_unitary (u : unitary ℂ) : IsMatrixUnitary (phase ι u) := by
  constructor <;>
    simp only [phase,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,(control_unitary u).1,(control_unitary u).2,
      Matrix.one_mul,Matrix.one_kronecker_one]

theorem control_upper (u : unitary ℂ) :
    control u*Matrix.single (0:Fin 2) 1 1*(control u)ᴴ=
      (u:ℂ) • Matrix.single (0:Fin 2) 1 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [control,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.diagonal_apply,Matrix.single_apply]

theorem control_lower (u : unitary ℂ) :
    control u*Matrix.single (1:Fin 2) 0 1*(control u)ᴴ=
      star (u:ℂ) • Matrix.single (1:Fin 2) 0 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [control,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.diagonal_apply,Matrix.single_apply]

theorem phase_upper (u : unitary ℂ) (X : Operator ι) :
    adjointAction (phase ι u) (upper X)=(u:ℂ) • upper X := by
  simp only [adjointAction,phase,upper,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,control_upper,Matrix.smul_kronecker]

theorem phase_lower (u : unitary ℂ) (X : Operator ι) :
    adjointAction (phase ι u) (lower X)=star (u:ℂ) • lower X := by
  simp only [adjointAction,phase,lower,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,control_lower,Matrix.smul_kronecker]

theorem phase_intertwines_column (u : unitary ℂ) (C : Matrix ι κ ℂ) :
    phase ι u*((1:Operator (Fin 2)) ⊗ₖ C)=
      ((1:Operator (Fin 2)) ⊗ₖ C)*phase κ u := by
  simp only [phase,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

theorem full_record_phase (u : unitary ℂ) (C : Matrix ι κ ℂ)
    (X : Operator (Fin 2 × κ)) :
    adjointAction (phase ι u)
        (IsometricClosedAction.represented ((1:Operator (Fin 2)) ⊗ₖ C) X)=
      IsometricClosedAction.represented ((1:Operator (Fin 2)) ⊗ₖ C)
        (adjointAction (phase κ u) X) := by
  let D := (1:Operator (Fin 2)) ⊗ₖ C
  have hi : phase ι u*D=D*phase κ u := phase_intertwines_column u C
  have hs : Dᴴ*(phase ι u)ᴴ=(phase κ u)ᴴ*Dᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hi
  change phase ι u*(D*X*Dᴴ)*(phase ι u)ᴴ=D*(phase κ u*X*(phase κ u)ᴴ)*Dᴴ
  calc
    _ = (phase ι u*D)*X*(Dᴴ*(phase ι u)ᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi,hs]; simp only [Matrix.mul_assoc]

def actualUpper (V : U4) (X : M) : Operator (Fin 2 × (Fin 4 × Index)) :=
  IsometricClosedAction.represented ((1:Operator (Fin 2)) ⊗ₖ ActualRecordedAction.actualColumn V) (upper X)

def actualLower (V : U4) (X : M) : Operator (Fin 2 × (Fin 4 × Index)) :=
  IsometricClosedAction.represented ((1:Operator (Fin 2)) ⊗ₖ ActualRecordedAction.actualColumn V) (lower X)

theorem actual_upper_phase (V : U4) (u : unitary ℂ) (X : M) :
    adjointAction (phase (Fin 4 × Index) u) (actualUpper V X)=(u:ℂ) • actualUpper V X := by
  rw [actualUpper,full_record_phase,phase_upper]
  simp only [IsometricClosedAction.represented,Matrix.mul_smul,Matrix.smul_mul]

theorem actual_lower_phase (V : U4) (u : unitary ℂ) (X : M) :
    adjointAction (phase (Fin 4 × Index) u) (actualLower V X)=star (u:ℂ) • actualLower V X := by
  rw [actualLower,full_record_phase,phase_lower]
  simp only [IsometricClosedAction.represented,Matrix.mul_smul,Matrix.smul_mul]

end
end ParticleEnumeration.ActualLinkedRecordPhase

namespace ParticleEnumeration.ClosedRectangleAction
open BoundaryV2 ChallengeIV ActualLinkedRecordPhase
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem upper_ternary (X Y Z : M) :
    upper (X*Yᴴ*Z)=upper X*(upper Y)ᴴ*upper Z := by
  simp only [upper,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_single,
    star_one,← Matrix.mul_kronecker_mul,Matrix.single_mul_single_same,one_mul]

theorem actual_upper_ternary (V : U4) (X Y Z : M) :
    actualUpper V (X*Yᴴ*Z)=actualUpper V X*(actualUpper V Y)ᴴ*actualUpper V Z := by
  let D := (1:Operator (Fin 2)) ⊗ₖ ActualRecordedAction.actualColumn V
  have hD : Dᴴ*D=1 := by
    simp only [D,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,ActualRecordedAction.actualColumn_isometry,
      Matrix.one_kronecker_one]
  change IsometricClosedAction.represented D (upper (X*Yᴴ*Z))=
    IsometricClosedAction.represented D (upper X)*
      (IsometricClosedAction.represented D (upper Y))ᴴ*
      IsometricClosedAction.represented D (upper Z)
  rw [IsometricClosedAction.represented_star,
    IsometricClosedAction.represented_mul D hD,
    IsometricClosedAction.represented_mul D hD,upper_ternary]

theorem adjoint_ternary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W X Y Z : Operator ι) (hW : IsMatrixUnitary W) :
    adjointAction W (X*Yᴴ*Z)=
      adjointAction W X*(adjointAction W Y)ᴴ*adjointAction W Z := by
  simp only [adjointAction,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
    ← Matrix.mul_assoc Wᴴ W,hW.1,Matrix.one_mul]

end
end ParticleEnumeration.ClosedRectangleAction

namespace ParticleEnumeration.RetainedTernaryHull
open BoundaryV2 ChallengeIV ActualJointSpectrum ParentDerivedGeneral
open ParentDerivedActiveResolution
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def activeSpace (V : U4) : Submodule ℂ M :=
  LinearMap.range (R1672ActualActions.asLinear (activeSupport V))

theorem activeSpace_inside_hull (V : U4) : activeSpace V≤hull V := by
  obtain ⟨T,hT,_,hTP,_⟩ := support_inside_hull V
  rintro X ⟨Y,rfl⟩
  have hr : rowVec (act T (act (activeSupport V) Y)) ∈ LinearMap.range T.mulVecLin :=
    ⟨rowVec (act (activeSupport V) Y),rfl⟩
  rw [hT.2.2] at hr
  obtain ⟨Z,hZ,he⟩ := hr
  have hz := rowVec.injective he
  rw [← act_composition,hTP] at hz
  change act (activeSupport V) Y ∈ hull V
  rw [hz] at hZ
  exact hZ

theorem defect_seed_inside_active (V : U4) :
    defectSeed (fun p : Face => defect V p.val.1 p.val.2)≤activeSpace V := by
  apply Submodule.span_le.mpr
  rintro X ⟨p,Y,rfl⟩
  refine ⟨act (defect V p.val.1 p.val.2) Y,?_⟩
  change act (activeSupport V) (act (defect V p.val.1 p.val.2) Y)=_
  have hs := (support_defect V p).1
  change activeSupport V*defect V p.val.1 p.val.2=defect V p.val.1 p.val.2 at hs
  rw [← act_composition,hs]

theorem ternary_hull_exact (V : U4) : ChallengeIV.ternaryHull (activeSpace V)=hull V := by
  apply le_antisymm
  · exact ternaryHull_minimal _ _ (activeSpace_inside_hull V)
      (completeDefectBimodule_closed (allDefects V))
  · change ChallengeIV.ternaryHull (defectSeed (allDefects V))≤_
    rw [← six_faces_same_seed]
    exact ternaryHull_minimal _ _
      ((defect_seed_inside_active V).trans (le_ternaryHull _)) (ternaryHull_closed _)

end
end ParticleEnumeration.RetainedTernaryHull

namespace ParticleEnumeration.RetainedClosedExtension
open BoundaryV2 ChallengeIV ActualJointSpectrum ActualLinkedRecordPhase
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

abbrev RecordIndex := Fin 2 × (Fin 4 × Index)

abbrev RecordMatrix := Operator RecordIndex

def upperMap (V : U4) : M →ₗ[ℂ] RecordMatrix where
  toFun := actualUpper V
  map_add' X Y := by
    simp only [actualUpper,upper,Matrix.kronecker_add,
      IsometricClosedAction.represented,Matrix.mul_add,Matrix.add_mul]
  map_smul' a X := by
    simp only [actualUpper,upper,Matrix.kronecker_smul,
      IsometricClosedAction.represented,Matrix.mul_smul,Matrix.smul_mul,
      RingHom.id_apply]

def adjointMap (W : RecordMatrix) : RecordMatrix →ₗ[ℂ] RecordMatrix where
  toFun := adjointAction W
  map_add' X Y := by simp only [adjointAction,Matrix.mul_add,Matrix.add_mul]
  map_smul' a X := by
    simp only [adjointAction,Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply]

def hullImage (V : U4) : Submodule ℂ RecordMatrix := (hull V).map (upperMap V)

def preimage (V : U4) (W : RecordMatrix) : Submodule ℂ M :=
  (hullImage V).comap ((adjointMap W).comp (upperMap V))

theorem mem_preimage (V : U4) (W : RecordMatrix) (X : M) :
    X ∈ preimage V W ↔ ∃ Y ∈ hull V,
      actualUpper V Y=adjointAction W (actualUpper V X) := Iff.rfl

theorem preimage_ternary_closed (V : U4) (W : RecordMatrix)
    (hW : IsMatrixUnitary W) : IsTernaryClosed (preimage V W) := by
  intro X Y Z hX hY hZ
  obtain ⟨A,hA,hAX⟩ := (mem_preimage V W X).mp hX
  obtain ⟨B,hB,hBY⟩ := (mem_preimage V W Y).mp hY
  obtain ⟨C,hC,hCZ⟩ := (mem_preimage V W Z).mp hZ
  apply (mem_preimage V W _).mpr
  refine ⟨A*Bᴴ*C,completeDefectBimodule_closed (allDefects V) hA hB hC,?_⟩
  rw [ClosedRectangleAction.actual_upper_ternary,
    ClosedRectangleAction.actual_upper_ternary,
    ClosedRectangleAction.adjoint_ternary _ _ _ _ hW,hAX,hBY,hCZ]

theorem hull_preserved_from_active (V : U4) (W : RecordMatrix)
    (hW : IsMatrixUnitary W)
    (ha : ∀ X ∈ RetainedTernaryHull.activeSpace V,
      ∃ Y ∈ hull V,actualUpper V Y=adjointAction W (actualUpper V X)) :
    ∀ X ∈ hull V,∃ Y ∈ hull V,
      actualUpper V Y=adjointAction W (actualUpper V X) := by
  have hsub : RetainedTernaryHull.activeSpace V≤preimage V W :=
    fun X hX => (mem_preimage V W X).mpr (ha X hX)
  have hh := ternaryHull_minimal _ _ hsub (preimage_ternary_closed V W hW)
  rw [RetainedTernaryHull.ternary_hull_exact] at hh
  exact fun X hX => (mem_preimage V W X).mp (hh hX)

end
end ParticleEnumeration.RetainedClosedExtension

namespace ParticleEnumeration.HullNondegenerate
open BoundaryV2 ChallengeIV ActualJointSpectrum
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem scalar_of_rectangular_intertwining {τ : Type*} [Fintype τ]
    (A : Matrix τ Index ℂ) (W : M) (hA : A≠0)
    (he : ∀ X : M,(A*W)*X=(A*X)*W) : Scalar W := by
  obtain ⟨a,i,hai⟩ : ∃ a i,A a i≠0 := by
    by_contra! hz
    exact hA (Matrix.ext hz)
  refine ⟨(A*W) a i/A a i,?_⟩
  ext j k
  have ht := congrArg (fun B : Matrix τ Index ℂ => B a k)
    (he (Matrix.single i j 1))
  have ht' : (A*W) a i*(if j=k then 1 else 0)=A a i*W j k := by
    simpa [Matrix.mul_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel] using ht
  rw [Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  rw [div_mul_eq_mul_div,eq_div_iff hai]
  linear_combination ht'.symm

theorem scalar_unitary_fixed (W : M) (hW : IsMatrixUnitary W) (hs : Scalar W) :
    ∀ X : M,adjointAction W X=X := by
  obtain ⟨z,hz⟩ := hs
  have hu := congrArg (fun A : M => A (0,0) (0,0)) hW.1
  rw [hz] at hu
  have hu' : star z*z=1 := by
    simpa [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two] using hu
  exact (fixed_adjoint_iff_scalar W hW).mpr ⟨z,hu',hz⟩

theorem left_annihilator_zero {τ : Type*} [Fintype τ]
    (V : U4) (hV : hull V≠⊥) (A : Matrix τ Index ℂ)
    (ha : ∀ X ∈ hull V,A*X=0) : A=0 := by
  by_contra hn
  apply hV
  apply (zero_bimodule_iff_scalar_faces V).mpr
  intro p
  let W := plaquette V p.val.1 p.val.2
  have he (X : M) : (A*W)*X=(A*X)*W := by
    have hz := ha (act (defect V p.val.1 p.val.2) X)
      (R1672ActualActions.image_mem V p.val.1 p.val.2 X)
    rw [defect_apply,Matrix.mul_sub,sub_eq_zero] at hz
    have ht := congrArg (fun B : Matrix τ Index ℂ => B*W) hz
    simpa only [W,adjointAction,Matrix.mul_assoc,
      (plaquette_unitary V p.val.1 p.val.2).1,Matrix.mul_one] using ht
  exact (fixed_adjoint_iff_scalar W (plaquette_unitary V p.val.1 p.val.2)).mp
    (scalar_unitary_fixed W (plaquette_unitary V p.val.1 p.val.2)
      (scalar_of_rectangular_intertwining A W hn he))

theorem hull_star_closed (V : U4) : IsStarClosedSubmodule (hull V) := by
  change IsStarClosedSubmodule (ternaryHull (defectSeed (allDefects V)))
  rw [seed_eq_fixed_orthogonal]
  exact ternaryHull_star_closed (hilbertSchmidtOrthogonal_star_closed (commonCommutant V))

end
end ParticleEnumeration.HullNondegenerate

namespace ParticleEnumeration.ActualLinkColumns
open BoundaryV2 ChallengeIV ActualLinkedRecordPhase RetainedClosedExtension
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def slotColumn (a : Fin 2) (C : Matrix ι Index ℂ) : Matrix (Fin 2 × ι) Index ℂ :=
  fun p j => if p.1=a then C p.2 j else 0

omit [DecidableEq ι] in
theorem slotColumn_gram (a : Fin 2) (C : Matrix ι Index ℂ) :
    (slotColumn a C)ᴴ*slotColumn a C=Cᴴ*C := by
  ext i j
  fin_cases a <;>
    simp [slotColumn,Matrix.mul_apply,Fintype.sum_prod_type]

omit [Fintype ι] [DecidableEq ι] in
theorem slot_factor (a b : Fin 2) (C : Matrix ι Index ℂ) (X : M) :
    slotColumn a C*X*(slotColumn b C)ᴴ=
      Matrix.single a b 1 ⊗ₖ IsometricClosedAction.represented C X := by
  ext p q
  by_cases hp : p.1=a <;> by_cases hq : q.1=b <;>
    simp [slotColumn,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply,Matrix.single_apply,IsometricClosedAction.represented,
      hp,hq] <;> aesop

def column (V : U4) (a : Fin 2) : Matrix RecordIndex Index ℂ :=
  slotColumn a (ActualRecordedAction.actualColumn V)

theorem column_isometry (V : U4) (a : Fin 2) : (column V a)ᴴ*column V a=1 := by
  rw [column,slotColumn_gram,ActualRecordedAction.actualColumn_isometry]

theorem actualUpper_factor (V : U4) (X : M) :
    actualUpper V X=column V 0*X*(column V 1)ᴴ := by
  rw [column,column,slot_factor]
  simp only [actualUpper,upper,IsometricClosedAction.represented,
    Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

end
end ParticleEnumeration.ActualLinkColumns

namespace ParticleEnumeration.NonzeroHullClosedAction
open BoundaryV2 ChallengeIV ActualJointSpectrum ActualLinkedRecordPhase
open ActualLinkColumns RetainedClosedExtension
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem column_preserved (V : U4) (hV : hull V≠⊥)
    (C D : Matrix ι Index ℂ) (hC : Cᴴ*C=1) (hD : Dᴴ*D=1)
    (W : Operator ι) (hW : IsMatrixUnitary W)
    (ha : ∀ X ∈ hull V,∃ Y : M,
      adjointAction W (C*X*Dᴴ)=C*Y*Dᴴ) :
    W*C=C*(Cᴴ*W*C) := by
  let Q : Operator ι := 1-C*Cᴴ
  have hQC : Q*C=0 := by
    simp only [Q,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,hC,Matrix.mul_one,
      sub_self]
  have hz : Q*W*C=0 := HullNondegenerate.left_annihilator_zero V hV _ (by
    intro X hX
    obtain ⟨Y,hY⟩ := ha X hX
    have he := congrArg (fun A : Operator ι => Q*A*W*D) hY
    change Q*(W*(C*X*Dᴴ)*Wᴴ)*W*D=Q*(C*Y*Dᴴ)*W*D at he
    have hl : Q*(W*(C*X*Dᴴ)*Wᴴ)*W*D=(Q*W*C)*X := by
      simp only [Matrix.mul_assoc,hW.1,hD,Matrix.mul_one]
    have hr : Q*(C*Y*Dᴴ)*W*D=0 := by
      calc
        _ = (Q*C)*Y*Dᴴ*W*D := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hQC]; simp
    rw [hl,hr] at he
    exact he)
  have he : W*C-C*(Cᴴ*W*C)=0 := by
    simpa only [Q,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc] using hz
  exact sub_eq_zero.mp he

theorem compression_unitary (C : Matrix ι Index ℂ) (hC : Cᴴ*C=1)
    (W : Operator ι) (hW : IsMatrixUnitary W)
    (he : W*C=C*(Cᴴ*W*C)) : IsMatrixUnitary (Cᴴ*W*C) := by
  have hh := congrArg (fun A : Matrix ι Index ℂ => Aᴴ*A) he
  have hl : (W*C)ᴴ*(W*C)=1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Wᴴ W,hW.1,Matrix.one_mul,hC]
  have hr : (C*(Cᴴ*W*C))ᴴ*(C*(Cᴴ*W*C))=(Cᴴ*W*C)ᴴ*(Cᴴ*W*C) := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc Cᴴ C,hC,Matrix.one_mul]
  rw [hl,hr] at hh
  exact ⟨hh.symm,mul_eq_one_comm.mp hh.symm⟩

theorem hull_implementation (V : U4) (hV : hull V≠⊥)
    (W : RecordMatrix) (hW : IsMatrixUnitary W)
    (ha : ∀ X ∈ hull V,∃ Y ∈ hull V,
      actualUpper V Y=adjointAction W (actualUpper V X)) :
    ∃ L R : U4,
      (W*column V 0=column V 0*(L:M)) ∧
      (W*column V 1=column V 1*(R:M)) ∧
      ∀ X : M,adjointAction W (actualUpper V X)=
        actualUpper V ((L:M)*X*(R:M)ᴴ) := by
  have hleft := column_preserved V hV (column V 0) (column V 1)
    (column_isometry V 0) (column_isometry V 1) W hW (by
      intro X hX
      obtain ⟨Y,_,he⟩ := ha X hX
      exact ⟨Y,by simpa only [actualUpper_factor] using he.symm⟩)
  have hright := column_preserved V hV (column V 1) (column V 0)
    (column_isometry V 1) (column_isometry V 0) W hW (by
      intro X hX
      obtain ⟨Y,_,he⟩ := ha Xᴴ (HullNondegenerate.hull_star_closed V hX)
      have hs := congrArg Matrix.conjTranspose he.symm
      refine ⟨Yᴴ,?_⟩
      simpa only [actualUpper_factor,adjointAction,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc] using hs)
  let L : U4 := ⟨(column V 0)ᴴ*W*column V 0,
    compression_unitary _ (column_isometry V 0) W hW hleft⟩
  let R : U4 := ⟨(column V 1)ᴴ*W*column V 1,
    compression_unitary _ (column_isometry V 1) W hW hright⟩
  refine ⟨L,R,hleft,hright,?_⟩
  intro X
  have hrightStar := congrArg Matrix.conjTranspose hright
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at hrightStar
  change (column V 1)ᴴ*Wᴴ=(R:M)ᴴ*(column V 1)ᴴ at hrightStar
  rw [actualUpper_factor,actualUpper_factor]
  change W*(column V 0*X*(column V 1)ᴴ)*Wᴴ=
    column V 0*((L:M)*X*(R:M)ᴴ)*(column V 1)ᴴ
  calc
    _ = (W*column V 0)*X*((column V 1)ᴴ*Wᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hleft,hrightStar]; simp only [L,Matrix.mul_assoc]

end
end ParticleEnumeration.NonzeroHullClosedAction

namespace ParticleEnumeration.IsometricCommutantTransfer
open BoundaryV2 ChallengeIV
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem adjoint_intertwining (J : Matrix ι κ ℂ)
    (S : Operator ι) (T : Operator κ)
    (hS : IsMatrixUnitary S) (hT : IsMatrixUnitary T)
    (he : S*J=J*T) : Jᴴ*S=T*Jᴴ := by
  have hh := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at hh
  have h := congrArg (fun A : Matrix κ ι ℂ => T*A*S) hh
  simpa only [Matrix.mul_assoc,← Matrix.mul_assoc T Tᴴ,hT.2,
    Matrix.one_mul,hS.1,Matrix.mul_one] using h.symm

theorem represented_commute_iff (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1)
    (S : Operator ι) (T : Operator κ)
    (hS : IsMatrixUnitary S) (hT : IsMatrixUnitary T)
    (he : S*J=J*T) (P : Operator κ) :
    Commute S (J*P*Jᴴ) ↔ Commute T P := by
  have hs := adjoint_intertwining J S T hS hT he
  have hl : S*(J*P*Jᴴ)=J*(T*P)*Jᴴ := by
    calc
      _ = (S*J)*P*Jᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [he]; simp only [Matrix.mul_assoc]
  have hr : (J*P*Jᴴ)*S=J*(P*T)*Jᴴ := by
    calc
      _ = J*P*(Jᴴ*S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hs]; simp only [Matrix.mul_assoc]
  constructor
  · intro h
    have hh := h.eq
    rw [hl,hr] at hh
    have hc := congrArg (fun A : Operator ι => Jᴴ*A*J) hh
    have recover (A : Operator κ) : Jᴴ*(J*A*Jᴴ)*J=A := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ J,hJ,
        Matrix.one_mul,Matrix.mul_one]
    rw [recover,recover] at hc
    exact hc
  · intro h
    change S*(J*P*Jᴴ)=(J*P*Jᴴ)*S
    rw [hl,hr,h.eq]

end
end ParticleEnumeration.IsometricCommutantTransfer

namespace ParticleEnumeration.ActualHistorySymmetryMatch
open BoundaryV2 ChallengeIV PartV3ClosedEntanglement
open PartVCarrierDilationMatch PartVCarrierHistory PartVRegionalCount
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def receiving (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) : Matrix.unitaryGroup (σ × κ) ℂ :=
  ⟨liftCarrier (σ:=σ) ((F μ*S*(F μ)⁻¹):Operator κ),liftCarrier_unitary (σ:=σ) (F μ*S*(F μ)⁻¹)⟩

def incoming (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) : Operator (Fin 4 × (σ × κ)) :=
  incomingComparison V (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ)))

def selectedFilter (μ : Fin 4) (x : σ → EventPoint) : Operator (Fin 4 × (σ × κ)) :=
  Matrix.single μ μ 1 ⊗ₖ zeroEvent (κ:=κ) x

omit [Fintype σ] [Fintype κ] in
theorem filter_as_record (μ : Fin 4) (x : σ → EventPoint) :
    selectedFilter (κ:=κ) μ x=
      recordOperator (fun ν : Fin 4 => if ν=μ then zeroEvent (κ:=κ) x else 0) := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases ha : a=μ <;> by_cases hb : b=μ <;> by_cases hab : a=b <;>
    simp_all [selectedFilter,recordOperator,Matrix.kroneckerMap_apply,Matrix.single_apply] <;> aesop

theorem control_event_commutes (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (x : σ → EventPoint) :
    Commute (control (fun ν => (receiving (σ:=σ) F S ν:Operator (σ × κ))))
      (selectedFilter (κ:=κ) μ x) := by
  change recordOperator (fun ν => (receiving (σ:=σ) F S ν:Operator (σ × κ)))*_=
    _*recordOperator (fun ν => (receiving (σ:=σ) F S ν:Operator (σ × κ)))
  rw [filter_as_record,record_mul,record_mul]
  congr 1
  funext ν
  by_cases h : ν=μ
  · rw [ite_eq_left h]
    exact (PartVIncidentInteraction.origin_commutes x
      ((F ν*S*(F ν)⁻¹):Operator κ)).symm
  · rw [ite_eq_right h,Matrix.mul_zero,Matrix.zero_mul]

def incomingFilter (V : U4) (μ : Fin 4) (x : σ → EventPoint) :
    Operator (Fin 4 × (σ × κ)) :=
  adjointAction (pauliDirection V ⊗ₖ (1:Operator (σ × κ)))ᴴ
    (selectedFilter (κ:=κ) μ x)

theorem incoming_event_commutes (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (x : σ → EventPoint) :
    Commute (incoming (σ:=σ) V F S) (incomingFilter V μ x) := by
  let C := (pauliDirection V ⊗ₖ (1:Operator (σ × κ)))ᴴ
  have hC : Cᴴ*C=1 := by
    simpa only [C,Matrix.conjTranspose_conjTranspose] using
      (PartVCarrierDilationMatch.window_unitary (κ:=σ × κ) V).2
  have hc := (IsometricClosedAction.represented_commute_iff C hC
    (control (fun ν => (receiving (σ:=σ) F S ν:Operator (σ × κ)))) (selectedFilter μ x)).mpr
      (control_event_commutes F S μ x)
  simpa only [incoming,incomingComparison,incomingFilter,adjointAction,
    IsometricClosedAction.represented,C,Matrix.conjTranspose_conjTranspose] using hc

end
end ParticleEnumeration.ActualHistorySymmetryMatch

namespace ParticleEnumeration.ActualHistorySymmetryGroup
open BoundaryV2 ChallengeIV ActualHistorySymmetryMatch
open PartVCarrierDilationMatch PartVCarrierHistory PartVRegionalCount
open PartVActualCarrierAdvance PartVCarrierAdvance
open PartV3ClosedEntanglement
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

theorem control_mul (A B : Fin 4 → Operator κ) :
    control (fun μ => A μ*B μ)=control A*control B :=
  (record_mul A B).symm

end
end ParticleEnumeration.ActualHistorySymmetryGroup

namespace ParticleEnumeration.ActualHistoryCommonLift
open BoundaryV2 ChallengeIV PartV3ClosedEntanglement
open ActualHistorySymmetryMatch PartVCarrierDilationMatch
open IsometricClosedAction
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem lift_column {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] (C : Matrix ι τ ℂ) (hC : Cᴴ*C=1)
    (U : Operator τ) : lift C U*C=C*U := by
  simp only [lift,represented,complement,projection,Matrix.add_mul,Matrix.sub_mul,
    Matrix.one_mul,Matrix.mul_assoc,hC,Matrix.mul_one,sub_self,add_zero]

theorem lift_commutes {ι τ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype τ] [DecidableEq τ] (C : Matrix ι τ ℂ) (hC : Cᴴ*C=1)
    (U P : Operator τ) (hc : Commute U P) : Commute (lift C U) (represented C P) := by
  change _*_=_*_
  simp only [lift,Matrix.add_mul,Matrix.mul_add,complement_left C hC,
    complement_right C hC,represented_mul C hC,add_zero]
  rw [hc.eq]

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def ambient (F : Fin 4 → Matrix.unitaryGroup κ ℂ) (S : Matrix.unitaryGroup κ ℂ) :
    Operator (Fin 4 × (Fin 4 × (σ × κ))) :=
  lift (PartVForcedIncomingRestriction.receivingMap (κ:=σ × κ))
    (control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))))

theorem same_lift (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) :
    lift (PartV3ClosedEntanglement.column (κ:=σ × κ) V)
      (incoming (σ:=σ) V F S)=ambient F S := by
  let B := pauliDirection V ⊗ₖ (1:Operator (σ × κ))
  have hB : IsMatrixUnitary B := PartVCarrierDilationMatch.window_unitary (κ:=σ × κ) V
  have hm : incoming (σ:=σ) V F S*Bᴴ=
      Bᴴ*control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))) := by
    change (Bᴴ*control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ)))*B)*Bᴴ=_
    simp only [Matrix.mul_assoc,hB.2,Matrix.mul_one]
  have he := same_lift_of_matched_frames
    (PartVForcedIncomingRestriction.receivingMap (κ:=σ × κ)) Bᴴ
    (control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))))
    (incoming (σ:=σ) V F S) (isMatrixUnitary_adjoint hB) hm
  rw [PartV3ClosedEntanglement.column_eq]
  simpa only [B,PartVForcedIncomingRestriction.receivingMap,ambient,
    Matrix.conjTranspose_conjTranspose] using he

theorem both_inclusions (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) :
    ambient (σ:=σ) F S*PartV3ClosedEntanglement.column V=
      PartV3ClosedEntanglement.column V*incoming (σ:=σ) V F S ∧
    ambient (σ:=σ) F S*PartVForcedIncomingRestriction.receivingMap=
      PartVForcedIncomingRestriction.receivingMap*
        control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ))) := by
  constructor
  · rw [← same_lift V F S]
    exact lift_column _ (column_gram V) _
  · exact lift_column _ PartVForcedIncomingRestriction.receivingMap_gram _

theorem incoming_filter_forced (V : U4) (μ : Fin 4) (x : σ → EventPoint) :
    incomingFilter (κ:=κ) V μ x=
      PartVForcedIncomingRestriction.incoming V (selectedFilter (κ:=κ) μ x) := by
  rw [PartVForcedIncomingRestriction.incoming_formula]
  rfl

theorem same_event_projection (V : U4) (μ : Fin 4) (x : σ → EventPoint) :
    complete V (incomingFilter (κ:=κ) V μ x)=
      PartVForcedIncomingRestriction.receivingOutput (selectedFilter (κ:=κ) μ x) := by
  rw [incoming_filter_forced,PartVForcedIncomingRestriction.complete_restriction]

theorem ambient_event_commutes (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (μ : Fin 4) (x : σ → EventPoint) :
    Commute (ambient (σ:=σ) F S) (complete V (incomingFilter V μ x)) ∧
    Commute (ambient (σ:=σ) F S)
      (PartVForcedIncomingRestriction.receivingOutput (selectedFilter (κ:=κ) μ x)) := by
  have hc : Commute (ambient (σ:=σ) F S)
      (PartVForcedIncomingRestriction.receivingOutput (selectedFilter (κ:=κ) μ x)) :=
    lift_commutes _ PartVForcedIncomingRestriction.receivingMap_gram _ _
      (control_event_commutes F S μ x)
  exact ⟨by rw [same_event_projection]; exact hc,hc⟩

theorem complete_record_action (V : U4) (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (R : Operator (Fin 4 × (σ × κ))) :
    adjointAction (ambient F S) (complete V R)=
      complete V (adjointAction (incoming (σ:=σ) V F S) R) := by
  rw [← same_lift V F S]
  exact lifted_adjoint _ (column_gram V) _ R

theorem receiving_record_action (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) (R : Operator (Fin 4 × (σ × κ))) :
    adjointAction (ambient F S) (PartVForcedIncomingRestriction.receivingOutput R)=
      PartVForcedIncomingRestriction.receivingOutput
        (adjointAction (control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ)))) R) :=
  lifted_adjoint _ PartVForcedIncomingRestriction.receivingMap_gram _ R

end
end ParticleEnumeration.ActualHistoryCommonLift

namespace ParticleEnumeration.ActualAmplitudeHistoryMatch
open BoundaryV2 ChallengeIV ActualLinkedRecordPhase RetainedClosedExtension
open ActualHistorySymmetryMatch ActualHistoryCommonLift
open PartVCarrierDilationMatch PartVCarrierHistory
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {σ κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ] [DecidableEq κ]

def frame (F : Fin 4 → Matrix.unitaryGroup κ ℂ) : Operator (Fin 4 × (σ × κ)) :=
  PartVCarrierDilationMatch.control (fun μ => liftCarrier (σ:=σ) (F μ:Operator κ))

def uniform (S : Matrix.unitaryGroup κ ℂ) : Operator (Fin 4 × (σ × κ)) :=
  (1:Operator (Fin 4)) ⊗ₖ liftCarrier (σ:=σ) (S:Operator κ)

omit [Fintype κ] [DecidableEq κ] in
theorem control_constant (A : Operator κ) :
    PartVCarrierDilationMatch.control (fun _ : Fin 4 => A)=(1:Operator (Fin 4)) ⊗ₖ A := by
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases h : a=b <;> simp [PartVCarrierDilationMatch.control,Matrix.kroneckerMap_apply,h]

theorem receiving_frame_intertwines (F : Fin 4 → Matrix.unitaryGroup κ ℂ)
    (S : Matrix.unitaryGroup κ ℂ) :
    PartVCarrierDilationMatch.control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × κ)))*frame F=
      frame F*uniform S := by
  rw [frame,uniform,← control_constant]
  rw [← ActualHistorySymmetryGroup.control_mul,← ActualHistorySymmetryGroup.control_mul]
  congr 1
  funext μ
  change liftCarrier (σ:=σ) ((F μ*S*(F μ)⁻¹):Operator κ)*liftCarrier (F μ:Operator κ)=
    liftCarrier (F μ:Operator κ)*liftCarrier (S:Operator κ)
  rw [← liftCarrier_mul,← liftCarrier_mul]
  have he : (F μ*S*(F μ)⁻¹)*F μ=F μ*S := by group
  exact congrArg (fun U : Matrix.unitaryGroup κ ℂ => liftCarrier (σ:=σ) (U:Operator κ)) he

theorem uniform_tensor_action (S : Matrix.unitaryGroup κ ℂ)
    (p : Operator (Fin 4)) (H : Operator σ) (Y : Operator κ) :
    adjointAction (uniform (σ:=σ) S) (p ⊗ₖ (H ⊗ₖ Y))=
      p ⊗ₖ (H ⊗ₖ adjointAction (S:Operator κ) Y) := by
  simp only [uniform,liftCarrier,adjointAction,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]

def record (V₀ : U4) (F : Fin 4 → Matrix.unitaryGroup RecordIndex ℂ)
    (p : Operator (Fin 4)) (H : Operator σ) (X : M) :
    Operator (Fin 4 × (σ × RecordIndex)) :=
  adjointAction (frame (σ:=σ) F) (p ⊗ₖ (H ⊗ₖ actualUpper V₀ X))

def phiMinus (V V₀ : U4) (F : Fin 4 → Matrix.unitaryGroup RecordIndex ℂ)
    (p : Operator (Fin 4)) (H : Operator σ) (X : M) :=
  PartVForcedIncomingRestriction.incoming V (record V₀ F p H X)

def phiPlus (V₀ : U4) (F : Fin 4 → Matrix.unitaryGroup RecordIndex ℂ)
    (p : Operator (Fin 4)) (H : Operator σ) (X : M) :=
  PartVForcedIncomingRestriction.receivingOutput (record V₀ F p H X)

theorem record_intertwines (V₀ : U4)
    (F : Fin 4 → Matrix.unitaryGroup RecordIndex ℂ)
    (S : Matrix.unitaryGroup RecordIndex ℂ) (f : M → M)
    (hs : ∀ X,adjointAction (S:RecordMatrix) (actualUpper V₀ X)=actualUpper V₀ (f X))
    (p : Operator (Fin 4)) (H : Operator σ) (X : M) :
    adjointAction (PartVCarrierDilationMatch.control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × RecordIndex))))
      (record V₀ F p H X)=record V₀ F p H (f X) := by
  change adjointAction
      (PartVCarrierDilationMatch.control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × RecordIndex))))
      (adjointAction (frame (σ:=σ) F) (p ⊗ₖ (H ⊗ₖ actualUpper V₀ X)))=
    adjointAction (frame (σ:=σ) F) (p ⊗ₖ (H ⊗ₖ actualUpper V₀ (f X)))
  calc
    _ = adjointAction
        (PartVCarrierDilationMatch.control (fun μ => (receiving (σ:=σ) F S μ:Operator (σ × RecordIndex)))*frame F)
        (p ⊗ₖ (H ⊗ₖ actualUpper V₀ X)) := adjointAction_comp _ _ _
    _ = adjointAction (frame F*uniform S) (p ⊗ₖ (H ⊗ₖ actualUpper V₀ X)) := by
      rw [receiving_frame_intertwines]
    _ = adjointAction (frame F) (adjointAction (uniform S)
        (p ⊗ₖ (H ⊗ₖ actualUpper V₀ X))) := (adjointAction_comp _ _ _).symm
    _ = _ := by rw [uniform_tensor_action,hs]

theorem both_amplitude_descriptions (V V₀ : U4)
    (F : Fin 4 → Matrix.unitaryGroup RecordIndex ℂ)
    (S : Matrix.unitaryGroup RecordIndex ℂ) (f : M → M)
    (hs : ∀ X,adjointAction (S:RecordMatrix) (actualUpper V₀ X)=actualUpper V₀ (f X))
    (p : Operator (Fin 4)) (H : Operator σ) (X : M) :
    adjointAction (ambient (σ:=σ) F S) (phiPlus V₀ F p H X)=phiPlus V₀ F p H (f X) ∧
    adjointAction (incoming (σ:=σ) V F S) (phiMinus V V₀ F p H X)=
      phiMinus V V₀ F p H (f X) := by
  classical
  have hp : adjointAction (ambient (σ:=σ) F S) (phiPlus V₀ F p H X)=
      phiPlus V₀ F p H (f X) := by
    rw [phiPlus,phiPlus,receiving_record_action (σ:=σ),record_intertwines (σ:=σ) V₀ F S f hs]
  refine ⟨hp,?_⟩
  apply IsometricClosedAction.represented_injective
    (PartV3ClosedEntanglement.column (κ:=σ × RecordIndex) V)
    (PartV3ClosedEntanglement.column_gram V)
  change PartV3ClosedEntanglement.complete V
      (adjointAction (incoming (σ:=σ) V F S) (phiMinus V V₀ F p H X))=
    PartV3ClosedEntanglement.complete V (phiMinus V V₀ F p H (f X))
  rw [← complete_record_action (σ:=σ),phiMinus,phiMinus,
    PartVForcedIncomingRestriction.complete_restriction,
    PartVForcedIncomingRestriction.complete_restriction]
  exact hp

end
end ParticleEnumeration.ActualAmplitudeHistoryMatch

namespace ParticleEnumeration.SectorKernelEquations
open BoundaryV2 ChallengeIV ActualJointSpectrum ActualLinkedRecordPhase RetainedClosedExtension
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

theorem actual_upper_star (V : U4) (X : M) : (actualUpper V X)ᴴ=actualLower V Xᴴ := by
  simp only [actualUpper,actualLower,IsometricClosedAction.represented_star,
    upper,lower,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_single,star_one]

end
end ParticleEnumeration.SectorKernelEquations

namespace ParticleEnumeration.JointPairTests
open BoundaryV2 ChallengeIV
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def action (L R : U4) : EndM := BoundaryV2.twoSided (L:M) (R:M)ᴴ

theorem action_apply (L R : U4) (X : M) : act (action L R) X=(L:M)*X*(R:M)ᴴ := by
  rw [action,BoundaryV2.act_twoSided]

theorem action_mul (L R A B : U4) : action L R*action A B=action (L*A) (R*B) := by
  simp only [action,twoSided_mul,Submonoid.coe_mul,Matrix.conjTranspose_mul]

theorem action_unitary (L R : U4) : IsMatrixUnitary (action L R) := by
  constructor <;>
    simp only [action,twoSided_adjoint,twoSided_mul,Matrix.conjTranspose_conjTranspose,
      (unitary_eqs L).1,(unitary_eqs R).1,(unitary_eqs L).2,(unitary_eqs R).2] <;>
    simp [BoundaryV2.twoSided]

theorem common_scale (u : unitary ℂ) (A B : M) :
    BoundaryV2.twoSided ((u:ℂ) • A) (((u:ℂ) • B)ᴴ)=BoundaryV2.twoSided A Bᴴ := by
  rw [BoundaryV2.twoSided,Matrix.conjTranspose_smul,Matrix.transpose_smul,
    Matrix.smul_kronecker,Matrix.kronecker_smul,smul_smul,u.property.2,one_smul]
  rfl

theorem action_eq_iff (L R A B : U4) : action L R=action A B ↔
    ∃ u : unitary ℂ,(L:M)=(u:ℂ) • (A:M) ∧ (R:M)=(u:ℂ) • (B:M) := by
  constructor
  · intro h
    have hact (X : M) : BoundaryV2.rectangularAction L R X=BoundaryV2.rectangularAction A B X := by
      have he := congrArg (fun T : EndM => act T X) h
      simpa only [action_apply,BoundaryV2.rectangularAction] using he
    have hfix (X : M) : BoundaryV2.rectangularAction (A⁻¹*L) (B⁻¹*R) X=X := by
      calc
        _ = BoundaryV2.rectangularAction A⁻¹ B⁻¹ (BoundaryV2.rectangularAction L R X) :=
          BoundaryV2.rectangularAction_mul A⁻¹ L B⁻¹ R X
        _ = BoundaryV2.rectangularAction A⁻¹ B⁻¹ (BoundaryV2.rectangularAction A B X) := by rw [hact]
        _ = X := by
          rw [← BoundaryV2.rectangularAction_mul,inv_mul_cancel,inv_mul_cancel,
            BoundaryV2.rectangularAction_one]
    obtain ⟨z,hz,hL,hR⟩ :=
      (BoundaryV2.rectangularAction_fixed_iff_diagonalScalar (A⁻¹*L) (B⁻¹*R)).mp hfix
    refine ⟨⟨z,Unitary.mem_iff_star_mul_self.mpr hz⟩,?_,?_⟩
    · have he := congrArg (fun G : M => (A:M)*G) hL
      simpa only [← Submonoid.coe_mul,mul_inv_cancel_left,Matrix.mul_smul,Matrix.mul_one] using he
    · have he := congrArg (fun G : M => (B:M)*G) hR
      simpa only [← Submonoid.coe_mul,mul_inv_cancel_left,Matrix.mul_smul,Matrix.mul_one] using he
  · rintro ⟨u,hL,hR⟩
    rw [action,action,hL,hR,common_scale]

theorem face_test (L R W : U4) : Commute (action L R) (barredUnitary (W:M)) ↔
    ∃ u : unitary ℂ,(L:M)*(W:M)=(u:ℂ) • ((W:M)*(L:M)) ∧
      (R:M)*(W:M)=(u:ℂ) • ((W:M)*(R:M)) := by
  change action L R*action W W=action W W*action L R ↔ _
  rw [action_mul,action_mul,action_eq_iff]
  rfl

end
end ParticleEnumeration.JointPairTests

namespace ParticleEnumeration.ActualUpperSectorMatch
open BoundaryV2 ChallengeIV ActualJointSpectrum ActualLinkedRecordPhase
open PartVSourceInclusion ActualLinkColumns RetainedClosedExtension
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def rectangleColumn (C D : Matrix ι κ ℂ) := C ⊗ₖ D.map (starRingEnd ℂ)

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem conjugate_star (D : Matrix ι κ ℂ) :
    (D.map (starRingEnd ℂ))ᴴ=Dᴴ.map (starRingEnd ℂ) := by
  ext i j
  simp only [Matrix.conjTranspose_apply,Matrix.map_apply]
  rfl

theorem rectangle_gram (C D : Matrix ι κ ℂ) (hC : Cᴴ*C=1) (hD : Dᴴ*D=1) :
    (rectangleColumn C D)ᴴ*rectangleColumn C D=1 := by
  rw [rectangleColumn,Matrix.conjTranspose_kronecker,conjugate_star,
    ← Matrix.mul_kronecker_mul,← conjugate_mul,hC,hD]
  simp

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem rectangle_action (C D : Matrix ι κ ℂ) (X : Operator κ) :
    rectangleColumn C D*ᵥ vec X=vec (C*X*Dᴴ) := by
  funext ⟨p,q⟩
  simp only [rectangleColumn,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.map_apply,vec,Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change C p j*star (D q i)*X j i=C p j*X j i*star (D q i)
  ring

theorem rectangle_intertwining (C D : Matrix ι κ ℂ)
    (W : Operator ι) (L R : Operator κ) (hC : W*C=C*L) (hD : W*D=D*R) :
    operatorLift W*rectangleColumn C D=
      rectangleColumn C D*(L ⊗ₖ R.map (starRingEnd ℂ)) := by
  rw [operatorLift,rectangleColumn,← Matrix.mul_kronecker_mul,
    ← conjugate_mul,hC,hD,conjugate_mul,Matrix.mul_kronecker_mul]

def upperColumn (V : U4) := rectangleColumn (column V 0) (column V 1)

theorem upper_gram (V : U4) : (upperColumn V)ᴴ*upperColumn V=1 :=
  rectangle_gram _ _ (column_isometry V 0) (column_isometry V 1)

theorem upper_action (V : U4) (X : M) :
    upperColumn V*ᵥ vec X=vec (actualUpper V X) := by
  rw [actualUpper_factor]
  exact rectangle_action _ _ X

theorem pair_action_matrix (L R : U4) :
    JointPairTests.action L R=(L:M) ⊗ₖ (R:M).map (starRingEnd ℂ) := by
  rfl

theorem upper_intertwining (V : U4) (W : RecordMatrix) (L R : U4)
    (hL : W*column V 0=column V 0*(L:M))
    (hR : W*column V 1=column V 1*(R:M)) :
    operatorLift W*upperColumn V=upperColumn V*JointPairTests.action L R := by
  rw [pair_action_matrix]
  exact rectangle_intertwining (column V 0) (column V 1) W (L:M) (R:M) hL hR

theorem upper_commutation_exact (V : U4) (W : RecordMatrix)
    (hW : IsMatrixUnitary W) (L R : U4)
    (hL : W*column V 0=column V 0*(L:M))
    (hR : W*column V 1=column V 1*(R:M)) (P : EndM) :
    Commute (operatorLift W) (upperColumn V*P*(upperColumn V)ᴴ) ↔
      Commute (JointPairTests.action L R) P := by
  have hs : IsMatrixUnitary (operatorLift W) := by
    constructor
    · exact operatorLift_gram W hW.1
    · rw [← operatorLift_star,← operatorLift_mul,hW.2,operatorLift_one]
  exact IsometricCommutantTransfer.represented_commute_iff _ (upper_gram V)
    _ _ hs (JointPairTests.action_unitary L R) (upper_intertwining V W L R hL hR) P

theorem upper_intertwining_of_action (V : U4) (W : RecordMatrix) (L R : U4)
    (h : ∀ X : M,adjointAction W (actualUpper V X)=
      actualUpper V ((L:M)*X*(R:M)ᴴ)) :
    operatorLift W*upperColumn V=upperColumn V*JointPairTests.action L R := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  let X : M := fun i j => x (i,j)
  have hx : vec X=x := by funext p; rfl
  rw [← hx,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    upper_action,operatorLift_action]
  change vec (adjointAction W (actualUpper V X))=
    upperColumn V*ᵥ (JointPairTests.action L R*ᵥ vec X)
  rw [h,← vec_act,upper_action,JointPairTests.action_apply]

theorem upper_commutation_from_action (V : U4) (W : RecordMatrix)
    (hW : IsMatrixUnitary W) (L R : U4)
    (h : ∀ X : M,adjointAction W (actualUpper V X)=
      actualUpper V ((L:M)*X*(R:M)ᴴ)) (P : EndM) :
    Commute (operatorLift W) (upperColumn V*P*(upperColumn V)ᴴ) ↔
      Commute (JointPairTests.action L R) P := by
  have hs : IsMatrixUnitary (operatorLift W) := by
    constructor
    · exact operatorLift_gram W hW.1
    · rw [← operatorLift_star,← operatorLift_mul,hW.2,operatorLift_one]
  exact IsometricCommutantTransfer.represented_commute_iff _ (upper_gram V)
    _ _ hs (JointPairTests.action_unitary L R) (upper_intertwining_of_action V W L R h) P

end
end ParticleEnumeration.ActualUpperSectorMatch

namespace ParticleEnumeration.FullSectorClosedSymmetry
open BoundaryV2 ChallengeIV ActualJointSpectrum ActualLinkedRecordPhase
open RetainedClosedExtension ActualUpperSectorMatch
open scoped Matrix Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def stationary (V : U4) (W : RecordMatrix) : Prop :=
  ∀ B∈actualSectorAlgebra V,Commute (PartVSourceInclusion.operatorLift W)
    (upperColumn V*B*(upperColumn V)ᴴ)

def retains (V : U4) (W : RecordMatrix) : Prop :=
  ∀ X∈RetainedTernaryHull.activeSpace V,∃ Y∈hull V,actualUpper V Y=adjointAction W (actualUpper V X)

def acts (V : U4) (W : RecordMatrix) (u : unitary ℂ) : Prop :=
  (∀ X : M,adjointAction W (actualUpper V X)=(u:ℂ) • actualUpper V X) ∧
  (∀ X : M,adjointAction W (actualLower V X)=star (u:ℂ) • actualLower V X)

abbrev scalar (u : unitary ℂ) : U4 := BoundaryV2.scalarUnitaryMatrix Index u

theorem scalar_action (u : unitary ℂ) : JointPairTests.action (scalar u) 1=(u:ℂ) • (1:EndM) := by
  change BoundaryV2.twoSided ((u:ℂ) • (1:M)) (1:M)ᴴ=(u:ℂ) • (1:EndM)
  simp [BoundaryV2.twoSided,Matrix.smul_kronecker]

theorem upper_scalar (V : U4) (u : unitary ℂ) (X : M) :
    adjointAction (phase (Fin 4 × Index) u) (actualUpper V X)=
      actualUpper V ((scalar u:M)*X*(1:M)ᴴ) := by
  rw [actual_upper_phase]
  change _=actualUpper V (((u:ℂ) • (1:M))*X*(1:M)ᴴ)
  simp only [Matrix.smul_mul,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  exact (map_smul (upperMap V) _ _).symm

theorem realized (V : U4) (u : unitary ℂ) :
    let W := phase (Fin 4 × Index) u
    IsMatrixUnitary W ∧ retains V W ∧ stationary V W ∧ acts V W u := by
  refine ⟨phase_unitary u,?_,?_,actual_upper_phase V u,actual_lower_phase V u⟩
  · intro X hX
    refine ⟨(u:ℂ) • X,(hull V).smul_mem _ (RetainedTernaryHull.activeSpace_inside_hull V hX),?_⟩
    rw [actual_upper_phase]
    exact map_smul (upperMap V) _ _
  · intro B _
    apply (upper_commutation_from_action V _ (phase_unitary u) (scalar u) 1 (upper_scalar V u) B).mpr
    rw [scalar_action]
    exact (Commute.one_left B).smul_left _

end
end ParticleEnumeration.FullSectorClosedSymmetry

namespace ParticleEnumeration.FullSectorCommonHistory
open BoundaryV2 ChallengeIV FullSectorClosedSymmetry ActualLinkedRecordPhase
open RetainedClosedExtension ActualAmplitudeHistoryMatch ActualHistorySymmetryMatch ActualHistoryCommonLift
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000

def Matched {σ : Type*} [Fintype σ] [DecidableEq σ] (V Vnext : U4)
    (F : Fin 4 → Matrix.unitaryGroup RecordIndex ℂ) (S : Matrix.unitaryGroup RecordIndex ℂ)
    (u : unitary ℂ) (mu : Fin 4) (x : σ → EventPoint) : Prop :=
  let A := ActualHistoryCommonLift.ambient (σ:=σ) F S
  let I := incoming (σ:=σ) Vnext F S
  (A*PartV3ClosedEntanglement.column Vnext=PartV3ClosedEntanglement.column Vnext*I) ∧
    Commute I (incomingFilter Vnext mu x) ∧
    Commute A (PartV3ClosedEntanglement.complete Vnext (incomingFilter (κ:=RecordIndex) Vnext mu x)) ∧
    Commute (PartVCarrierDilationMatch.control (fun v => (receiving (σ:=σ) F S v:Operator (σ × RecordIndex))))
      (selectedFilter (κ:=RecordIndex) mu x) ∧
    ∀ (p : Operator (Fin 4)) (H : Operator σ) (X : M),
      adjointAction A (phiPlus V F p H X)=phiPlus V F p H ((u:ℂ) • X) ∧
      adjointAction I (phiMinus Vnext V F p H X)=phiMinus Vnext V F p H ((u:ℂ) • X)

theorem matched {σ : Type*} [Fintype σ] [DecidableEq σ] (V Vnext : U4)
    (F : Fin 4 → Matrix.unitaryGroup RecordIndex ℂ) (S : Matrix.unitaryGroup RecordIndex ℂ)
    (u : unitary ℂ) (mu : Fin 4) (x : σ → EventPoint) (h : acts V S u) :
    Matched V Vnext F S u mu x := by
  refine ⟨(both_inclusions (σ:=σ) Vnext F S).1,incoming_event_commutes (σ:=σ) Vnext F S mu x,
    (ambient_event_commutes (σ:=σ) Vnext F S mu x).1,control_event_commutes (σ:=σ) F S mu x,?_⟩
  intro p H X
  exact both_amplitude_descriptions (σ:=σ) Vnext V F S (fun Y => (u:ℂ) • Y)
    (fun Y => (h.1 Y).trans (map_smul (upperMap V) (u:ℂ) Y).symm) p H X

end
end ParticleEnumeration.FullSectorCommonHistory
