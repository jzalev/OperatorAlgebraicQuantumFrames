module
public import DilationDefectConnection
public import ParentDerivedGeneral
@[expose] public section

/-! The actual image under the full closed dilation.  The blocks are
coupled by reconstruction and actual defect membership.  No class
invariance or equality with quadratic spectral projectors is assumed. -/
namespace DilationDefectImage
open ChallengeIV BoundaryV2 ActualJointSpectrum MarkedSignatures
open RotatedRecordBaskets CommonParentOuterProducts DilationDefectConnection
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 12000

abbrev Block := ClosedBimoduleRecord.Record

def full (V : U4) (X : M) : Block := ClosedBimoduleRecord.record (coordinates V X)

theorem full_block (V : U4) (X : M) (a b : Fin 4) :
    full V X a b =
      (WindowPauliDilation.closed V * Matrix.single (0:Fin 4) (0:Fin 4) X *
        (WindowPauliDilation.closed V)ᴴ : WindowPauliDilation.Block) a b := by
  rw [WindowPauliDilation.full_record]
  simp only [full,ClosedBimoduleRecord.record,WindowPauliDilation.effect,
    coordinates,adjointAction,Matrix.conjTranspose_mul,pauliLine_selfadjoint,
    Matrix.mul_assoc]

theorem full_sum (V : U4) (X : M) :
    (∑ a : Fin 4, ∑ b : Fin 4, full V X a b) = coordinates V X :=
  ClosedBimoduleRecord.recover _

theorem inverse_coordinates (V : U4) (X : M) :
    coordinates (star V) (coordinates V X) = X := by
  change adjointAction (V:M)ᴴ (adjointAction (V:M) X) = X
  rw [adjointAction_comp,(unitary_eqs V).1]
  simp [adjointAction]

theorem forward_coordinates (V : U4) (X : M) :
    coordinates V (coordinates (star V) X) = X := by
  change adjointAction (V:M) (adjointAction (V:M)ᴴ X) = X
  rw [adjointAction_comp,(unitary_eqs V).2]
  simp [adjointAction]

/-- Exact range characterization, for every parent and every block array.
The second condition checks the actual defect, not the full matrix space. -/
theorem actual_image (V : U4) (R : Block) :
    (∃ X ∈ hull V, R = full V X) ↔
      (∀ a b : Fin 4, R a b =
        pauliLine a * (∑ c : Fin 4, ∑ d : Fin 4, R c d) * pauliLine b) ∧
      coordinates (star V) (∑ c : Fin 4, ∑ d : Fin 4, R c d) ∈ hull V := by
  constructor
  · rintro ⟨X,hX,rfl⟩
    rw [full_sum,inverse_coordinates]
    exact ⟨fun _ _ => rfl,hX⟩
  · rintro ⟨hR,hE⟩
    refine ⟨_,hE,?_⟩
    funext a b
    change R a b = pauliLine a * coordinates V
      (coordinates (star V) (∑ c : Fin 4, ∑ d : Fin 4, R c d)) * pauliLine b
    rw [forward_coordinates]
    exact hR a b

theorem full_ternary (V : U4) (X Y Z : M) :
    full V X * ClosedBimoduleRecord.recordStar (full V Y) * full V Z =
      full V (X*Yᴴ*Z) := by
  unfold full
  rw [ClosedBimoduleRecord.ternary,coordinate_mul,coordinate_mul,coordinate_star]

theorem actual_ternary (V : U4) (X Y Z : M)
    (hX : X ∈ hull V) (hY : Y ∈ hull V) (hZ : Z ∈ hull V) :
    ∃ T ∈ hull V,
      full V X * ClosedBimoduleRecord.recordStar (full V Y) * full V Z = full V T := by
  exact ⟨X*Yᴴ*Z,completeDefectBimodule_closed _ hX hY hZ,full_ternary V X Y Z⟩

theorem full_bimodule (V : U4) (A B X : M) :
    full V (A*X*Bᴴ) =
      full V A * full V X * ClosedBimoduleRecord.recordStar (full V B) := by
  unfold full
  rw [coordinate_mul,coordinate_mul,coordinate_star,ClosedBimoduleRecord.bimodule]

/-- The actual derived multipliers act on the actual represented space.
Membership in the derived multiplier algebras is the domain, not a new
invariance assumption for an independently chosen class projector. -/
theorem actual_multiplier_image (V : U4) (A B X : M)
    (hA : A ∈ leftAlgebraSpace (hull V))
    (hB : B ∈ rightAlgebraSpace (hull V)) (hX : X ∈ hull V) :
    ∃ T ∈ hull V, full V A * full V X *
      ClosedBimoduleRecord.recordStar (full V B) = full V T := by
  refine ⟨A*X*Bᴴ,?_,(full_bimodule V A B X).symm⟩
  exact completeDefect_bimodule_relation (allDefects V) hA hX
    (rightAlgebraSpace_star_closed _ hB)

theorem full_sub (V : U4) (X Y : M) : full V (X-Y) = full V X-full V Y := by
  funext a b
  simp [full,ClosedBimoduleRecord.record,coordinates,adjointAction,
    Matrix.mul_sub,Matrix.sub_mul]

/-- Same-parent plaquette transitions are retained with all source and
target blocks. The adjoint is on the complete block matrix. -/
theorem actual_face_action (V : U4) (p : Face) (X : M) :
    full V (act (defect V p.val.1 p.val.2) X) =
      full V (plaquette V p.val.1 p.val.2) * full V X *
        ClosedBimoduleRecord.recordStar (full V (plaquette V p.val.1 p.val.2)) -
      full V X := by
  rw [defect_apply,adjointAction,full_sub,full_bimodule]

theorem actual_face_blocks (V : U4) (p : Face) (X : M) (a b : Fin 4) :
    full V (act (defect V p.val.1 p.val.2) X) a b =
      (∑ c : Fin 4, ∑ d : Fin 4,
        (full V (plaquette V p.val.1 p.val.2) a c * full V X c d) *
          (full V (plaquette V p.val.1 p.val.2) b d)ᴴ) - full V X a b := by
  rw [actual_face_action]
  simp only [Matrix.sub_apply,Matrix.mul_apply,Finset.sum_mul,
    ClosedBimoduleRecord.recordStar]
  rw [Finset.sum_comm]

theorem actual_face_membership (V : U4) (p : Face) (X : M) :
    act (defect V p.val.1 p.val.2) X ∈ hull V :=
  defectSeed_le_completeDefectBimodule _ (Submodule.subset_span ⟨p.val,X,rfl⟩)

theorem actual_face_image (V : U4) (p : Face) (X : M) :
    ∃ T ∈ hull V,
      full V (plaquette V p.val.1 p.val.2) * full V X *
        ClosedBimoduleRecord.recordStar (full V (plaquette V p.val.1 p.val.2)) -
      full V X = full V T :=
  ⟨_,actual_face_membership V p X,(actual_face_action V p X).symm⟩

theorem proper_not_full : hull properParent ≠ ⊤ := by
  intro h
  have ht := odd_trace_zero (1:M) (by rw [h]; exact Submodule.mem_top)
  norm_num [Matrix.trace_one,Index,WindowIndex] at ht

theorem actual_class_not_zero_or_one :
    basket properParent (faceObservable properParent 0 1) 1 ≠ 0 ∧
    basket properParent (faceObservable properParent 0 1) 1 ≠ 1 := by
  rw [actual_singleton_class]
  refine ⟨ball_ne_zero _ _,?_⟩
  intro h
  have ht := ball_trace properParent 3
  rw [h] at ht
  norm_num [Matrix.trace_one,Index,WindowIndex] at ht

/-- This single actual class is not any quadratic face spectral projector
of this same actual parent.  The two definitions cannot be interchanged. -/
theorem different_from_quadratic (p : Face) (x : ℝ) :
    basket properParent (faceObservable properParent 0 1) 1 ≠
      hermitianSpectralProjector (faceLeftGram_positive properParent p).isHermitian x := by
  rcases ParentDerivedGeneral.proper_projector properParent proper_not_full p x with h|h
  · rw [h]
    exact actual_class_not_zero_or_one.1
  · rw [h]
    exact actual_class_not_zero_or_one.2










end
end DilationDefectImage
