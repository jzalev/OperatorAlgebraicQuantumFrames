module
public import CommonParentOuterProducts
public import FullDefectRecord
public import RestrictBimodule
public import ParentDerivedQuadratic
public import ProperWitness
@[expose] public section

/-! Check the dilation-to-defect connection without identifying two different
observables by definition.  The input is the existing single-parent model.
The explicit parent below tests a universal restriction claim; it is not
input to a particle enumeration or a proposed physical mass. -/
namespace DilationDefectConnection
open ChallengeIV BoundaryV2 ActualJointSpectrum MarkedSignatures
open RotatedRecordBaskets CommonParentOuterProducts RestrictBimodule
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option maxRecDepth 14000

theorem action_ext {S T : EndM} (h : ∀ X : M, act S X = act T X) : S = T := by
  ext ⟨i,j⟩ p
  rw [← act_matrix_unit_entry S p i j, ← act_matrix_unit_entry T p i j, h]



theorem split_membership {V : U4} (s : Split V) (X : M) :
    X ∈ hull V ↔ act s.D X = X := by
  have ha : act s.D X = s.P*X*s.Q+s.Q*X*s.P := by
    apply rowVec.injective
    exact s.action X
  rw [ha]
  exact (s.cross X).trans eq_comm



/-- Exact test for whether an operator-space map preserves the actual
proper defect bimodule. No invariance is supplied as an assumption. -/
theorem restriction_iff {V : U4} (s : Split V) (S : EndM) :
    (∀ X ∈ hull V, act S X ∈ hull V) ↔ S*s.D = s.D*S*s.D := by
  constructor
  · intro h
    apply action_ext
    intro X
    have hx : act s.D X ∈ hull V := by
      rw [split_membership, ← act_composition, s.idem]
    have hy := (split_membership s _).mp (h _ hx)
    simpa only [act_composition] using hy.symm
  · intro h X hx
    apply (split_membership s _).mpr
    have he := congrArg (fun A : EndM => act A X) h
    simpa only [act_composition, (split_membership s X).mp hx] using he.symm



theorem closed_reconstruction (V : U4) (X : M) :
    coordinates (star V)
      (∑ a : Fin 4, ∑ b : Fin 4,
        (WindowPauliDilation.closed V * Matrix.single (0:Fin 4) (0:Fin 4) X *
          (WindowPauliDilation.closed V)ᴴ : WindowPauliDilation.Block) a b) = X := by
  simp_rw [WindowPauliDilation.full_record]
  have he : (∑ a : Fin 4, ∑ b : Fin 4,
      WindowPauliDilation.effect V a * X * (WindowPauliDilation.effect V b)ᴴ) =
      coordinates V X := by
    simp only [WindowPauliDilation.effect,Matrix.conjTranspose_mul,pauliLine_selfadjoint,
      Matrix.mul_assoc,← Matrix.mul_sum,pauliLine_sum,Matrix.mul_one,
      ← Matrix.sum_mul,Matrix.one_mul,coordinates,adjointAction]
  rw [he]
  change adjointAction (V:M)ᴴ (adjointAction (V:M) X) = X
  rw [adjointAction_comp, (unitary_eqs V).1]
  simp [adjointAction]



theorem closed_faithful (V : U4) (X Y : M)
    (h : ∀ a b : Fin 4,
      (WindowPauliDilation.closed V * Matrix.single (0:Fin 4) (0:Fin 4) X *
        (WindowPauliDilation.closed V)ᴴ : WindowPauliDilation.Block) a b =
      (WindowPauliDilation.closed V * Matrix.single (0:Fin 4) (0:Fin 4) Y *
        (WindowPauliDilation.closed V)ᴴ : WindowPauliDilation.Block) a b) : X = Y := by
  have hs : (∑ a : Fin 4, ∑ b : Fin 4,
      (WindowPauliDilation.closed V * Matrix.single (0:Fin 4) (0:Fin 4) X *
        (WindowPauliDilation.closed V)ᴴ : WindowPauliDilation.Block) a b) =
      ∑ a : Fin 4, ∑ b : Fin 4,
      (WindowPauliDilation.closed V * Matrix.single (0:Fin 4) (0:Fin 4) Y *
        (WindowPauliDilation.closed V)ᴴ : WindowPauliDilation.Block) a b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => h a b
  have he := congrArg (coordinates (star V)) hs
  simpa only [closed_reconstruction] using he

/- The already-verified canonical proper parent has a right-Pauli
involution as its nontrivial face.  Its defect space is the odd part of
that involution, not the full matrix space. -/
theorem proper_faces (a b : Fin 4) :
    plaquette properParent a b = 1 ∨ plaquette properParent a b = reflect := by
  rw [from_zero, refl_base]
  split_ifs
  · exact Or.inr (refl_invariant _)
  · exact Or.inl (unit_invariant _)

theorem proper_hull : hull properParent = oddPart reflect := by
  apply le_antisymm
  · exact contained_odd properParent reflect reflect_props.1 reflect_props.2.1 proper_faces
  · intro X hx
    have hd : act (defect properParent 0 1) X ∈ hull properParent :=
      defectSeed_le_completeDefectBimodule _ (Submodule.subset_span ⟨(0,1),X,rfl⟩)
    rw [defect_apply, refl_base, ite_eq_left (by decide), adjointAction,
      reflect_props.1] at hd
    have ho : reflect*X = -(X*reflect) := hx
    have he : (-(1:ℂ)/2) • (reflect*X*reflect-X) = X := by
      rw [ho, Matrix.neg_mul, Matrix.mul_assoc, reflect_props.2.1, mul_one]
      module
    rw [← he]
    exact (hull properParent).smul_mem _ hd



def oddSample : M := twoSided (1 : Operator (Fin 2)) (pauli 1)

theorem odd_sample : oddSample ∈ hull properParent := by
  rw [proper_hull]
  change reflect*oddSample = -(oddSample*reflect)
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [reflect,blocks,oddSample,twoSided,pauli,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.kroneckerMap_apply,
      Matrix.transpose_apply,Matrix.one_apply]



theorem proper_face_observable : faceObservable properParent 0 1 = pauliLine 3 := by
  rw [faceObservable,refl_base,ite_eq_left (by decide)]
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [adjointAction,reflect,blocks,pauliLine,rawOuter,vec,pauli,
      Matrix.vecMulVec_apply,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]



theorem response_line (a b : Fin 4) :
    RotatedRecordBaskets.response (pauliLine a) b = if b=a then 1 else 0 := by
  rw [RotatedRecordBaskets.response,pauliLine_product]
  split_ifs <;> simp [trace_line]

theorem actual_singleton_class :
    basket properParent (faceObservable properParent 0 1) 1 = ball properParent 3 := by
  rw [proper_face_observable]
  unfold basket
  simp_rw [response_line]
  rw [Finset.sum_eq_single 3]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

theorem selected_odd_sample :
    ball properParent 3 * oddSample * ball properParent 3 = -ball properParent 3 := by
  let P : M := fun i j => if i.1=0 ∧ j.1=0 then
    (if i.2=j.2 then (1/2:ℂ) else -(1/2:ℂ)) else 0
  have hb : ball properParent 3 = P := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [P,ball,coordinates,adjointAction,properParent,parent,blocks,flipB,
        pauli,pauliLine,rawOuter,vec,Matrix.vecMulVec_apply,
        Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
  rw [hb]
  ext ⟨i,j⟩ ⟨k,l⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,Matrix.neg_apply]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [P,oddSample,twoSided,pauli,
      Matrix.kroneckerMap_apply,Matrix.transpose_apply,Matrix.one_apply]



theorem odd_trace_zero (X : M) (hx : X ∈ hull properParent) : X.trace = 0 := by
  rw [proper_hull] at hx
  have ho : reflect*X = -(X*reflect) := hx
  have he : reflect*X*reflect = -X := by
    rw [ho,Matrix.neg_mul,Matrix.mul_assoc,reflect_props.2.1,mul_one]
  have ht := trace_adjointAction
    (show reflectᴴ*reflect=1 by rw [reflect_props.1,reflect_props.2.1]) (X:=X)
  rw [adjointAction,reflect_props.1,he,Matrix.trace_neg] at ht
  linear_combination -ht / 2

/-- The proposed universal invariance is FALSE in the current model,
even for an actual nonzero proper parent and an actual face class. -/
theorem actual_class_does_not_preserve :
    ¬ (∀ X ∈ hull properParent,
      basket properParent (faceObservable properParent 0 1) 1 * X *
        basket properParent (faceObservable properParent 0 1) 1 ∈ hull properParent) := by
  intro h
  have ht := odd_trace_zero _ (h _ odd_sample)
  rw [actual_singleton_class,selected_odd_sample,Matrix.trace_neg,ball_trace] at ht
  norm_num at ht






end
end DilationDefectConnection
