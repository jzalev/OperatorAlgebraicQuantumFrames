module
public import ParentDerivedProductContrast
public import CarrierTypesLow
@[expose] public section
/-! Exact domain of the scalar quadratic response. The three tests
are polynomial equations on faces of the very same parent. -/
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts CarrierTypes
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 14000


def scalarTest (X : M) : Prop :=
  X.trace = 0 ∨ X + Xᴴ = (X.trace / 2) • (1:M)

theorem real_trace (V : U4) (a b : Fin 4) (hab : a ≠ b) :
    (plaquette V a b)ᴴ.trace = (plaquette V a b).trace := by
  obtain ⟨J,K,hjs,hks,_,_,_,_,hw⟩ := face_factorization V a b hab
  rw [hw,Matrix.conjTranspose_mul,hjs,hks,Matrix.trace_mul_comm]

theorem one_test (V : U4) (a b : Fin 4) (hab : a ≠ b) :
    Scalar (sampleLeftGram (defect V a b)) ↔ scalarTest (plaquette V a b) := by
  have ht := real_trace V a b hab
  rw [gram_formula,ht,sub_sub,← smul_add]
  let X := plaquette V a b
  have hX : Xᴴ.trace=X.trace := ht
  change Scalar ((8:ℂ) • (1:M) - X.trace • (X+Xᴴ)) ↔ scalarTest X
  constructor
  · rintro ⟨z,hz⟩
    by_cases h : X.trace = 0
    · exact Or.inl h
    right
    have he : X.trace • (X + Xᴴ) = (8-z) • (1:M) := by
      rw [sub_smul]
      rw [← hz,sub_sub_cancel]
    have hw := congrArg Matrix.trace he
    rw [Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_add,hX,
      show (1:M).trace = 4 by norm_num [Matrix.trace_one,Index,WindowIndex],
      smul_eq_mul,smul_eq_mul] at hw
    apply smul_right_injective _ h
    dsimp only
    rw [he,smul_smul]
    rw [show 8 - z = X.trace * (X.trace / 2) by linear_combination -hw / 4]
  · rintro (h|h)
    · exact ⟨8,by rw [h,zero_smul,sub_zero]⟩
    · exact ⟨8-X.trace*(X.trace/2),by rw [h,smul_smul,sub_smul]⟩

theorem primary_iff (V : U4) :
    (∀ p : Face, Scalar (faceLeftGram V p)) ↔
      ∀ i : Fin 4, i ≠ 0 → scalarTest (plaquette V 0 i) := by
  constructor
  · intro h i hi
    have hh := h ⟨(0,i),Fin.pos_of_ne_zero hi⟩
    rw [actual_face_leftGram] at hh
    exact (one_test _ _ _ (Ne.symm hi)).mp hh
  · intro h p
    have hi : pauliProductLabel p.val.1 p.val.2 ≠ 0 :=
      fun he => (ne_of_lt p.property) ((receiving_label_temporal _ _).mp he).symm
    rw [actual_face_leftGram,translate_scalar,one_test V _ _ (Ne.symm hi)]
    exact h _ hi

theorem shape_iff (V : U4) : Shape V 1 1 4 ↔
    ∀ i : Fin 4, i ≠ 0 → scalarTest (plaquette V 0 i) := by
  rw [← primary_iff]
  refine ⟨fun h => gram h,?_⟩
  intro hg
  have hc (X : M) (hx : X ∈ carrier V) : ∃ z : ℂ, X=z • (1:M) := by
    change Generated V X at hx
    induction hx with
    | unit => exact ⟨1,by simp⟩
    | gram p => exact hg p
    | add _ _ hi hj =>
      obtain ⟨z,rfl⟩ := hi
      obtain ⟨w,rfl⟩ := hj
      exact ⟨z+w,by rw [add_smul]⟩
    | smul z _ hi =>
      obtain ⟨w,rfl⟩ := hi
      exact ⟨z*w,by rw [smul_smul]⟩
    | mul _ _ hi hj =>
      obtain ⟨z,rfl⟩ := hi
      obtain ⟨w,rfl⟩ := hj
      exact ⟨z*w,by rw [Matrix.smul_mul,one_mul,smul_smul]⟩
    | adj _ hi =>
      obtain ⟨z,rfl⟩ := hi
      exact ⟨star z,by simp⟩
    | transport p _ hi =>
      obtain ⟨z,rfl⟩ := hi
      exact ⟨z,by rw [adjointAction,Matrix.mul_smul,Matrix.smul_mul,mul_one,(w_unitary V p).2]⟩
    | reverse p _ hi =>
      obtain ⟨z,rfl⟩ := hi
      exact ⟨z,by rw [adjointAction,Matrix.mul_smul,Matrix.smul_mul,mul_one,
        Matrix.conjTranspose_conjTranspose,(w_unitary V p).1]⟩
  obtain ⟨hp,hs⟩  := CarrierTypesLow.scalar_min (V:=V) (P:=1) (one_mem _)
      Matrix.conjTranspose_one (mul_one _) one_ne_zero (by
        intro X hX
        obtain ⟨z,hz⟩ := hc X hX
        exact ⟨z,by rw [one_mul,hz],by rw [mul_one,hz]⟩)
  exact CarrierTypesLow.single hp rfl hs

theorem response {V : U4} (h : Shape V 1 1 4) (p : Face) :
    faceLeftGram V p = (8 - (W V p).trace^2/2) • (1:M) := by
  have ht := real_trace V p.val.1 p.val.2 (ne_of_lt p.property)
  have hs := gram h p
  rw [actual_face_leftGram] at hs
  rw [actual_face_leftGram,gram_formula,ht,sub_sub,← smul_add,W]
  rcases (one_test V _ _ (ne_of_lt p.property)).mp hs with he|he
  · rw [he,zero_smul,sub_zero];norm_num
  · rw [he,smul_smul,← sub_smul,pow_two,mul_div_assoc]





end
end ParentDerivedScalar

