module
public import ParentDerivedQuadratic
public import ParentDerivedDichotomy
@[expose] public section

/-!
For the single-parent algebra of IV.2(i), test generation on the original
four-dimensional window. The ternary defect hull and the carrier algebra
below are distinct. No auxiliary observable is supplied as input.
-/
namespace ParentDerivedFullCarrier
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 160000
set_option maxRecDepth 10000

def W (V : U4) (p : Face) : M := plaquette V p.val.1 p.val.2

/-- The least unital complex star algebra containing the actual six G and
closed under the adjoint actions of the six W in both orientations. -/
inductive Generated (V : U4) : M → Prop
  | unit : Generated V 1
  | gram (p : Face) : Generated V (faceLeftGram V p)
  | add {X Y : M} : Generated V X → Generated V Y → Generated V (X+Y)
  | smul (z : ℂ) {X : M} : Generated V X → Generated V (z • X)
  | mul {X Y : M} : Generated V X → Generated V Y → Generated V (X*Y)
  | adj {X : M} : Generated V X → Generated V Xᴴ
  | transport (p : Face) {X : M} : Generated V X → Generated V (adjointAction (W V p) X)
  | reverse (p : Face) {X : M} : Generated V X → Generated V (adjointAction (W V p)ᴴ X)

def carrier (V : U4) : StarSubalgebra ℂ M where
  carrier := {X | Generated V X}
  mul_mem' := Generated.mul
  add_mem' := Generated.add
  algebraMap_mem' z := by rw [Algebra.algebraMap_eq_smul_one]; exact Generated.smul _ Generated.unit
  zero_mem' := by simpa using Generated.smul (V:=V) 0 Generated.unit
  one_mem' := Generated.unit
  star_mem' := Generated.adj

theorem w_unitary (V : U4) (p : Face) : IsMatrixUnitary (W V p) :=
  plaquette_unitary V _ _

theorem w_mem (V : U4) (p : Face) : barredUnitary (W V p) ∈ actualSectorAlgebra V :=
  StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p,rfl⟩)

theorem w_reverse_mem (V : U4) (p : Face) : barredUnitary (W V p)ᴴ ∈ actualSectorAlgebra V := by
  rw [← barredUnitary_adjoint]
  change star (barredUnitary (W V p)) ∈ actualSectorAlgebra V
  exact (actualSectorAlgebra V).star_mem' (w_mem V p)

def Both (V : U4) (X : M) : Prop :=
  twoSided X 1 ∈ actualSectorAlgebra V ∧ twoSided 1 X ∈ actualSectorAlgebra V

theorem transport_both {V : U4} {U X : M} (hu : IsMatrixUnitary U)
    (hm : barredUnitary U ∈ actualSectorAlgebra V) (hx : Both V X) :
    Both V (adjointAction U X) := by
  have hs : barredUnitary Uᴴ ∈ actualSectorAlgebra V := by
    rw [← barredUnitary_adjoint]
    change star (barredUnitary U) ∈ actualSectorAlgebra V
    exact (actualSectorAlgebra V).star_mem' hm
  have sub (A B : M) (ha : twoSided A B ∈ actualSectorAlgebra V) :
      twoSided (adjointAction U A) (adjointAction U B) ∈ actualSectorAlgebra V := by
    have h : barredUnitary U * twoSided A B * barredUnitary Uᴴ ∈ actualSectorAlgebra V :=
      mul_mem (mul_mem hm ha) hs
    simpa only [barredUnitary,twoSided_mul,Matrix.conjTranspose_conjTranspose,
      adjointAction,Matrix.mul_assoc] using h
  have hi : adjointAction U 1 = 1 := by rw [adjointAction,mul_one,hu.2]
  exact ⟨by simpa only [hi] using sub X 1 hx.1,by simpa only [hi] using sub 1 X hx.2⟩

theorem both {V : U4} {X : M} (hx : Generated V X) : Both V X := by
  induction hx with
  | unit =>
    have h : twoSided (1:M) (1:M) = 1 := by simp [twoSided]
    exact ⟨by rw [h]; exact one_mem _,by rw [h]; exact one_mem _⟩
  | gram p =>
    unfold Both
    rw [← quadratic_eq_actual]
    exact ⟨StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inl ⟨p,rfl⟩)),
      StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inr ⟨p,rfl⟩))⟩
  | add _ _ ih ik =>
    exact ⟨by simpa [twoSided,Matrix.add_kronecker] using add_mem ih.1 ik.1,
      by simpa [twoSided,Matrix.transpose_add,Matrix.kronecker_add] using add_mem ih.2 ik.2⟩
  | smul z _ ih =>
    exact ⟨by simpa [twoSided,Matrix.smul_kronecker] using
             (show _ ∈ actualSectorAlgebra _ from (actualSectorAlgebra _).smul_mem ih.1 z),
      by simpa [twoSided,Matrix.transpose_smul,Matrix.kronecker_smul] using
             (show _ ∈ actualSectorAlgebra _ from (actualSectorAlgebra _).smul_mem ih.2 z)⟩
  | mul _ _ ih ik =>
    exact ⟨by simpa [twoSided_mul] using mul_mem ih.1 ik.1,
      by simpa [twoSided_mul] using mul_mem ik.2 ih.2⟩
  | adj _ ih =>
    exact ⟨by simpa [Matrix.star_eq_conjTranspose,twoSided_adjoint] using star_mem ih.1,
      by simpa [Matrix.star_eq_conjTranspose,twoSided_adjoint] using star_mem ih.2⟩
  | transport p _ ih => exact transport_both (w_unitary V p) (w_mem V p) ih
  | reverse p _ ih =>
    exact transport_both (isMatrixUnitary_adjoint (w_unitary V p)) (w_reverse_mem V p) ih

def Preserves (V : U4) (S : EndM) : Prop :=
  ∀ X : M, Generated V X → Generated V (act S X)

private theorem act_add (S T : EndM) (X : M) : act (S+T) X = act S X + act T X := by
  ext i j
  exact congrFun (Matrix.add_mulVec S T (vec X)) (i,j)

private theorem act_scalar (z : ℂ) (X : M) : act (z • (1:EndM)) X = z • X := by
  ext i j
  simp [act,vec,Matrix.smul_mulVec]

theorem stable (V : U4) (S : EndM) (h : S ∈ actualSectorAlgebra V) :
    Preserves V S ∧ Preserves V Sᴴ := by
  rw [← quadratic_eq_actual] at h
  unfold quadraticAlgebra at h
  induction h using StarAlgebra.adjoin_induction with
  | mem T hT =>
    rcases hT with (⟨p,rfl⟩ | ⟨p,rfl⟩) | ⟨p,rfl⟩
    · have hs : (faceLeftGram V p)ᴴ = faceLeftGram V p := (faceLeftGram_positive V p).isHermitian
      rw [twoSided_adjoint,hs,Matrix.conjTranspose_one]
      rw [and_self]
      intro X hx
      rw [act_twoSided,mul_one]
      exact Generated.mul (.gram p) hx
    · have hs : (faceLeftGram V p)ᴴ = faceLeftGram V p := (faceLeftGram_positive V p).isHermitian
      rw [twoSided_adjoint,hs,Matrix.conjTranspose_one]
      rw [and_self]
      intro X hx
      rw [act_twoSided,one_mul]
      exact Generated.mul hx (.gram p)
    · rw [barredUnitary_adjoint]
      constructor
      · intro X hx; rw [barredUnitary_apply]; exact Generated.transport p hx
      · intro X hx; rw [barredUnitary_apply]; exact Generated.reverse p hx
  | algebraMap z =>
    rw [Algebra.algebraMap_eq_smul_one,Matrix.conjTranspose_smul,Matrix.conjTranspose_one]
    constructor <;> intro X hx <;> rw [act_scalar] <;> exact Generated.smul _ hx
  | add S T _ _ hs ht =>
    rw [Matrix.conjTranspose_add]
    exact ⟨fun X hx => by rw [act_add]; exact .add (hs.1 X hx) (ht.1 X hx),
      fun X hx => by rw [act_add]; exact .add (hs.2 X hx) (ht.2 X hx)⟩
  | mul S T _ _ hs ht =>
    rw [Matrix.conjTranspose_mul]
    exact ⟨fun X hx => by rw [act_composition]; exact hs.1 _ (ht.1 X hx),
      fun X hx => by rw [act_composition]; exact ht.2 _ (hs.2 X hx)⟩
  | star S _ hs =>
    rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_conjTranspose]
    exact hs.symm

theorem carrier_at_identity (V : U4) (X : M) :
    X ∈ carrier V ↔ ∃ S ∈ actualSectorAlgebra V, act S 1 = X := by
  constructor
  · intro hx
    exact ⟨twoSided X 1,(both (V:=V) (X:=X) hx).1,by rw [act_twoSided,mul_one,mul_one]⟩
  · rintro ⟨S,hs,rfl⟩
    exact (stable V S hs).1 1 .unit

theorem carrier_actions (V : U4) (X : M) :
    X ∈ carrier V ↔ Both V X := by
  constructor
  · exact fun h => both h
  · exact fun h => (carrier_at_identity V X).mpr
      ⟨twoSided X 1,h.1,by rw [act_twoSided,mul_one,mul_one]⟩

theorem carrier_full_iff (V : U4) : carrier V = ⊤ ↔ actualSectorAlgebra V = ⊤ := by
  constructor
  · intro hc
    apply top_unique
    intro S _
    have unit (a b : Index × Index) : T a b ∈ actualSectorAlgebra V := by
      obtain ⟨a,d⟩ := a
      obtain ⟨i,j⟩ := b
      rw [T_twoSided]
      have hl := ((carrier_actions V (E a i)).mp (by rw [hc]; exact Set.mem_univ _)).1
      have hr := ((carrier_actions V (E j d)).mp (by rw [hc]; exact Set.mem_univ _)).2
      simpa [twoSided_mul] using mul_mem hl hr
    rw [Matrix.matrix_eq_sum_single S]
    apply sum_mem
    intro a _
    apply sum_mem
    intro b _
    have h : S a b • T a b ∈ actualSectorAlgebra V :=
      (actualSectorAlgebra V).smul_mem (unit a b) _
    simpa [T,Matrix.smul_single] using h
  · intro hb
    apply top_unique
    intro X _
    apply (carrier_actions V X).mpr
    rw [Both,hb]
    exact ⟨Set.mem_univ _,Set.mem_univ _⟩




end
end ParentDerivedFullCarrier

