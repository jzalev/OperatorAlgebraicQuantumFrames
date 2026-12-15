module
public import SmallFaces
public import MultiplicityProfile
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

/-- The (-1) eigenspace of conjugation by a self-adjoint involution. -/
def oddPart (R : M) : Submodule ℂ M where
  carrier := {X | R * X = -(X * R)}
  add_mem' := by
    intro X Y h k
    change R * X = -(X * R) at h
    change R * Y = -(Y * R) at k
    change R * (X+Y) = -((X+Y)*R)
    rw [Matrix.mul_add,Matrix.add_mul,h,k,neg_add]
  zero_mem' := by change R * 0 = -(0 * R); simp
  smul_mem' := by
    intro a X h
    change R * X = -(X * R) at h
    change R * (a • X) = -((a • X)*R)
    rw [Matrix.mul_smul,Matrix.smul_mul,h,smul_neg]

theorem odd_closed (R : M) (hs : Rᴴ = R) : IsTernaryClosed (oddPart R) := by
  intro X Y Z hx hy hz
  change R*X = -(X*R) at hx
  change R*Y = -(Y*R) at hy
  change R*Z = -(Z*R) at hz
  have hh := congrArg Matrix.conjTranspose hy
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,hs] at hh
  have hyy : R * Yᴴ = -(Yᴴ * R) := by rw [hh,neg_neg]
  change R*(X*Yᴴ*Z) = -(X*Yᴴ*Z*R)
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hx,Matrix.neg_mul,Matrix.mul_assoc X R,hyy,
    Matrix.mul_neg,neg_neg,Matrix.mul_assoc X,Matrix.mul_assoc Yᴴ,hz,
    Matrix.mul_neg,Matrix.mul_neg]
  simp only [Matrix.mul_assoc]

theorem contained_odd (V : U4) (R : M) (hs : Rᴴ = R) (hr : R * R = 1)
    (h : ∀ a b, plaquette V a b = 1 ∨ plaquette V a b = R) :
    hull V ≤ oddPart R := by
  apply ternaryHull_minimal _ _ _ (odd_closed R hs)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b⟩,X,rfl⟩
  change act (defect V a b) X ∈ oddPart R
  rw [defect_apply]
  rcases h a b with he | he
  · simp [he,adjointAction]
  · rw [he,adjointAction,hs]
    change R * (R*X*R-X) = -((R*X*R-X)*R)
    rw [Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hr,
      Matrix.one_mul,Matrix.mul_assoc (R*X),hr,Matrix.mul_one,neg_sub]

def reflect : M := blocks 1 (-1)
theorem reflect_props : reflectᴴ = reflect ∧ reflect*reflect = 1 ∧ ¬ Scalar reflect := by
  refine ⟨by simp [reflect,blocks_star],by simp [reflect,blocks_mul,blocks_one],?_⟩
  rintro ⟨z,hz⟩
  have h1 := congrArg (fun A : M => A (0,0) (0,0)) hz
  have h2 := congrArg (fun A : M => A (0,1) (0,1)) hz
  norm_num [reflect,blocks] at h1 h2
  rw [← h1] at h2
  norm_num at h2

theorem refl_invariant (a : Fin 4) : adjointAction (windowBranch a) reflect = reflect := by
  have h : pauli a * (pauli a)ᴴ = 1 := by
    rw [pauli_selfadjoint]
    fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
  simp [adjointAction,blocks_branch,reflect,blocks_mul,blocks_star,h]

theorem unit_invariant (a : Fin 4) : adjointAction (windowBranch a) (1:M) = 1 := by
  simp only [adjointAction,Matrix.mul_one,(windowBranch_unitary a).2]

theorem from_zero (V : U4) (a b : Fin 4) :
    plaquette V a b = adjointAction (windowBranch a) (plaquette V 0 (pauliProductLabel a b)) := by
  have h : ∀ d : Fin 4, pauliProductLabel d 0 = d := by decide
  rw [plaquette_receiving,h,receiving_label_inverse]

theorem vacuum_profile : profile (parent unitB unitB) = (0,unsplit) := by
  have he : hull (parent unitB unitB) = ⊥ := by
    apply (zero_bimodule_iff_scalar_faces _).2
    intro p
    refine ⟨1, by simp,?_⟩
    rw [from_zero,blocks_face,identity_faces,blocks_one,unit_invariant,one_smul]
  have h := bottom_scalar _ he
  simp [profile,he,bits,splitFace,h,unsplit]

theorem i_phase : star Complex.I * Complex.I = 1 := by simp
def properParent := parent unitB (flipU _ i_phase)

theorem refl_base (d : Fin 4) :
    plaquette properParent 0 d = if d = 1 ∨ d = 2 then reflect else 1 := by
  rw [properParent,blocks_face,identity_faces,flip_faces _ i_phase]
  split_ifs
  · unfold reflect
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]
  · exact blocks_one

theorem proper_profile : profile properParent = (8,unsplit) := by
  obtain ⟨hs,hi,hn⟩ := reflect_props
  have he : hull properParent ≠ ⊥ := by
    intro hb
    obtain ⟨z,_,hz⟩ := (zero_bimodule_iff_scalar_faces _).mp hb ⟨(0,1),by decide⟩
    change plaquette properParent 0 1 = z • (1:M) at hz
    rw [refl_base,ite_eq_left (by decide)] at hz
    exact hn ⟨z,hz⟩
  have ht : hull properParent ≠ ⊤ := by
    have h := contained_odd properParent reflect hs hi (by
      intro a b
      rw [from_zero,refl_base]
      split_ifs
      · exact Or.inr (refl_invariant _)
      · exact Or.inl (unit_invariant _))
    intro ht
    have h1 : (1:M) ∈ oddPart reflect := h (by rw [ht]; exact Submodule.mem_top)
    change reflect*1 = -(1*reflect) at h1
    have h2 := congrArg (fun A : M => A (0,0) (0,0)) h1
    norm_num [reflect,blocks] at h2
  obtain ⟨hr,hh,_⟩ := proper_summary properParent he ht
  simp [profile,hr,bits,splitFace,hh,unsplit]


end
end ActualJointSpectrum
