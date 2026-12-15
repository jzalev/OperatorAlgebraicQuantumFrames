module
public import BranchClassificationCoherent
@[expose] public section

/-! The parent supplies all four children and all faces with a single change
of frame. Distinguish the observed defect tuple from the tuple that also
retains the four original barred children. -/
namespace BranchClassification
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
open ChallengeIV BoundaryV2 MarkedSignatures ActualJointSpectrum
open scoped Matrix BigOperators

def childFamily (V : U4) (r : Equiv.Perm Line) (a : Line) : EndM :=
  barredUnitary (child V (r a))

/-- Each index is an ordered pair. Swapping it takes the implementing face
to its adjoint, without introducing a second freely chosen face. -/
inductive Component where
  | left
  | right
  | face


abbrev Slot := Component × Line × Line

def actions (V : U4) (r : Equiv.Perm Line) (s : Slot) : EndM :=
  match s.1 with
  | .left => twoSided (sampleLeftGram (defect V (r s.2.1) (r s.2.2))) 1
  | .right => twoSided 1 (sampleLeftGram (defect V (r s.2.1) (r s.2.2)))
  | .face => barredUnitary (plaquette V (r s.2.1) (r s.2.2))

def completeTuple (V : U4) (r : Equiv.Perm Line) : Line ⊕ Slot → EndM :=
  Sum.elim (childFamily V r) (actions V r)

def ChildMatch (π : Equiv.Perm Line) (V V' F : U4) : Prop :=
  ∀ a : Line, ∃ z : ℂ, star z * z = 1 ∧ child V' (π a) = z • coordinates F (child V a)

theorem barred_match (F : U4) (X Y : M) (hX : IsMatrixUnitary X) (hY : IsMatrixUnitary Y) :
    barredUnitary (F:M) * barredUnitary X = barredUnitary Y * barredUnitary (F:M) ↔
      ∃ z : ℂ, star z * z = 1 ∧ Y = z • coordinates F X := by
  have hu : IsMatrixUnitary (coordinates F X) :=
    isMatrixUnitary_mul (isMatrixUnitary_mul (unitary_eqs F) hX)
      (isMatrixUnitary_adjoint (unitary_eqs F))
  have he : barredUnitary (coordinates F X) =
      barredUnitary (F:M) * barredUnitary X * (barredUnitary (F:M))ᴴ := by
    rw [barredUnitary_adjoint,barredUnitary_mul,barredUnitary_mul]
    rfl
  constructor
  · intro h
    have hh : barredUnitary (Y * (coordinates F X)ᴴ) = 1 := by
      have h1 : barredUnitary (coordinates F X) = barredUnitary Y := by
        rw [he,h,Matrix.mul_assoc,(barredUnitary_unitary (unitary_eqs F)).2,Matrix.mul_one]
      rw [← barredUnitary_mul,← barredUnitary_adjoint,h1,(barredUnitary_unitary hY).2]
    obtain ⟨z,hz,hph⟩ := (barredUnitary_eq_one_iff_scalar_phase
      (isMatrixUnitary_mul hY (isMatrixUnitary_adjoint hu))).mp hh
    refine ⟨z,hph,?_⟩
    calc
      Y = Y * (coordinates F X)ᴴ * coordinates F X := by
        rw [Matrix.mul_assoc,hu.1,Matrix.mul_one]
      _ = z • coordinates F X := by
        rw [hz]
        ext i j
        simp [Matrix.scalar_apply,Matrix.diagonal_mul,smul_eq_mul]
  · rintro ⟨z,hz,rfl⟩
    rw [phases_disappear z hz,he,Matrix.mul_assoc _ (barredUnitary (F:M))ᴴ,
      (barredUnitary_unitary (unitary_eqs F)).1,Matrix.mul_one]

theorem implementing_face {π : Equiv.Perm Line} {V V' F : U4} (h : ChildMatch π V V' F)
    (a b : Line) : plaquette V' (π a) (π b) = coordinates F (plaquette V a b) := by
  obtain ⟨z,hz,ha⟩ := h a
  obtain ⟨w,hw,hb⟩ := h b
  rw [plaquette,ha,hb,plaquette,← coordinate_plaquette]
  simp only [matrixPlaquette,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul]
  rw [show star w * (star z * (w * z)) = (star z * z) * (star w * w) by ring,hz,hw,
    mul_one,one_smul]

theorem gram_match {π : Equiv.Perm Line} {V V' F : U4} (h : ChildMatch π V V' F)
    (a b : Line) : sampleLeftGram (defect V' (π a) (π b)) =
      coordinates F (sampleLeftGram (defect V a b)) := by
  rw [gram_formula,gram_formula,implementing_face h,← coordinate_star]
  simp only [coordinates,adjointAction,trace_conj _ (unitary_eqs F),Matrix.mul_sub,
    Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,(unitary_eqs F).2]

theorem actions_match {π : Equiv.Perm Line} {V V' F : U4} (h : ChildMatch π V V' F)
    (s : Slot) : barredUnitary (F:M) * actions V 1 s =
        actions V' π s * barredUnitary (F:M) := by
  have aux (A : M) : (F:M)ᴴ * ((F:M) * A) = A := by
    rw [← Matrix.mul_assoc,(unitary_eqs F).1,Matrix.one_mul]
  have aux' (A : M) : coordinates F A * (F:M) = (F:M) * A := by
    rw [coordinates,adjointAction,Matrix.mul_assoc,(unitary_eqs F).1,Matrix.mul_one]
  rcases s with ⟨s,a,b⟩
  cases s with
  | left =>
    simp only [actions,Equiv.Perm.one_apply,gram_match h,barredUnitary,
      twoSided_mul,aux',Matrix.one_mul,Matrix.mul_one]
  | right =>
    simp only [actions,Equiv.Perm.one_apply,gram_match h,barredUnitary,
      twoSided_mul,coordinates,adjointAction,Matrix.mul_assoc,aux,Matrix.one_mul,Matrix.mul_one]
  | face =>
    simp only [actions,Equiv.Perm.one_apply,implementing_face h,barredUnitary_mul,aux']

theorem family_iff (π : Equiv.Perm Line) (V V' F : U4) :
    (∀ p, barredUnitary (F:M) * completeTuple V 1 p =
      completeTuple V' π p * barredUnitary (F:M)) ↔ ChildMatch π V V' F := by
  constructor
  · intro h a
    exact (barred_match F _ _ (child_unitary V a) (child_unitary V' (π a))).mp
      (h (.inl a))
  · intro h p
    cases p with
    | inl a =>
      exact (barred_match F _ _ (child_unitary V a) (child_unitary V' (π a))).mpr (h a)
    | inr s => exact actions_match h s

/-- Exact test with all four barred children retained, under the phase
convention of IV.0. All complex coefficients use the same four phases. -/
theorem common_parent_iff (π : Equiv.Perm Line) (V V' : U4) (c : Line) :
    (∃ F : U4, Matches π F ∧ ChildMatch π V V' F) ↔
      ∃ u, Phases u ∧ u c = 1 ∧ SameEntries π (completeTuple V 1) (completeTuple V' π) u := by
  rw [← complete_fixed]
  simp only [Equivalent,family_iff]

/-- Exact test when only the ordered face adjoint actions, their two sets of
quadratic actions and branch placements are compared. -/
theorem defect_tuple_iff (π : Equiv.Perm Line) (V V' : U4) (c : Line) :
    Equivalent π (actions V 1) (actions V' π) ↔
      ∃ u, Phases u ∧ u c = 1 ∧ SameEntries π (actions V 1) (actions V' π) u :=
  complete_fixed π _ _ c





/-- A smaller equivalent check uses just four 4×4 matrices. The z's are
the child implementation phases. They cancel exactly on every plaquette. -/
theorem four_children_iff (π : Equiv.Perm Line) (V V' : U4) (c : Line) :
    (∃ F : U4, Matches π F ∧ ChildMatch π V V' F) ↔
      ∃ u z : Line → ℂ, Phases u ∧ u c = 1 ∧ Phases z ∧ ∀ a i j,
        coeff (child V' (π a)) (π i) (π j) =
        z a * ((u i * star (u j)) * coeff (child V a) i j) := by
  constructor
  · rintro ⟨F,hF,h⟩
    obtain ⟨u,hu,hc⟩ := extract π F hF
    choose z hz hm using h
    let v (a : Line) := star (u c) * u a
    have hh (a b : Line) : v a * star (v b) = u a * star (u b) := by
      simp only [v,star_mul,star_star]
      rw [show star (u c) * u a * (star (u b) * u c) =
        (star (u c) * u c) * (u a * star (u b)) by ring,hu,one_mul]
    refine ⟨v,z,?_,hu c,hz,?_⟩
    · intro a
      rw [mul_comm,hh,mul_comm,hu]
    · intro a i j
      rw [hm,coeff_smul,coordinates,transport_coeff π F u hu hc,hh]
  · rintro ⟨u,z,hu,_,hz,h⟩
    obtain ⟨F,hc⟩ := assemble π u hu
    refine ⟨F,matches_of_columns π F u hu hc,?_⟩
    intro a
    refine ⟨z a,hz a,?_⟩
    apply coeff_ext
    intro i j
    obtain ⟨i,rfl⟩ := π.surjective i
    obtain ⟨j,rfl⟩ := π.surjective j
    rw [coeff_smul,coordinates,transport_coeff π F u hu hc,h]


end
end BranchClassification

