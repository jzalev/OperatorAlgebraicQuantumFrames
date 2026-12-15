module
public import ParentDerivedTransitionBalance
@[expose] public section

/-! Exact common-frame classification in the ordered Pauli lines.
The permutation is a fixed correspondence of labels. No permutation is selected
by the test, and no face receives its own change of basis. -/
namespace BranchClassification
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 9000
open ChallengeIV BoundaryV2 MarkedSignatures
open scoped Matrix BigOperators

abbrev Line := Fin 4

def unit (a b : Line) : M := (2:ℂ)⁻¹ • rawOuter (pauli a) (pauli b)

theorem diag (a : Line) : unit a a = pauliLine a := rfl

theorem prod (a b c d : Line) :
    unit a b * unit c d = if b = c then unit a d else 0 := by
  simp only [unit, Matrix.smul_mul, Matrix.mul_smul, outer_mul, pauli_trace_inner]
  by_cases h : b = c
  · subst c; simp [smul_smul]
  · simp [h]

theorem adj (a b : Line) : (unit a b)ᴴ = unit b a := by
  simp [unit, Matrix.conjTranspose_smul, outer_adjoint]

theorem mul_left (a b : Line) : pauliLine a * unit a b = unit a b := by
  rw [← diag,prod,ite_eq_left rfl]

theorem mul_right (a b : Line) : unit a b * pauliLine b = unit a b := by
  rw [← diag,prod,ite_eq_left rfl]

def coeff (X : M) (a b : Line) : ℂ := Matrix.trace (unit b a * X)

theorem compress (X : M) (a b : Line) :
    pauliLine a * X * pauliLine b = coeff X a b • unit a b := by
  have h := congrArg (fun Y : M => Y * unit a b) (line_compression a (X * unit b a))
  change pauliLine a * (X * unit b a) * pauliLine a * unit a b =
    (Matrix.trace (pauliLine a * (X * unit b a)) • pauliLine a) * unit a b at h
  rw [Matrix.smul_mul,mul_left,Matrix.mul_assoc _ (pauliLine a),mul_left,
    ← Matrix.mul_assoc (pauliLine a) X,Matrix.mul_assoc,prod,ite_eq_left rfl,diag,
    Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,mul_right] at h
  exact h

theorem expand (X : M) : X = ∑ a, ∑ b, coeff X a b • unit a b := by
  simp only [← compress,← Matrix.mul_sum,pauliLine_sum,Matrix.mul_one,
    ← Matrix.sum_mul,Matrix.one_mul]

theorem coeff_ext {X Y : M} (h : ∀ a b, coeff X a b = coeff Y a b) : X = Y := by
  calc
    _ = _ := expand X
    _ = ∑ a, ∑ b, coeff Y a b • unit a b := by simp only [h]
    _ = _ := (expand Y).symm

theorem coeff_smul (z : ℂ) (X : M) (a b : Line) :
    coeff (z • X) a b = z * coeff X a b := by
  simp only [coeff,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]

theorem linear_smul (S : EndM) (z : ℂ) (X : M) :
    act S (z • X) = z • act S X := by
  have h : vec (z • X) = z • vec X := rfl
  ext i j
  simp only [act,h,Matrix.mulVec_smul,Pi.smul_apply,Matrix.smul_apply]

theorem linear_sum (S : EndM) (A : Line → M) :
    act S (∑ a, A a) = ∑ a, act S (A a) := by
  have h : vec (∑ a, A a) = ∑ a, vec (A a) := by
    ext p
    simp [vec,Matrix.sum_apply]
  ext i j
  simp only [act,h,Matrix.mulVec_sum,Finset.sum_apply,Matrix.sum_apply]

theorem end_ext {S T : EndM} (h : ∀ i j, act S (unit i j) = act T (unit i j)) : S = T := by
  have hh (X : M) : act S X = act T X := by
    rw [expand X]
    simp only [linear_sum,linear_smul,h]
  ext ⟨i,j⟩ p
  rw [← act_matrix_unit_entry S p i j,← act_matrix_unit_entry T p i j,hh]

def Phases (u : Line → ℂ) : Prop := ∀ a, star (u a) * u a = 1

def Matches (π : Equiv.Perm Line) (F : U4) : Prop :=
  ∀ a, adjointAction (F:M) (pauliLine a) = pauliLine (π a)

def Columns (π : Equiv.Perm Line) (F : U4) (u : Line → ℂ) : Prop :=
  ∀ a, (F:M) * pauliLine a = u a • unit (π a) a

theorem extract (π : Equiv.Perm Line) (F : U4) (hh : Matches π F) :
    ∃ u, Phases u ∧ Columns π F u := by
  let u (a : Line) := coeff (F:M) (π a) a
  have hc : Columns π F u := by
    intro a
    rw [← show coeff (F:M) (π a) a = u a from rfl, ← compress, ← hh a]
    simp only [adjointAction, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (F:M)ᴴ, (unitary_eqs F).1, Matrix.one_mul,
      pauliLine_product,ite_eq_left rfl]
  refine ⟨u,?_,hc⟩
  intro a
  have hh' := congrArg (fun Y : M => Matrix.trace (Yᴴ * Y)) (hc a)
  change Matrix.trace (((F:M) * pauliLine a)ᴴ * ((F:M) * pauliLine a)) =
    Matrix.trace ((u a • unit (π a) a)ᴴ * (u a • unit (π a) a)) at hh'
  rw [Matrix.conjTranspose_mul,pauliLine_selfadjoint,Matrix.mul_assoc,← Matrix.mul_assoc (F:M)ᴴ,
    (unitary_eqs F).1,Matrix.one_mul,pauliLine_product,ite_eq_left rfl,trace_line,
    Matrix.conjTranspose_smul,adj,Matrix.smul_mul,Matrix.mul_smul,prod,ite_eq_left rfl,
    diag,Matrix.trace_smul,Matrix.trace_smul,trace_line,smul_eq_mul,smul_eq_mul,mul_one] at hh'
  exact hh'.symm

theorem assemble (π : Equiv.Perm Line) (u : Line → ℂ) (hu : Phases u) :
    ∃ F : U4, Columns π F u := by
  let F : M := ∑ a, u a • unit (π a) a
  have left (a : Line) : F * pauliLine a = u a • unit (π a) a := by
    simp [F,← diag,Matrix.sum_mul,prod]
  have right (a : Line) : Fᴴ * pauliLine (π a) = star (u a) • unit a (π a) := by
    simp [F,← diag,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,
      adj,Matrix.sum_mul,prod,π.injective.eq_iff]
  have hL (a : Line) : Fᴴ * F * pauliLine a = pauliLine a := by
    rw [Matrix.mul_assoc,left,Matrix.mul_smul,← mul_left (π a) a,
      ← Matrix.mul_assoc,right,Matrix.smul_mul,prod,ite_eq_left rfl,diag,
      smul_smul,mul_comm,hu,one_smul]
  have hR (a : Line) : F * Fᴴ * pauliLine (π a) = pauliLine (π a) := by
    rw [Matrix.mul_assoc,right,Matrix.mul_smul,← mul_left a (π a),
      ← Matrix.mul_assoc,left,Matrix.smul_mul,prod,ite_eq_left rfl,diag,
      smul_smul,hu,one_smul]
  have hF : IsMatrixUnitary F := by
    constructor
    · have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => hL a)
      rwa [← Matrix.mul_sum,pauliLine_sum,Matrix.mul_one] at h
    · have h := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => hR a)
      rwa [← Matrix.mul_sum,Equiv.sum_comp π pauliLine,pauliLine_sum,Matrix.mul_one] at h
  exact ⟨⟨F,Unitary.mem_iff.mpr hF⟩,left⟩

theorem transport (π : Equiv.Perm Line) (F : U4) (u : Line → ℂ)
    (hc : Columns π F u) (i j : Line) :
    adjointAction (F:M) (unit i j) = (u i * star (u j)) • unit (π i) (π j) := by
  have hj : pauliLine j * (F:M)ᴴ = star (u j) • unit j (π j) := by
    simpa only [Matrix.conjTranspose_mul,pauliLine_selfadjoint,
      Matrix.conjTranspose_smul,adj] using congrArg Matrix.conjTranspose (hc j)
  rw [adjointAction,← mul_right i j,← mul_left i j,
    Matrix.mul_assoc (F:M),Matrix.mul_assoc _ (pauliLine j),hj,
    ← Matrix.mul_assoc (F:M),← Matrix.mul_assoc (F:M),hc,
    Matrix.smul_mul,prod,ite_eq_left rfl,Matrix.smul_mul,Matrix.mul_smul,
    prod,ite_eq_left rfl,smul_smul]

theorem matches_of_columns (π : Equiv.Perm Line) (F : U4) (u : Line → ℂ)
    (hu : Phases u) (hc : Columns π F u) : Matches π F := by
  intro a
  rw [← diag,transport π F u hc,mul_comm,hu,one_smul,diag]

theorem transport_coeff (π : Equiv.Perm Line) (F : U4) (u : Line → ℂ)
    (hu : Phases u) (hc : Columns π F u) (X : M) (a b : Line) :
    coeff (adjointAction (F:M) X) (π a) (π b) = (u a * star (u b)) * coeff X a b := by
  have h : adjointAction (F:M)ᴴ (unit (π b) (π a)) = (u a * star (u b)) • unit b a := by
    have hh : unit (π b) (π a) =
        (u a * star (u b)) • adjointAction (F:M) (unit b a) := by
      rw [transport π F u hc,smul_smul,
        show u a * star (u b) * (u b * star (u a)) =
          star (u a) * u a * (star (u b) * u b) by ring,hu,hu,mul_one,one_smul]
    rw [hh,adjointAction,Matrix.mul_smul,Matrix.smul_mul,Matrix.conjTranspose_conjTranspose,
      adjointAction,← Matrix.mul_assoc,← Matrix.mul_assoc,(unitary_eqs F).1,
      Matrix.one_mul,Matrix.mul_assoc,(unitary_eqs F).1,Matrix.mul_one]
  unfold coeff
  rw [adjointAction,← Matrix.mul_assoc,Matrix.trace_mul_comm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [adjointAction,Matrix.conjTranspose_conjTranspose] at h
  rw [h,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]

/-- Exact equivalence of any indexed collection of complex actions, including
the four line projectors, under one prescribed correspondence of labels. -/
def Equivalent {J : Type*} (π : Equiv.Perm Line) (S T : J → EndM) : Prop :=
  ∃ F : U4, Matches π F ∧ ∀ p, barredUnitary (F:M) * S p = T p * barredUnitary (F:M)

def entry (T : EndM) (a b i j : Line) : ℂ := coeff (act T (unit i j)) a b

def SameEntries {J : Type*} (π : Equiv.Perm Line) (S T : J → EndM) (u : Line → ℂ) : Prop :=
  ∀ p a b i j, (u a * star (u b)) * entry (S p) a b i j =
    (u i * star (u j)) * entry (T p) (π a) (π b) (π i) (π j)

theorem intertwine_iff {J : Type*} (π : Equiv.Perm Line) (S T : J → EndM)
    (F : U4) (u : Line → ℂ) (hu : Phases u) (hc : Columns π F u) :
    (∀ p, barredUnitary (F:M) * S p = T p * barredUnitary (F:M)) ↔ SameEntries π S T u := by
  have hh (p : J) (a b i j : Line) :
      coeff (act (barredUnitary (F:M) * S p) (unit i j)) (π a) (π b) =
        coeff (act (T p * barredUnitary (F:M)) (unit i j)) (π a) (π b) ↔
      (u a * star (u b)) * entry (S p) a b i j =
        (u i * star (u j)) * entry (T p) (π a) (π b) (π i) (π j) := by
    rw [act_composition,act_composition,barredUnitary_apply,barredUnitary_apply,
      transport_coeff π F u hu hc, transport π F u hc,linear_smul,coeff_smul]
    rfl
  constructor
  · intro h p a b i j
    apply (hh p a b i j).mp
    rw [h p]
  · intro h p
    apply end_ext
    intro i j
    apply coeff_ext
    intro a b
    obtain ⟨a,rfl⟩ := π.surjective a
    obtain ⟨b,rfl⟩ := π.surjective b
    exact (hh p a b i j).mpr (h p a b i j)

theorem complete {J : Type*} (π : Equiv.Perm Line) (S T : J → EndM) :
    Equivalent π S T ↔ ∃ u, Phases u ∧ SameEntries π S T u := by
  constructor
  · rintro ⟨F,hF,h⟩
    obtain ⟨u,hu,hc⟩ := extract π F hF
    exact ⟨u,hu,(intertwine_iff π S T F u hu hc).mp h⟩
  · rintro ⟨u,hu,h⟩
    obtain ⟨F,hc⟩ := assemble π u hu
    exact ⟨F,matches_of_columns π F u hu hc,(intertwine_iff π S T F u hu hc).mpr h⟩

theorem complete_fixed {J : Type*} (π : Equiv.Perm Line) (S T : J → EndM) (c : Line) :
    Equivalent π S T ↔ ∃ u, Phases u ∧ u c = 1 ∧ SameEntries π S T u := by
  rw [complete]
  constructor
  · rintro ⟨u,hu,h⟩
    let v (a : Line) := star (u c) * u a
    have hh (a b : Line) : v a * star (v b) = u a * star (u b) := by
      simp only [v,star_mul,star_star]
      rw [show star (u c) * u a * (star (u b) * u c) =
        (star (u c) * u c) * (u a * star (u b)) by ring,hu,one_mul]
    refine ⟨v,?_,hu c,?_⟩
    · intro a
      rw [mul_comm,hh,mul_comm,hu]
    · intro p a b i j
      rw [hh,hh,h]
  · rintro ⟨u,hu,_,h⟩
    exact ⟨u,hu,h⟩



