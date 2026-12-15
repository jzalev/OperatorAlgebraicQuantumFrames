module
public import ParentDerivedBalancedProfiles
public import ParentDerivedAlgebra
public import NeutralResponse
@[expose] public section

/-!
Compare the four diagonal blocks of all six actual quadratic observables.
No spectral alignment is required. A temporal input held fixed while only
the output slot varies is a distinct comparison, recovered separately below.
-/
namespace ParentDerivedRecordedProfiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
open ChallengeIV BoundaryV2 ActualJointSpectrum MarkedSignatures ParentDerivedAlgebra
open ParentDerivedBalancedProfiles
open scoped Matrix BigOperators ComplexOrder Kronecker

def Covariant {J A : Type} (f : J → Line → A) : Prop :=
  ∀ c j, ∃ k, ∀ a, f k (pauliProductLabel c a) = f j a

theorem translated_iff {J A : Type} {f : J → Line → A} (h : Covariant f)
    (c a b : Line) : (∀ j, f j a = f j b) ↔
      ∀ j, f j (pauliProductLabel c a) = f j (pauliProductLabel c b) := by
  constructor
  · intro he j
    obtain ⟨k,hk⟩ := h c j
    rw [← hk,← hk,receiving_label_inverse,receiving_label_inverse,he]
  · intro he j
    obtain ⟨k,hk⟩ := h c j
    rw [← hk,← hk,he]

theorem joint_profile {J A : Type} {f : J → Line → A} (h : Covariant f) :
    ∃! p : Part, (∀ a b, row p a = row p b ↔ ∀ j, f j a = f j b) ∧
      signatureProfile (row p) ∈ ([(4,[]),(2,[2]),(1,[1,1,1])] : List (ℕ × List ℕ)) := by
  obtain ⟨p,hp,hu⟩ := encode (fun a => fun j => f j a)
  have he (q : Part) : (∀ a b, row q a = row q b ↔ ∀ j, f j a = f j b) ↔
      ∀ a b, (fun j => f j a) = (fun j => f j b) ↔ row q a = row q b := by
    constructor
    · intro hh a b
      rw [hh a b,funext_iff]
    · intro hh a b
      rw [← hh a b,funext_iff]
  have hq := (he p).mpr hp
  refine ⟨p,⟨hq,?_⟩,fun q hh => hu q ((he q).mp hh.1)⟩
  apply translation_bound
  intro a b
  rw [hq,hq]
  simpa only [receiving_label_self] using translated_iff h a a b

def G (V : U4) (a b : Line) := sampleLeftGram (defect V a b)

theorem reverse_G (V : U4) (a b : Line) : G V b a = G V a b := by
  rw [G,G,gram_formula,gram_formula,plaquette_reverse V a b,Matrix.conjTranspose_conjTranspose]
  abel

theorem closed_faces (V : U4) (c : Line) (p : Face) :
    ∃ q : Face, faceLeftGram V q = adjointAction (windowBranch c) (faceLeftGram V p) := by
  let a := pauliProductLabel c p.val.1
  let b := pauliProductLabel c p.val.2
  have hab : a ≠ b := by
    intro he
    have hh := congrArg (pauliProductLabel c) he
    exact (ne_of_lt p.property) (by simpa only [a,b,receiving_label_inverse] using hh)
  rw [actual_face_leftGram,gram_covariant]
  rcases lt_or_gt_of_ne hab with h|h
  · exact ⟨⟨(a,b),h⟩,rfl⟩
  · exact ⟨⟨(b,a),h⟩,reverse_G V a b⟩

def response (V : U4) (p : Face) (a : Line) := Matrix.trace (pauliLine a * faceLeftGram V p)

theorem branch_record (V : U4) (p : Face) (a : Line) :
    pauliLine a * faceLeftGram V p * pauliLine a = response V p a • pauliLine a ∧
    pauliLine a * sampleRightGram (defect V p.val.1 p.val.2) * pauliLine a =
      response V p a • pauliLine a := by
  rw [actual_face_rightGram_eq_left]
  exact ⟨line_compression _ _,line_compression _ _⟩

theorem translate_value (c a : Line) (X : M) :
    Matrix.trace (pauliLine (pauliProductLabel c a) * adjointAction (windowBranch c) X) =
      Matrix.trace (pauliLine a * X) := by
  let K : U4 := ⟨windowBranch c,windowBranch_unitary c⟩
  rw [← line_receiving]
  change Matrix.trace (coordinates K (pauliLine a) * coordinates K X) = _
  rw [← coordinate_mul]
  exact trace_conj _ (unitary_eqs K) _

theorem all_six_covariant (V : U4) : Covariant (response V) := by
  intro c p
  obtain ⟨q,hq⟩ := closed_faces V c p
  refine ⟨q,fun a => ?_⟩
  rw [response,hq,translate_value]
  rfl

theorem all_six (V : U4) :
    ∃! p : Part, (∀ a b, row p a = row p b ↔ ∀ q : Face, response V q a = response V q b) ∧
      signatureProfile (row p) ∈ ([(4,[]),(2,[2]),(1,[1,1,1])] : List (ℕ × List ℕ)) :=
  joint_profile (all_six_covariant V)

theorem one_face_pair (V : U4) (p : Face) (a : Line) :
    let d := pauliProductLabel p.val.1 p.val.2
    d ≠ 0 ∧ response V p (pauliProductLabel d a) = response V p a := by
  let d := pauliProductLabel p.val.1 p.val.2
  have hd : d ≠ 0 := mt (receiving_label_temporal _ _).mp (ne_of_gt p.property)
  have swap : ∀ u v : Line, pauliProductLabel (pauliProductLabel u v) u = v ∧
      pauliProductLabel (pauliProductLabel u v) v = u := by decide +kernel
  have hg : adjointAction (windowBranch d) (faceLeftGram V p) = faceLeftGram V p := by
    rw [actual_face_leftGram,gram_covariant,(swap _ _).1,(swap _ _).2]
    exact reverse_G V _ _
  refine ⟨hd,?_⟩
  exact (congrArg (fun X => Matrix.trace (pauliLine (pauliProductLabel d a)*X)) hg.symm).trans
    (translate_value d a _)

/-- The temporal-coordinate input remains fixed here. Summing the actual
transition blocks and restoring the identity recovers the plaquette action.
This identity makes no assertion that this input exhausts the available tests. -/
theorem fixed_input_from_connections (V : U4) (p q r : Face) (a : Line) :
    pauliLine a * (pauliLine 0 +
      act (∑ i : labels V p, ∑ n : labels V q,
        ∑ i' : labels V p, ∑ n' : labels V q,
          connection V p q r i.val n.val i'.val n'.val) (pauliLine 0)) * pauliLine a =
      lineWeight (plaquette V r.val.1 r.val.2) a • pauliLine a := by
  rw [recover_actual_defect,defect_apply,add_sub_cancel]
  exact line_compression _ _






end
end ParentDerivedRecordedProfiles

