module
public import BranchClassificationParent
public import ParentDerivedRepresentationTypes
public import ParentDerivedConnectionCovariance
public import ParentDerivedCovariance
@[expose] public section

/-! IV.2(i). Full ordered defect algebra and forced sector correspondence.
The parent at each end supplies its own four children. A correspondence of
labels is prescribed. No identification of sectors is supplied. -/
namespace BranchClassificationSectors
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
open ParentDerivedGeneral ParentDerivedRepresentation BranchClassification
open scoped Matrix BigOperators ComplexOrder

abbrev Perm := Equiv.Perm Line
abbrev Aut := EndM ≃⋆ₐ[ℂ] EndM
abbrev minimal (V : U4) (P : EndM) := IsMinimalCentralSectorProjection (actualSectorAlgebra V) P

def move (F : U4) : Aut := Unitary.conjStarAlgAut ℂ EndM
  ⟨barredUnitary (F : M),barredUnitary_unitary (unitary_eqs F)⟩

theorem move_apply (F : U4) (S : EndM) :
    move F S = barredUnitary (F:M) * S * (barredUnitary (F:M))ᴴ := rfl

theorem move_iff (F : U4) (S T : EndM) :
    move F S = T ↔ barredUnitary (F:M) * S = T * barredUnitary (F:M) := by
  constructor
  · rintro rfl
    rw [move_apply,mul_assoc _ (barredUnitary (F:M))ᴴ,
      (barredUnitary_unitary (unitary_eqs F)).1,mul_one]
  · intro h
    rw [move_apply,h,mul_assoc,(barredUnitary_unitary (unitary_eqs F)).2,mul_one]

theorem rank_move (F : U4) (S : EndM) : (move F S).rank = S.rank := by
  have h : (barredUnitary (F:M))ᴴ * move F S * barredUnitary (F:M) = S := by
    rw [move_apply,← mul_assoc,← mul_assoc,(barredUnitary_unitary (unitary_eqs F)).1,
      one_mul,mul_assoc,(barredUnitary_unitary (unitary_eqs F)).1,mul_one]
  refine le_antisymm ?_ ?_
  · rw [move_apply]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have hh := (show ((barredUnitary (F:M))ᴴ * move F S * barredUnitary (F:M)).rank ≤
      (move F S).rank from (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _))
    rwa [h] at hh

theorem move_two (F : U4) (X Y : M) :
    move F (twoSided X Y) = twoSided (coordinates F X) (coordinates F Y) := by
  simp only [move_apply,barredUnitary,twoSided_adjoint,Matrix.conjTranspose_conjTranspose,
    twoSided_mul,coordinates,adjointAction,Matrix.mul_assoc]

theorem same_defect (V : U4) (a : Line) : defect V a a = 0 := by
  have h : plaquette V a a = 1 := by
    simp only [plaquette,matrixPlaquette,mul_assoc,(child_unitary V a).2,mul_one]
  rw [defect,h,barredUnitary_one,sub_self]

theorem actions_mem (V : U4) (r : Perm) (s : Slot) :
    actions V r s ∈ actualSectorAlgebra V := by
  have all (a b : Line) :
      twoSided (sampleLeftGram (defect V a b)) 1 ∈ actualSectorAlgebra V ∧
      twoSided 1 (sampleLeftGram (defect V a b)) ∈ actualSectorAlgebra V := by
    have dir (p : Face) :
        twoSided (faceLeftGram V p) 1 ∈ actualSectorAlgebra V ∧
        twoSided 1 (faceLeftGram V p) ∈ actualSectorAlgebra V := by
      rw [← quadratic_eq_actual]
      exact ⟨StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inl ⟨p,rfl⟩)),
        StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inr ⟨p,rfl⟩))⟩
    rcases lt_trichotomy a b with h|h|h
    · exact dir ⟨(a,b),h⟩
    · subst b
      have hz : sampleLeftGram (defect V a a) = 0 := by
        simp [same_defect,sampleLeftGram,act_zero_superoperator]
      simp [hz,twoSided]
    · have he : sampleLeftGram (defect V a b) = sampleLeftGram (defect V b a) :=
        ParentDerivedRecordedProfiles.reverse_G V b a
      rw [he]
      exact dir ⟨(b,a),h⟩
  rcases s with ⟨s,a,b⟩
  cases s with
  | left => exact (all (r a) (r b)).1
  | right => exact (all (r a) (r b)).2
  | face => exact ParentDerivedCovariance.face_mem V _ _

theorem generate (V : U4) (r : Perm) :
    StarAlgebra.adjoin ℂ (Set.range (actions V r)) = actualSectorAlgebra V := by
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨s,rfl⟩
    exact actions_mem V r s
  · rw [← quadratic_eq_actual]
    apply StarAlgebra.adjoin_le
    intro S h
    apply StarAlgebra.mem_adjoin_of_mem
    rcases h with (⟨p,rfl⟩|⟨p,rfl⟩)|⟨p,rfl⟩
    · refine ⟨(.left,r.symm p.val.1,r.symm p.val.2),?_⟩
      simp only [actions,Equiv.apply_symm_apply,actual_face_leftGram]
    · refine ⟨(.right,r.symm p.val.1,r.symm p.val.2),?_⟩
      simp only [actions,Equiv.apply_symm_apply,actual_face_leftGram]
    · refine ⟨(.face,r.symm p.val.1,r.symm p.val.2),?_⟩
      simp only [actions,Equiv.apply_symm_apply]

theorem mem_forward {V V' : U4} {r r' : Perm} {e : Aut}
    (hm : ∀ s, e (actions V r s) = actions V' r' s)
    (X : EndM) (hx : X ∈ actualSectorAlgebra V) : e X ∈ actualSectorAlgebra V' := by
  have hle : StarAlgebra.adjoin ℂ (Set.range (actions V r)) ≤
      (actualSectorAlgebra V').comap e.toStarAlgHom := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨s,rfl⟩
    change e (actions V r s) ∈ actualSectorAlgebra V'
    rw [hm]
    exact actions_mem V' r' s
  rw [generate] at hle
  exact hle hx

def Carries (e : Aut) (V V' : U4) : Prop :=
  ∀ X, e X ∈ actualSectorAlgebra V' ↔ X ∈ actualSectorAlgebra V

theorem inverse {e : Aut} {V V' : U4} (h : Carries e V V') : Carries e.symm V' V :=
  fun Y => (h (e.symm Y)).symm.trans (by rw [e.apply_symm_apply])

def Align (π : Perm) (V V' F : U4) : Prop :=
  Matches π F ∧ ∀ s, move F (actions V 1 s) = actions V' π s

variable {V V' F : U4} {π : Perm}

theorem carries (h : Align π V V' F) : Carries (move F) V V' := by
  intro S
  constructor
  · intro hs
    have he (s : Slot) : (move F).symm (actions V' π s) = actions V 1 s := by
      rw [← h.2,(move F).symm_apply_apply]
    simpa using mem_forward he _ hs
  · exact mem_forward h.2 _

theorem central {e : Aut} (h : Carries e V V') {P : EndM}
    (hp : IsCentralSectorProjection (actualSectorAlgebra V) P) :
    IsCentralSectorProjection (actualSectorAlgebra V') (e P) := by
  refine ⟨(h P).mpr hp.mem,?_,?_,?_,?_⟩
  · exact (map_star e P).symm.trans (congrArg e hp.selfadjoint)
  · rw [← map_mul,hp.idempotent]
  · intro h0
    exact hp.nonzero (e.injective (h0.trans (map_zero _).symm))
  · intro Y hY
    obtain ⟨X,rfl⟩ := e.surjective Y
    exact (map_mul e P X).symm.trans ((congrArg e (hp.central X ((h X).mp hY)).eq).trans
      (map_mul e X P))

theorem transport_minimal {e : Aut} (h : Carries e V V') {P : EndM}
    (hp : minimal V P) : minimal V' (e P) := by
  refine ⟨central h hp.1,?_⟩
  intro Q hQ he
  obtain ⟨X,rfl⟩ := e.surjective Q
  have hX := central (inverse h) hQ
  change IsCentralSectorProjection _ (e.symm (e X)) at hX
  change e X * e P = e X at he
  rw [e.symm_apply_apply] at hX
  exact congrArg e (hp.2 X hX (e.injective ((map_mul e X P).trans he)))

theorem sector_iff (h : Align π V V' F) (P : EndM) :
    minimal V' (move F P) ↔ minimal V P := by
  refine ⟨fun hh => ?_,transport_minimal (carries h)⟩
  simpa using transport_minimal (inverse (carries h)) hh

theorem defect_move (h : Align π V V' F) (a b : Line) :
    move F (defect V a b) = defect V' (π a) (π b) := by
  have hs : move F (barredUnitary (plaquette V a b)) =
      barredUnitary (plaquette V' (π a) (π b)) := h.2 (.face,a,b)
  rw [defect,map_sub,map_one,defect,hs]

theorem defect_mem (V : U4) (a b : Line) : defect V a b ∈ actualSectorAlgebra V :=
  sub_mem (ParentDerivedCovariance.face_mem V a b) (one_mem _)

theorem active_ordered {P : EndM} (hp : minimal V P) :
    Active V P ↔ ∃ a b : Line, P * defect V a b ≠ 0 := by
  constructor
  · rintro ⟨_,p,hn⟩
    exact ⟨p.val.1,p.val.2,hn⟩
  · rintro ⟨a,b,hn⟩
    refine ⟨hp,?_⟩
    rcases lt_trichotomy a b with h|h|h
    · exact ⟨⟨(a,b),h⟩,hn⟩
    · subst b
      exact (hn (by rw [same_defect,mul_zero])).elim
    · refine ⟨⟨(b,a),h⟩,?_⟩
      intro hz
      change P * defect V b a = 0 at hz
      have hh := congrArg Matrix.conjTranspose hz
      rw [Matrix.conjTranspose_mul,hp.1.selfadjoint,← defect_reverse,
        Matrix.conjTranspose_zero] at hh
      exact hn ((hp.1.central _ (defect_mem V _ _)).eq.trans hh)

theorem active_iff (h : Align π V V' F) (P : EndM) :
    Active V' (move F P) ↔ Active V P := by
  by_cases hp : minimal V P
  · rw [active_ordered ((sector_iff h P).mpr hp),active_ordered hp]
    constructor
    · rintro ⟨a,b,hn⟩
      obtain ⟨a,rfl⟩ := π.surjective a
      obtain ⟨b,rfl⟩ := π.surjective b
      refine ⟨a,b,fun hz => hn ?_⟩
      rw [← defect_move h,← map_mul,hz,map_zero]
    · rintro ⟨a,b,hn⟩
      refine ⟨π a,π b,?_⟩
      rw [← defect_move h,← map_mul]
      exact fun he => hn ((move F).injective (he.trans (map_zero _).symm))
  · exact iff_of_false (fun hh => hp ((sector_iff h P).mp hh.1)) (fun hh => hp hh.1)

theorem degree_eq (h : Align π V V' F) (P : EndM) :
    degree V' (move F P) = degree V P := by
  let e : EndM ≃ₗ[ℂ] EndM := (move F).toAlgEquiv.toLinearEquiv
  have hm : (block (actualSectorAlgebra V) P).map e.toLinearMap =
      block (actualSectorAlgebra V') (move F P) := by
    ext Z
    constructor
    · rintro ⟨_,⟨X,hX,rfl⟩,rfl⟩
      exact ⟨move F X,(carries h X).mpr hX,(map_mul (move F) X P).symm⟩
    · rintro ⟨Y,hY,rfl⟩
      obtain ⟨X,rfl⟩ := (move F).surjective Y
      exact ⟨X*P,⟨X,(carries h X).mp hY,rfl⟩,map_mul (move F) X P⟩
  rw [degree,degree,← hm,e.finrank_map_eq]

theorem type_eq (h : Align π V V' F) {P : EndM} (hp : minimal V P) :
    degree V' (move F P) = degree V P ∧
    multiplicity V' (move F P) = multiplicity V P := by
  have he := degree_eq h P
  refine ⟨he,?_⟩
  obtain ⟨hs,_⟩ := represented hp
  obtain ⟨ht,_⟩ := represented ((sector_iff h P).mpr hp)
  have hm := ht.2.2.1
  rw [rank_move,hs.2.2.1,he] at hm
  exact (Nat.eq_of_mul_eq_mul_left hs.1 hm).symm



end
end BranchClassificationSectors

