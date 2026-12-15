module
public import ParentDerivedFullCarrier
public import ParentDerivedCovariance
@[expose] public section

/-! Necessary restrictions on the actual four-dimensional carrier. The same
six conjugations that define saturation and the four receiving rotations
normalize this algebra and permute its minimal central projections. -/
namespace CarrierTypes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedFullCarrier
open scoped Matrix BigOperators Kronecker

abbrev Aut := M ≃⋆ₐ[ℂ] M
def Preserves (V : U4) (f : Aut) : Prop := ∀ X, f X ∈ carrier V ↔ X ∈ carrier V
def receive (a : Fin 4) : Aut :=
  Unitary.conjStarAlgAut ℂ M (⟨windowBranch a,windowBranch_unitary a⟩ : U4)
def face (V : U4) (p : Face) : Aut :=
  Unitary.conjStarAlgAut ℂ M (⟨W V p,w_unitary V p⟩ : U4)

theorem receive_apply (a : Fin 4) (X : M) :
    receive a X = adjointAction (windowBranch a) X := rfl
theorem face_apply (V : U4) (p : Face) (X : M) :
    face V p X = adjointAction (W V p) X := rfl
theorem branch_preserves (V : U4) (a : Fin 4) : Preserves V (receive a) := by
  intro X
  rw [carrier_actions,carrier_actions,receive_apply,Both,Both,
    ← ParentDerivedCovariance.left_move,← ParentDerivedCovariance.right_move,
    ParentDerivedCovariance.mem_iff,ParentDerivedCovariance.mem_iff]

theorem face_preserves (V : U4) (p : Face) : Preserves V (face V p) := by
  intro X
  rw [face_apply]
  constructor
  · intro h
    have hh := Generated.reverse p (show Generated V _ from h)
    rw [adjointAction_comp,(w_unitary V p).1] at hh
    change Generated V X
    simpa only [adjointAction,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using hh
  · exact fun h => Generated.transport p h

theorem inverse_preserves {V : U4} {f : Aut} (h : Preserves V f) : Preserves V f.symm := by
  intro X
  exact (h (f.symm X)).symm.trans (by rw [f.apply_symm_apply])

theorem central {V : U4} {f : Aut} (h : Preserves V f) {P : M}
    (hp : IsCentralSectorProjection (carrier V) P) :
    IsCentralSectorProjection (carrier V) (f P) := by
  refine ⟨(h P).mpr hp.mem,?_,?_,?_,?_⟩
  · exact (map_star f P).symm.trans (congrArg f hp.selfadjoint)
  · rw [← map_mul,hp.idempotent]
  · intro he
    exact hp.nonzero (f.injective (he.trans (map_zero f).symm))
  · intro Y hY
    have he := congrArg f (hp.central (f.symm Y) ((inverse_preserves h _).mpr hY)).eq
    change f P * Y = Y * f P
    simpa only [map_mul,f.apply_symm_apply] using he

theorem minimal {V : U4} {f : Aut} (h : Preserves V f) {P : M}
    (hp : IsMinimalCentralSectorProjection (carrier V) P) :
    IsMinimalCentralSectorProjection (carrier V) (f P) := by
  refine ⟨central h hp.1,?_⟩
  intro Q hQ he
  have hh := congrArg f.symm he
  simp only [map_mul,f.symm_apply_apply] at hh
  have hz := congrArg f (hp.2 (f.symm Q) (central (inverse_preserves h) hQ) hh)
  simpa only [f.apply_symm_apply] using hz

theorem rank_preserved {U : M} (hu : IsMatrixUnitary U) (X : M) :
    (adjointAction U X).rank = X.rank := by
  have le (Z Y : M) : (adjointAction Z Y).rank ≤ Y.rank :=
    (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  refine le_antisymm (le _ _) ?_
  have hh := le Uᴴ (adjointAction U X)
  rw [adjointAction_comp,hu.1] at hh
  simpa only [adjointAction,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one] using hh

theorem fixed_form (P : M) (hf : ∀ a, receive a P = P) :
    ∃ D : Operator (Fin 2), P = (1 : Operator (Fin 2)) ⊗ₖ D := by
  let D : Operator (Fin 2) := fun i j => P (0,i) (0,j)
  have hx (i j : Fin 2) : P (1,i) (1,j) = P (0,i) (0,j) := by
    have h := congrArg (fun Y : M => Y (0,i) (0,j)) (hf 1)
    rw [receive_apply,adjointAction,ParentDerivedCovariance.branch_star] at h
    fin_cases i <;> fin_cases j <;> simpa [windowBranch,leftAction,twoSided,Matrix.mul_apply,
      Fintype.sum_prod_type,Fin.sum_univ_two,pauli] using h
  have hz (a b i j : Fin 2) (hab : a ≠ b) : P (a,i) (b,j) = 0 := by
    have h := congrArg (fun Y : M => Y (a,i) (b,j)) (hf 3)
    rw [receive_apply,adjointAction,ParentDerivedCovariance.branch_star] at h
    fin_cases a <;> fin_cases b <;> first | contradiction |
      (fin_cases i <;> fin_cases j <;> norm_num [windowBranch,leftAction,twoSided,Matrix.mul_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two,pauli] at h ⊢ <;> linear_combination -h/2)
  refine ⟨D,?_⟩
  ext ⟨a,i⟩ ⟨b,j⟩
  by_cases he : a = b
  · subst b
    rw [Matrix.kroneckerMap_apply]
    fin_cases a <;> simp [D,hx]
  · simp [he,hz a b i j he]

theorem fixed_even (P : M) (hi : P * P = P) (hf : ∀ a, receive a P = P) : Even P.rank := by
  obtain ⟨D,rfl⟩ := fixed_form P hf
  have hd : D * D = D := by
    rw [← Matrix.mul_kronecker_mul,Matrix.one_mul] at hi
    ext i j
    simpa using congrArg (fun X : M => X (0,i) (0,j)) hi
  have ht := (idempotent_trace_rank hi).symm
  rw [Matrix.trace_kronecker,idempotent_trace_rank hd,Matrix.trace_one] at ht
  norm_num at ht
  have he : ((1 : Operator (Fin 2)) ⊗ₖ D).rank = 2 * D.rank := by exact_mod_cast ht
  rw [he]
  exact even_two_mul _

theorem odd_partner {V : U4} {P : M} (hp : IsMinimalCentralSectorProjection (carrier V) P)
    (ho : ¬ Even P.rank) :
    ∃ a : Fin 4, receive a P ≠ P ∧ IsMinimalCentralSectorProjection (carrier V) (receive a P) ∧
      (receive a P).rank = P.rank ∧ P * receive a P = 0 := by
  have he : ∃ a : Fin 4, receive a P ≠ P := by
    by_contra! hn
    exact ho (fixed_even _ hp.1.idempotent hn)
  obtain ⟨a,ha⟩ := he
  have hm := minimal (branch_preserves V a) hp
  exact ⟨a,ha,hm,rank_preserved (windowBranch_unitary a) P,
    distinctMinimalCentralSectors_mul_zero hp hm (Ne.symm ha)⟩




end
end CarrierTypes
