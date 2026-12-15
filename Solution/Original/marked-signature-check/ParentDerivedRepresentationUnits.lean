module
public import ParentDerivedRepresentationConnected
@[expose] public section

/-! Matrix units and the operator rank of a minimal central projection. -/
namespace ParentDerivedRepresentation
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 12000

variable {A : StarSubalgebra ℂ EndM} {P : EndM}

def block (A : StarSubalgebra ℂ EndM) (P : EndM) : Submodule ℂ EndM :=
  A.toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ P)

theorem positive_rank {X : EndM} (hX : Projection A X) : 0 < X.rank := by
  have h := mt Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hX.nonzero
  rw [hX.selfadjoint,hX.idempotent,idempotent_trace_rank hX.idempotent] at h
  exact Nat.pos_of_ne_zero fun hz => h (by rw [hz,Nat.cast_zero])

namespace Units
variable (s : Units A P)
theorem base : Atom A s.O := s.atom ⟨s.O,s.origin⟩
theorem d_pos : 0 < s.s.card := Finset.card_pos.mpr ⟨s.O,s.origin⟩
theorem m_pos : 0 < s.O.rank := positive_rank s.base.1
theorem ranks (i : s.s) : i.val.rank = s.O.rank := by
  have he := Matrix.trace_mul_comm (s.U i) (s.U i)ᴴ
  rw [s.front,s.back,idempotent_trace_rank (s.atom i).1.idempotent,
    idempotent_trace_rank s.base.1.idempotent] at he
  exact_mod_cast he

theorem multiplicity (hp : P*P=P) : P.rank = s.s.card * s.O.rank := by
  have he := congrArg Matrix.trace s.total
  rw [Matrix.trace_sum,idempotent_trace_rank hp] at he
  have hi (i : s.s) : i.val.trace = (s.O.rank : ℂ) := by
    rw [idempotent_trace_rank (s.atom i).1.idempotent,s.ranks]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at he
  exact_mod_cast he.symm

theorem left_adj (i : s.s) : (s.U i)ᴴ * i.val = (s.U i)ᴴ := by
  have h := congrArg Matrix.conjTranspose (s.left i)
  rwa [Matrix.conjTranspose_mul,(s.atom i).1.selfadjoint] at h

theorem right_adj (i : s.s) : s.O * (s.U i)ᴴ = (s.U i)ᴴ := by
  have h := congrArg Matrix.conjTranspose (s.right i)
  rwa [Matrix.conjTranspose_mul,s.base.1.selfadjoint] at h

theorem zero_cross (i j : s.s) (hne : i ≠ j) : (s.U i)ᴴ * s.U j = 0 := by
  calc
    _ = ((s.U i)ᴴ * i.val) * (j.val * s.U j) := by rw [s.left_adj,s.left]
    _ = (s.U i)ᴴ * ((i.val*j.val)*s.U j) := by simp only [mul_assoc]
    _ = 0 := by rw [s.orth i j hne,zero_mul,mul_zero]

def e (i j : s.s) := s.U i * (s.U j)ᴴ

theorem e_mem (i j : s.s) : s.e i j ∈ A :=
  A.mul_mem (s.mem i) (show (s.U j)ᴴ ∈ A from star_mem (s.mem j))

theorem e_diag (i : s.s) : s.e i i = i.val := s.front i
theorem e_adj (i j : s.s) : (s.e i j)ᴴ = s.e j i := by
  rw [e,e,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem e_mul (i j k l : s.s) [DecidableEq s.s] :
    s.e i j * s.e k l = if j=k then s.e i l else 0 := by
  rw [e,e,mul_assoc,← mul_assoc (s.U j)ᴴ]
  split
  · rename_i h; subst k; rw [s.back,s.right_adj]; rfl
  · rename_i h; rw [s.zero_cross j k h,zero_mul,mul_zero]

theorem e_right (i j : s.s) : s.e i j * P = s.e i j := by
  have he : s.e i j * j.val = s.e i j := by rw [e,mul_assoc,s.left_adj]
  calc
    _ = s.e i j * (j.val*P) := by rw [← mul_assoc,he]
    _ = _ := by rw [s.le,he]

theorem e_coeff (i j : s.s) (X : EndM) (hx : X ∈ A) :
    ∃ z : ℂ, i.val * X * j.val = z • s.e i j := by
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp
    (atom_scalar s.base (A.mul_mem (A.mul_mem (show (s.U i)ᴴ ∈ A from star_mem (s.mem i)) hx)
      (s.mem j)) (by rw [← mul_assoc,← mul_assoc,s.right_adj]) (by rw [mul_assoc,s.right]))
  refine ⟨z,?_⟩
  calc
    _ = s.U i * ((s.U i)ᴴ*X*s.U j) * (s.U j)ᴴ := by
      rw [← s.front i,← s.front j]; simp only [mul_assoc]
    _ = _ := by rw [← hz,mul_smul_comm,smul_mul_assoc,s.right]; rfl

theorem extract (i j k l : s.s) [DecidableEq s.s] :
    (s.U i)ᴴ * s.e k l * s.U j = if (k,l)=(i,j) then s.O else 0 := by
  rw [e,← mul_assoc,mul_assoc ((s.U i)ᴴ*s.U k)]
  by_cases hik : i=k
  · subst k
    rw [s.back]
    by_cases hlj : l=j
    · subst l; rw [s.back,s.base.1.idempotent,ite_eq_left rfl]
    · rw [s.zero_cross l j hlj,mul_zero,ite_eq_right (fun h => hlj (congrArg Prod.snd h))]
  · rw [s.zero_cross i k hik,zero_mul,ite_eq_right (fun h => hik (congrArg Prod.fst h.symm))]

theorem independent : LinearIndependent ℂ (fun a : s.s × s.s => s.e a.1 a.2) := by
  classical
  apply linearIndependent_iff'.mpr
  intro u w hw a ha
  have h := congrArg (fun X : EndM => (s.U a.1)ᴴ * X * s.U a.2) hw
  rw [Finset.mul_sum,Finset.sum_mul,mul_zero,zero_mul,Finset.sum_eq_single_of_mem a ha] at h
  · rw [mul_smul_comm,smul_mul_assoc,s.extract,ite_eq_left rfl] at h
    exact (smul_eq_zero.mp h).resolve_right s.base.1.nonzero
  · intro b _ hne
    rw [mul_smul_comm,smul_mul_assoc,s.extract,ite_eq_right hne,smul_zero]

theorem span (hp : IsMinimalCentralSectorProjection A P) :
    Submodule.span ℂ (Set.range (fun a : s.s × s.s => s.e a.1 a.2)) = block A P := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    exact ⟨s.e a.1 a.2,s.e_mem _ _,s.e_right _ _⟩
  · rintro _ ⟨X,hx,rfl⟩
    have h : X*P = P*X*P := by rw [(hp.1.central _ hx).eq,mul_assoc,hp.1.idempotent]
    have he : X*P = (∑ i : s.s, i.val)*X*(∑ i : s.s, i.val) := by rw [s.total,h]
    rw [LinearMap.mulRight_apply,he,Finset.sum_mul,Finset.sum_mul]
    apply Submodule.sum_mem
    intro i _
    rw [Finset.mul_sum]
    apply Submodule.sum_mem
    intro j _
    obtain ⟨z,hz⟩ := s.e_coeff i j X hx
    rw [hz]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i,j),rfl⟩)

theorem block_size (hp : IsMinimalCentralSectorProjection A P) :
    Module.finrank ℂ (block A P) = s.s.card ^ 2 := by
  rw [← s.span hp,finrank_span_eq_card s.independent,Fintype.card_prod,Fintype.card_coe,sq]

end Units



end
end ParentDerivedRepresentation

