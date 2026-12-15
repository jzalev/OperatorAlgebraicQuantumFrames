module
public import ParentDerivedProductAnti
public import ParentDerivedProductAxis
@[expose] public section
/-! Full product hull forces multiplicity four on every minimal
central sector. The inactive character is the identity slot. -/
namespace ParentDerivedProduct
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open ParentDerivedActiveResolution
variable {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v)

theorem all_faces (i j : F) :
    barredUnitary (plaquette (direction hu hv) i j) * S 0 = S 0 := by
  rcases lt_trichotomy i j with he|he|he
  · exact (fixes hu hv ⟨(i,j),he⟩).1
  · subst j
    have hi := (child_unitary (direction hu hv) i).2
    simp only [plaquette,matrixPlaquette,mul_assoc,hi,mul_one,barredUnitary_one,one_mul]
  · have h : S 0 * barredUnitary (plaquette (direction hu hv) j i) = S 0 :=
      (fixes hu hv ⟨(j,i),he⟩).2
    have hh := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul,S_star,barredUnitary_adjoint,← plaquette_reverse] at hh

theorem character_rank (hfull : hull (direction hu hv) = ⊤)
    {P : EndM} (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra (direction hu hv)) P)
    (hd : degree (direction hu hv) P = 1) : P.rank = 4 := by
  have hn : ¬8 ≤ P.rank := by
    intro h
    obtain ⟨a,ha,hc⟩ := common_axis hu hv hp h hd
    exact odd a ha (all_faces hu hv) hc hfull
  have h₁ := rank_divides hu hv hp.1.mem hp.1.idempotent
  have h₂ := positive_rank (A:=actualSectorAlgebra (direction hu hv))
    ⟨hp.1.mem,hp.1.selfadjoint,hp.1.idempotent,hp.1.nonzero⟩
  omega

theorem full_rank (hfull : hull (direction hu hv) = ⊤) :
    (ParentDerivedScalar.T (direction hu hv)).rank = 4 ∧
    (activeSupport (direction hu hv)).rank = 12 := by
  have hi := minimal hu hv
  have ht := character_rank hu hv hfull hi
    (inactive_degree ⟨hi,ParentDerivedScalar.vanish_right _⟩)
  refine ⟨ht,?_⟩
  have hs := sizes hu hv
  rw [← ParentDerivedScalar.rank_fixed,ht] at hs
  omega

theorem active_bound {P : EndM} (hp : Active (direction hu hv) P) :
    P.rank ≤ 12 := by
  have ht := ((supported_type _ _).mp ((mem_active _ _).mpr hp)).2
  exact (congrArg Matrix.rank ht.symm).le.trans
    ((Matrix.rank_mul_le_left _ _).trans (size_bound hu hv))

theorem multiplicity_four (hfull : hull (direction hu hv) = ⊤)
    {P : EndM} (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra (direction hu hv)) P) :
    multiplicity (direction hu hv) P = 4 := by
  obtain ⟨hd,hm,hr,_⟩ := (represented hp).1
  by_cases he : degree (direction hu hv) P = 1
  · rw [he,one_mul] at hr
    exact hr.symm.trans (character_rank hu hv hfull hp he)
  · have ha : Active (direction hu hv) P := by
      refine ⟨hp,?_⟩
      by_contra! h
      exact he (inactive_degree ⟨hp,h⟩)
    have hb := active_bound hu hv ha
    have hf := four_divides hu hv hp
    have h2 := Nat.mul_le_mul_right (multiplicity (direction hu hv) P)
       (show 2 ≤ degree (direction hu hv) P by omega)
    omega

theorem full_selected (hfull : hull (direction hu hv) = ⊤)
    (d m : ℕ) (hn : activeCount (direction hu hv) d m ≠ 0) :
    (d = 1 ∨ d = 2 ∨ d = 3) ∧ m=4 := by
  rw [← exact_card] at hn
  obtain ⟨P,hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
  obtain ⟨ha,ht⟩ := (mem_selected _ _ _ _).mp hp
  have hm := ((determined ha.1 _ _).mp ht).2.trans (multiplicity_four hu hv hfull ha.1)
  have hr := active_bound hu hv ha
  have hd := ht.1
  rw [ht.2.2.1,hm] at hr
  exact ⟨by omega,hm⟩




end
end ParentDerivedProduct

