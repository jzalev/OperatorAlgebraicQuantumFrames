module
public import ParentDerivedOppositeSectors
@[expose] public section
/-! Seven active scalar characters, each repeated twice. The eight
minimal projectors follow from the same parent and the six complex face maps. -/
namespace ParentDerivedOpposite
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

local notation "R" => ParentDerivedCycle.T

theorem silent (a : F × Bool) : (∀ p : Face, P a * faceD V p = 0) ↔ a = (0,false) := by
  have test (p : Face) : P a * faceD V p = 0 ↔ barredUnitary (W V p) * P a = P a := by
    rw [((minimal a).1.central _ (faceD_mem V p)).eq]
    change (barredUnitary (W V p)-1)*P a = 0 ↔ _
    rw [sub_mul,one_mul,sub_eq_zero]
  simp only [test]
  constructor
  · intro h
    have h12 : barredUnitary (plaquette V 1 2) * P a = P a := h ⟨(1,2),by decide⟩
    have h13 : barredUnitary (plaquette V 1 3) * P a = P a := h ⟨(1,3),by decide⟩
    have h01 : barredUnitary (plaquette V 0 1) * P a = P a := h ⟨(0,1),by decide⟩
    rw [edge₁₂,phases_disappear _ (by simp),← Tcoord,axis_action] at h12
    rw [edge₁₃,phases_disappear _ (by simp),← Tcoord,axis_action] at h13
    rw [primary 1 (by decide),phases_disappear _ (by simp),← barredUnitary_mul,← Tcoord,
      mul_assoc,axis_action,mul_smul_comm] at h01
    change χ a.1 (rotateIndex 1) • (H * P a) = _ at h01
    rw [sign_action,smul_smul] at h01
    have e1 := smul_left_injective ℂ (nonzero a) (h12.trans (one_smul ℂ _).symm)
    have e2 := smul_left_injective ℂ (nonzero a) (h13.trans (one_smul ℂ _).symm)
    have e3 := smul_left_injective ℂ (nonzero a) (h01.trans (one_smul ℂ _).symm)
    obtain ⟨i,b⟩ := a
    fin_cases i <;> cases b <;> first | rfl | (solve | norm_num [χ] at e1) | (solve | norm_num [χ] at e2) | (solve | norm_num [χ,rotateIndex,sign] at e3)
  · rintro rfl p
    obtain ⟨i,he|he⟩ := acts p
    · rw [he,axis_action];simp [χ]
    · rw [he,mul_assoc,axis_action,mul_smul_comm,sign_action];simp [χ,sign]

theorem active (X : EndM) : Active V X ↔ ∃ a : F × Bool, a ≠ (0,false) ∧ X = P a := by
  constructor
  · rintro ⟨hx,p,hp⟩
    obtain ⟨a,rfl⟩ := (exact_minimals _).mp hx
    exact ⟨a,fun he => hp ((silent a).mpr he p),rfl⟩
  · rintro ⟨a,hne,rfl⟩
    refine ⟨minimal a,?_⟩
    by_contra! h
    exact hne ((silent a).mp h)

theorem counts : Set.ncard {X : EndM | Active V X} = 7 := by
  have he : {X : EndM | Active V X} = P '' {a : F × Bool | a ≠ (0,false)} := by
    ext X
    simp only [Set.mem_ofPred_eq,active,Set.mem_image,eq_comm (a:=X)]
  rw [he,Set.ncard_image_of_injective _ injective]
  have hh : {a : F × Bool | a ≠ (0,false)} =
      ((Finset.univ.erase ((0:F),false) : Finset (F × Bool)) : Set (F × Bool)) := by
    ext a
    simp
  rw [hh,Set.ncard_coe_finset]
  decide

theorem table (d m : ℕ) :
    activeCount V d m = if d=1 ∧ m=2 then 7 else 0 := by
  rw [← active_exact]
  have h (X : EndM) (hx : Active V X) : TypeOf V X d m ↔ d=1 ∧ m=2 := by
    obtain ⟨a,_,rfl⟩ := (active _).mp hx
    obtain ⟨hd,hm⟩ := (determined (minimal a) _ _).mp (type a)
    rw [determined (minimal a),← hd,← hm]
  by_cases he : d=1 ∧ m=2
  · have hs : {X : EndM | Active V X ∧ TypeOf V X d m} = {X : EndM | Active V X} :=
      Set.ext fun X => ⟨fun hx => hx.1,fun hx => ⟨hx,(h X hx).mpr he⟩⟩
    rw [hs,counts,ite_eq_left he]
  · have hs : {X : EndM | Active V X ∧ TypeOf V X d m} = ∅ :=
      Set.eq_empty_of_forall_notMem fun X hx => he ((h X hx.1).mp hx.2)
    rw [hs,Set.ncard_empty,ite_eq_right he]

theorem full_hull : hull V = ⊤ := by
  let X := P (1,false)
  have ha : Active V X := (active _).mpr ⟨(1,false),by decide,rfl⟩
  have hn : hull V ≠ ⊥ := by
    intro h
    obtain ⟨p,hp⟩ := ha.2
    obtain ⟨z,hz,he⟩ := (zero_bimodule_iff_scalar_faces V).mp h p
    exact hp (by rw [faceD,defect,he,phases_disappear z hz,barredUnitary_one,sub_self,mul_zero])
  have hr : X.rank = 2 := rankP _
  by_contra h
  rcases proper_dichotomy V hn h with ⟨_,Y,hY,he⟩ | ⟨_,Y,Z,hY,hZ,_,_,he⟩
  · rw [← (he X).mp ha,hr] at hY; contradiction
  · rcases (he X).mp ha with hy|hz
    · rw [← hy,hr] at hY;contradiction
    · rw [← hz,hr] at hZ;contradiction



end
end ParentDerivedOpposite

