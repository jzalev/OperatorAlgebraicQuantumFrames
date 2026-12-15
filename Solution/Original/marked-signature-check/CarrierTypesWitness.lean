module
public import CarrierTypesBound
@[expose] public section

/-! Sufficient criteria applied below to actual parent windows. -/
namespace CarrierTypes
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedFullCarrier
open scoped Matrix BigOperators Kronecker

theorem abelian {V : U4} {n m : ℕ} (hs : Shape V n 1 m) {X Y : M}
    (hx : X ∈ carrier V) (hy : Y ∈ carrier V) : Commute X Y := by
  obtain ⟨s,hm,h1,_,hr⟩ := hs
  have he (P : M) (hp : P ∈ s) : P*(X*Y) = P*(Y*X) := by
    have hf : ScalarPart V P :=
      (ParentDerivedRepresentationGeneric.scalar_iff ((hm P).mp hp)).mp (hr P hp).2
    obtain ⟨z,hz⟩ := hf X hx
    obtain ⟨w,hw⟩ := hf Y hy
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hz,hw,Matrix.smul_mul,Matrix.smul_mul,hz,hw,
      smul_comm]
  have h := Finset.sum_congr (s₁:=s) rfl he
  rw [← Finset.sum_mul,← Finset.sum_mul,h1,one_mul,one_mul] at h
  exact h

theorem one_center {V : U4} {d m : ℕ} (hs : Shape V 1 d m) {P : M}
    (hp : IsCentralSectorProjection (carrier V) P) : P=1 := by
  obtain ⟨s,hm,h1,hc,_⟩ := hs
  obtain ⟨Q,hq⟩ := Finset.card_eq_one.mp hc
  rw [hq,Finset.sum_singleton] at h1
  have hh := (hm Q).mp (by simp [hq])
  exact (hh.2 P hp (by rw [h1,mul_one])).trans h1

theorem pair_factor {V : U4} {P X Y : M} (hp : IsCentralSectorProjection (carrier V) P)
    (hn : P ≠ 1) (hx : X ∈ carrier V) (hy : Y ∈ carrier V) (hne : ¬Commute X Y) :
    Shape V 2 2 1 := by
  rcases six_candidates V with h | h | h | h | h | h
  · exact (hn (one_center h hp)).elim
  · exact (hn (one_center h hp)).elim
  · exact (hn (one_center h hp)).elim
  · exact (hne (abelian h hx hy)).elim
  · exact h
  · exact (hne (abelian h hx hy)).elim

theorem central_sign {V : U4} {Z : M}
    (hz : Zᴴ=Z) (hg : ∀ p, Commute Z (faceLeftGram V p))
    (hs : ∀ p, Commute Z (W V p) ∨ Z * W V p = -(W V p * Z))
    (X : M) (hx : X ∈ carrier V) : Commute Z X := by
  have cn {Y T : M} (hc : Commute Z Y) (ht : Commute Z T ∨ Z*T=-(T*Z)) :
      Commute Z (adjointAction T Y) ∧ Commute Z (adjointAction Tᴴ Y) := by
    rcases ht with h|h
    · have h' := congrArg Matrix.conjTranspose h.eq
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hz] at h'
      have hd : Commute Z Tᴴ := h'.symm
      exact ⟨(h.mul_right hc).mul_right hd,by
        rw [adjointAction,Matrix.conjTranspose_conjTranspose];exact (hd.mul_right hc).mul_right h⟩
    · have h' := congrArg Matrix.conjTranspose h
      rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,hz] at h'
      have hh {A B : M} (hc1 : Z*A=-(A*Z)) (hc2 : B*Z=-(Z*B)) :
          Commute Z (A*Y*B) := by
        change Z*(A*Y*B)=A*Y*B*Z
        rw [← Matrix.mul_assoc,← Matrix.mul_assoc,hc1,neg_mul,neg_mul,Matrix.mul_assoc A Z Y,
          hc.eq,← Matrix.mul_assoc A Y Z,Matrix.mul_assoc (A*Y) Z B,Matrix.mul_assoc (A*Y) B Z,
          hc2,Matrix.mul_neg]
      exact ⟨hh h h', by
        rw [adjointAction,Matrix.conjTranspose_conjTranspose]
        exact hh (by rw [h',neg_neg]) (by rw [h,neg_neg])⟩
  change Generated V X at hx
  induction hx with
  | unit => exact Commute.one_right Z
  | gram p => exact hg p
  | add _ _ ha hb => exact ha.add_right hb
  | smul z _ ha => exact ha.smul_right z
  | mul _ _ ha hb => exact ha.mul_right hb
  | adj _ ha =>
    have h := congrArg Matrix.conjTranspose ha.eq
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hz] at h
    exact h.symm
  | transport p _ ha => exact (cn ha (hs p)).1
  | reverse p _ ha => exact (cn ha (hs p)).2

theorem central_split {V : U4} {Z : M} (hm : Z ∈ carrier V)
    (hz : Zᴴ=Z) (ht : Z.trace=0) (hi : Z*Z=(3:ℂ) • (1:M))
    (hc : ∀ X ∈ carrier V, Commute Z X) :
    ∃ P, IsCentralSectorProjection (carrier V) P ∧ P≠1 := by
  let c : ℂ := ((Real.sqrt 3:ℝ):ℂ)⁻¹
  have hc1 : star c = c := by simp [c]
  have hc2 : c*c*3=1 := by
    have h : ((Real.sqrt 3:ℝ):ℂ)*((Real.sqrt 3:ℝ):ℂ) = 3 := by
      exact_mod_cast Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    rw [show c*c=(((Real.sqrt 3:ℝ):ℂ)*((Real.sqrt 3:ℝ):ℂ))⁻¹ by simp [c],h]
    norm_num
  let J := c • Z
  have hi' : J*J=1 := by
    rw [show J = c • Z from rfl,Matrix.smul_mul,Matrix.mul_smul,hi,smul_smul,smul_smul,
      hc2,one_smul]
  let P : M := (2:ℂ)⁻¹ • (1+J)
  have tp : P.trace=2 := by
    simp [P,J,Matrix.trace_smul,Matrix.trace_one,ht]
    norm_num
  refine ⟨P,⟨(carrier V).smul_mem (add_mem (one_mem _) ((carrier V).smul_mem hm c)) _,?_,?_,?_,?_⟩,?_⟩
  · simp [P,J,hz,hc1]
  · rw [show P = (2:ℂ)⁻¹ • (1+J) from rfl,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,
      one_mul,Matrix.mul_add,mul_one,hi',add_comm J 1,smul_smul,← two_smul ℂ (1+J),smul_smul]
    norm_num
  · intro h
    rw [h,Matrix.trace_zero] at tp
    norm_num at tp
  · intro X hx
    exact ((Commute.one_left X).add_left ((hc X hx).smul_left c)).smul_left _
  · intro h
    rw [h,Matrix.trace_one] at tp
    norm_num [Index,WindowIndex] at tp



end
end CarrierTypes
