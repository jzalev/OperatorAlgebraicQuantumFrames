module
public import CarrierTypesOctet
public import ParentDerivedMixed
@[expose] public section

namespace CarrierTypesLow
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedTemporal
  ParentDerivedFullCarrier MarkedSignatures CarrierTypes
open scoped Matrix BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
noncomputable section

theorem scalar_min {V : U4} {P : M} (hm : P ∈ carrier V) (hs : Pᴴ=P)
    (hi : P*P=P) (hn : P≠0)
    (ha : ∀ X ∈ carrier V, ∃ z : ℂ, P*X = z • P ∧ X*P = z • P) :
    IsMinimalCentralSectorProjection (carrier V) P ∧ size V P = 1 := by
  have hp : IsMinimalCentralSectorProjection (carrier V) P := by
    refine ⟨⟨hm,hs,hi,hn,?_⟩,?_⟩
    · intro X hX
      obtain ⟨_,hl,hr⟩ := ha X hX
      exact hl.trans hr.symm
    · intro Q hQ h
      obtain ⟨z,_,hz⟩ := ha Q hQ.mem
      have he := h.symm.trans hz
      have h1 : z • Q = Q := by
        calc
          z • Q = z • (Q*P) := by rw [h]
          _ = Q*Q := by rw [← Matrix.mul_smul,← he]
          _ = Q := hQ.idempotent
      have hu := smul_left_injective ℂ hQ.nonzero (h1.trans (one_smul ℂ Q).symm)
      exact he.trans (by rw [hu,one_smul])
  refine ⟨hp,(ParentDerivedRepresentationGeneric.scalar_iff hp).mpr ?_⟩
  intro X hX
  obtain ⟨z,hz,_⟩ := ha X hX
  exact ⟨z,hz⟩

theorem rank_id : (1:M).rank = 4 := by
  norm_num [Index,WindowIndex]

theorem single {V : U4} {d m : ℕ} (hp : IsMinimalCentralSectorProjection (carrier V) 1)
    (hr : d*m=4) (hd : size V 1 = d^2) : Shape V 1 d m := by
  classical
  refine ⟨{1},?_,by simp,by simp,?_⟩
  · intro Q
    rw [Finset.mem_singleton]
    exact ⟨fun h => h.symm ▸ hp,fun h => hp.2 Q h.1 (mul_one _)⟩
  · intro Q hq
    rw [Finset.mem_singleton] at hq
    rw [hq,hr]
    exact ⟨rank_id,hd⟩

theorem ground : Shape (1:U4) 1 1 4 := by
  have hv (a : Fin 4) : child (1:U4) a = 1 := by
    change windowBranch a * 1 * (windowBranch a)ᴴ = 1
    rw [mul_one,(windowBranch_unitary a).2]
  have hw (p : Face) : W (1:U4) p = 1 := by
    simp [W,plaquette,matrixPlaquette,hv]
  have hg (p : Face) : faceLeftGram (1:U4) p = 0 := by
    have hz : defect (1:U4) p.val.1 p.val.2 = 0 := by
      change barredUnitary (W (1:U4) p) - 1 = 0
      rw [hw,barredUnitary_one,sub_self]
    simp [faceLeftGram,hz,act_zero_superoperator]
  have hc (X : M) (hx : X ∈ carrier (1:U4)) : ∃ z : ℂ, X=z • (1:M) := by
    change Generated (1:U4) X at hx
    induction hx with
    | unit => exact ⟨1,by simp⟩
    | gram p => exact ⟨0,by simp [hg]⟩
    | add _ _ hi hj =>
      obtain ⟨z,rfl⟩ := hi
      obtain ⟨w,rfl⟩ := hj
      exact ⟨z+w,by rw [add_smul]⟩
    | smul z _ hi =>
      obtain ⟨w,rfl⟩ := hi
      exact ⟨z*w,by rw [smul_smul]⟩
    | mul _ _ hi hj =>
      obtain ⟨z,rfl⟩ := hi
      obtain ⟨w,rfl⟩ := hj
      exact ⟨z*w,by rw [Matrix.smul_mul,one_mul,smul_smul]⟩
    | adj _ hi =>
      obtain ⟨z,rfl⟩ := hi
      exact ⟨star z,by simp⟩
    | transport p _ hi => simpa only [hw,adjointAction,one_mul,Matrix.conjTranspose_one,mul_one]
       using hi
    | reverse p _ hi => simpa only [hw,adjointAction,one_mul,Matrix.conjTranspose_one,mul_one]
       using hi
  obtain ⟨hp,hs⟩ := scalar_min (V:=(1:U4)) (P:=1) (one_mem _)
      Matrix.conjTranspose_one (mul_one _) one_ne_zero (by
        intro X hX
        obtain ⟨z,hz⟩ := hc X hX
        exact ⟨z,by rw [one_mul,hz],by rw [mul_one,hz]⟩)
  exact single hp rfl hs

open ParentDerivedMixed in
theorem half : Shape V 2 1 2 := by
  classical
  have hm : P ∈ carrier V := (carrier_actions V P).mpr P_lr
  have hr : P.rank=2 := by
    have h := idempotent_trace_rank pp
    rw [P,blocks_trace,Matrix.trace_one,Matrix.trace_zero] at h
    norm_num at h
    rw [P]
    exact_mod_cast h.symm
  have hf (a : Fin 4) : receive a P = P := by
    rw [receive_apply,adjointAction,P,blocks_branch,blocks_star,blocks_mul,blocks_mul]
    have he : pauli a * (pauli a)ᴴ=1 := by
      fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        norm_num [pauli,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
    simp [he]
  have hw (p : Face) : face V p P = P := by
    rw [face_apply,adjointAction]
    change ParentDerivedMixed.W p * P * (ParentDerivedMixed.W p)ᴴ = P
    rw [W_eq,P,blocks_star,blocks_mul,blocks_mul]
    simp
  have hn : P≠0 := by intro hh;rw [hh,Matrix.rank_zero] at hr;contradiction
  obtain ⟨hp,hp1⟩ := scalar_min hm P_star pp hn (common_action V P_star pp hr hf hw)
  obtain ⟨hq,hq2⟩ := partner_two hp hr
  have hq1 : size V (1-P)=1 := (ParentDerivedRepresentationGeneric.scalar_iff hq).mpr
    ((same_type hp hr).mp ((ParentDerivedRepresentationGeneric.scalar_iff hp).mp hp1))
  have hne : P≠1-P := by
    intro he
    have hh : P*(1-P)=0 := by rw [Matrix.mul_sub,mul_one,pp,sub_self]
    rw [← he,pp] at hh
    exact hn hh
  refine ⟨{P,1-P},?_,by rw [Finset.sum_pair hne,add_sub_cancel],by simp [hne],?_⟩
  · intro Y
    rw [Finset.mem_insert,Finset.mem_singleton]
    refine ⟨?_,two_only hp hr Y⟩
    rintro (rfl|he)
    · exact hp
    · rw [he];exact hq
  · intro Y hy
    rw [Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with he|he
    · rw [he];exact ⟨hr,hp1⟩
    · rw [he];exact ⟨hq2,hq1⟩

theorem full_shape {V : U4} (h : carrier V = ⊤) : Shape V 1 4 1 := by
  have hp : IsMinimalCentralSectorProjection (carrier V) 1 := by
    refine ⟨⟨one_mem _,Matrix.conjTranspose_one,mul_one _,one_ne_zero,fun T _ => Commute.one_left T⟩,?_⟩
    intro Q hc _
    have he : Q ∈ Subalgebra.center ℂ M := by
      apply Subalgebra.mem_center_iff.mpr
      exact fun X => (hc.central X (by rw [h]; exact Set.mem_univ _)).symm.eq
    obtain ⟨z,hz⟩ := (Algebra.IsCentral.mem_center_iff (K:=ℂ)).mp he
    have hq : Q = z • (1:M) := by simpa [Algebra.algebraMap_eq_smul_one] using hz
    have hm : z • Q = Q := by
      calc
        z • Q = Q * (z • (1 : M)) := by simp
        _ = Q := by rw [← hq,hc.idempotent]
    have hz1 := smul_left_injective ℂ hc.nonzero (hm.trans (one_smul ℂ Q).symm)
    rwa [hz1,one_smul] at hq
  refine single hp rfl ?_
  have he : (carrier V).toSubalgebra.toSubmodule.map (LinearMap.mulRight ℂ (1:M)) = ⊤ := by
    apply top_unique
    intro X _
    exact ⟨X,show X ∈ carrier V by rw [h];exact Set.mem_univ _,mul_one _⟩
  rw [size,he,finrank_top,boundaryMatrix_finrank]
  rfl

theorem full : Shape ParentDerivedFullWitness.V 1 4 1 := full_shape ParentDerivedFullWitness.full



end
end CarrierTypesLow
