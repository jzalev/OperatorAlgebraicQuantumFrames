module
public import ParentDerivedScalarCorner
@[expose] public section
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts CarrierTypes
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 14000


theorem phase_orthogonal {V : U4} {P : M} (hp : Pᴴ=P) (hm : P ∈ commonCommutant V)
    (h : ∀ p : Face, ∃ z : ℂ, star z*z=1 ∧ W V p * P=z • P) (a b : Fin 4) (X : M) :
    P*act (defect V a b) X*P = 0 := by
  rw [defect_apply]
  have hc : Commute (plaquette V a b) P := (commutant_membership _ _).mp hm (a,b)
  rcases lt_trichotomy a b with ha|ha|ha
  · obtain ⟨z,hz,he⟩ := h ⟨(a,b),ha⟩
    exact sandwich_zero hp hc hz he X
  · subst a
    have hi : plaquette V b b = 1 := by
      unfold plaquette matrixPlaquette
      simp only [mul_assoc,(child_unitary V b).2,mul_one]
    simp [hi,adjointAction]
  · obtain ⟨z,hz,he⟩ := h ⟨(b,a),ha⟩
    have hc' : Commute (plaquette V b a) P := (commutant_membership _ _).mp hm (b,a)
    have hd := congrArg Matrix.conjTranspose (hc'.eq.symm.trans he)
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,hp,← plaquette_reverse] at hd
    exact sandwich_zero hp hc (z:=star z) (by rw [star_star,mul_comm,hz]) hd X

theorem rank_two_forces_proper {V : U4} (h : Shape V 1 1 4) {P : M}
    (hp : IsMinimalCentralSectorProjection (commonCommutant V) P) (hr : P.rank=2)
    (hd : Module.finrank ℂ (fixedBlock V P)=P.rank^2) : hull V ≠ ⊤ := by
  have hs := hp.1.selfadjoint
  have hi := hp.1.idempotent
  have ht : P.trace=2 := by rw [idempotent_trace_rank hi,hr];norm_num
  let Q := 1 - P
  have hq : Qᴴ=Q := by simp [Q,hs]
  have hm : Q ∈ commonCommutant V := (commonCommutant V).sub_mem (one_mem _) hp.1.mem
  have hh (p : Face) : ∃ w : ℂ, star w*w=1 ∧ W V p * Q=w • Q := by
    obtain ⟨z,hz,he⟩ := scalar_corner hp hd p
    have htest := gram h p
    rw [actual_face_leftGram] at htest
    exact paired (w_unitary V p) hs hi ht ((commutant_membership _ _).mp hp.1.mem p.val)
      ((one_test _ _ _ (ne_of_lt p.property)).mp htest) hz he
  have hl : hull V ≤ swapSpace P Q := by
    apply ternaryHull_minimal _ _ _ (swap_closed hs hq)
    apply Submodule.span_le.mpr
    rintro Y ⟨⟨a,b⟩,X,rfl⟩
    let Z := act (defect V a b) X
    have h1 : P*Z*P=0 := phase_orthogonal hs hp.1.mem (scalar_corner hp hd) a b X
    have h2 : Q*Z*Q=0 := phase_orthogonal hq hm hh a b X
    change P*Z=Z*Q
    have h3 : P*Z*Q=P*Z := by rw [show Q=1-P by rfl,mul_sub,mul_one,h1,sub_zero]
    rw [show Q=1-P by rfl,sub_mul,one_mul,sub_mul,sub_eq_zero] at h2
    exact h3.symm.trans h2.symm
  intro htop
  have hn : P ∈ swapSpace P Q := hl (htop.symm ▸ Submodule.mem_top)
  change P*P=P*Q at hn
  rw [hi,show Q=1-P by rfl,mul_sub,mul_one,hi,sub_self] at hn
  exact hp.1.nonzero hn

theorem rank_four_forces_zero {V : U4} {P : M}
    (hp : IsMinimalCentralSectorProjection (commonCommutant V) P) (hr : P.rank=4)
    (hd : Module.finrank ℂ (fixedBlock V P)=P.rank^2) : hull V = ⊥ := by
  have hi := hp.1.idempotent
  have hie : P = 1 := by
    have hh : (1-P)*(1-P)=1-P := by simp [sub_mul,mul_sub,hi]
    have ht := (idempotent_trace_rank hh).symm
    rw [Matrix.trace_sub,Matrix.trace_one,idempotent_trace_rank hi,hr] at ht
    norm_num [Index,WindowIndex] at ht
    exact (sub_eq_zero.mp (matrix_zero ht)).symm
  apply (zero_bimodule_iff_scalar_faces V).mpr
  intro p
  obtain ⟨z,hz,he⟩ := scalar_corner hp hd p
  rw [hie,mul_one] at he
  exact ⟨z,hz,he⟩



end
end ParentDerivedScalar

