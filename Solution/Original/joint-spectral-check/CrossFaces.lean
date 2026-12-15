module
public import FaceCenter
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

abbrev hull (V : U4) := completeDefectBimodule (allDefects V)

def Cross (V : U4) (P Q : M) : Prop :=
  ∀ X : M, X ∈ hull V ↔ X = P*X*Q + Q*X*P

theorem corner_phase (V : U4) (P : M) (hs : Pᴴ=P) (hn : P ≠ 0)
    (h : ∀ X ∈ hull V, P * X * P = 0) (a b : Fin 4) :
    ∃ z : ℂ, star z * z = 1 ∧ plaquette V a b * P = z • P := by
  have hc (X : M) : Commute (plaquette V a b) (P*X*P) := by
    apply (commutant_membership V _).1 _ (a,b)
    rw [seed_annihilator]
    intro Z hZ
    unfold hilbertSchmidtPair
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hs,
      Matrix.mul_assoc P, Matrix.trace_mul_comm P, Matrix.mul_assoc, Matrix.mul_assoc]
    have hzero := h Z (defectSeed_le_completeDefectBimodule _ hZ)
    rw [Matrix.mul_assoc] at hzero
    rw [hzero,Matrix.mul_zero,Matrix.trace_zero]
  have he (X : M) : (plaquette V a b * P) * X * P = P * X * (P * plaquette V a b) := by
    simpa only [Matrix.mul_assoc] using (hc X).eq
  obtain ⟨i,j,hij⟩ : ∃ i j, P i j ≠ 0 := by
    by_contra! hh
    exact hn (by ext i j; exact hh i j)
  let z := (P * plaquette V a b) i j / P i j
  have hz : plaquette V a b * P = z • P := by
    ext u v
    have hh := congrArg (fun A : M => A u j) (he (Matrix.single v i 1))
    rw [Matrix.smul_apply,smul_eq_mul]
    unfold z
    rw [div_mul_eq_mul_div,eq_div_iff hij,mul_comm _ (P u v)]
    simpa [Matrix.mul_apply,Matrix.single_apply,ite_and,Finset.sum_ite_irrel] using hh
  refine ⟨z,?_,hz⟩
  have h1 : Pᴴ*P ≠ 0 := by
    simpa using hn
  have hw := congrArg (fun A : M => Aᴴ*A) hz
  change (plaquette V a b * P)ᴴ * (plaquette V a b * P) = (z • P)ᴴ * (z • P) at hw
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (plaquette V a b)ᴴ,
    (plaquette_unitary V a b).1, Matrix.one_mul, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul] at hw
  exact (smul_left_injective ℂ h1) (hw.symm.trans (one_smul ℂ _).symm)

theorem cross_phases (V : U4) (P Q : M) (hs : Pᴴ=P) (ht : Qᴴ=Q)
    (hn : P ≠ 0) (hm : Q ≠ 0) (hpq : P*Q=0) (hqp : Q*P=0) (hsum : P+Q=1)
    (h : Cross V P Q) (a b : Fin 4) :
    ∃ z w : ℂ, star z * z = 1 ∧ star w * w = 1 ∧ plaquette V a b = z • P + w • Q := by
  have hp (X : M) (hx : X ∈ hull V) : P * X * P = 0 := by
    rw [(h X).1 hx, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc P (Q*X),
      ← Matrix.mul_assoc P Q, hpq]
    simp only [Matrix.zero_mul,add_zero,Matrix.mul_assoc,hqp,Matrix.mul_zero]
  have hq (X : M) (hx : X ∈ hull V) : Q * X * Q = 0 := by
    rw [(h X).1 hx, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc Q (P*X),
      ← Matrix.mul_assoc Q P, hqp]
    simp only [Matrix.zero_mul,zero_add,Matrix.mul_assoc,hpq,Matrix.mul_zero]
  obtain ⟨z,hz,he⟩ := corner_phase V P hs hn hp a b
  obtain ⟨w,hw,hf⟩ := corner_phase V Q ht hm hq a b
  exact ⟨z,w,hz,hw,by rw [← he, ← hf, ← Matrix.mul_add, hsum, Matrix.mul_one]⟩

theorem scalar_unique_on (P Q : M) (hn : P ≠ 0) (hm : Q ≠ 0)
    (hp : P*P=P) (hq : Q*Q=Q) (hpq : P*Q=0) (hqp : Q*P=0)
    (x y : ℂ) (h : Scalar (x • P + y • Q)) : x = y := by
  obtain ⟨z,hz⟩ := h
  have h1 := congrArg (fun A : M => A*P) hz
  have h2 := congrArg (fun A : M => A*Q) hz
  simp only [Matrix.add_mul,Matrix.smul_mul,hp,hq,hpq,hqp,Matrix.one_mul,
    smul_zero,zero_add,add_zero] at h1 h2
  exact (smul_left_injective ℂ hn h1).trans (smul_left_injective ℂ hm h2).symm

theorem cross_gram (V : U4) (P Q : M) (hs : Pᴴ=P) (ht : Qᴴ=Q) (hsum : P+Q=1)
    (a b : Fin 4) (z w : ℂ) (hz : star z * z = 1) (hw : star w * w = 1)
    (he : plaquette V a b = z • P + w • Q) :
    let d := star (z-w)*(z-w)
    sampleLeftGram (defect V a b) = (Q.trace*d) • P + (P.trace*d) • Q := by
  have t : Matrix.trace (1:M) = (4:ℂ) := by norm_num [Matrix.trace, Fintype.card_prod]
  have htr : P.trace + Q.trace = 4 := by rw [← Matrix.trace_add, hsum,t]
  rw [gram_formula, he, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul,hs,ht, ← hsum]
  dsimp only
  simp only [Matrix.trace_add,Matrix.trace_smul, smul_eq_mul,smul_add,smul_smul,star_sub]
  have h1 : (8:ℂ) - (star z * P.trace + star w * Q.trace)*z -
      (z*P.trace+w*Q.trace)*star z = Q.trace*((star z-star w)*(z-w)) := by
    linear_combination -2*htr - (2*P.trace+Q.trace)*hz - Q.trace*hw
  have h2 : (8:ℂ) - (star z * P.trace + star w * Q.trace)*w -
      (z*P.trace+w*Q.trace)*star w = P.trace*((star z-star w)*(z-w)) := by
    linear_combination -2*htr - P.trace*hz - (2*Q.trace+P.trace)*hw
  rw [← h1,← h2]
  module

theorem equal_traces (P Q : M) (hn : P ≠ 0) (hm : Q ≠ 0)
    (hp : P*P=P) (hq : Q*Q=Q) (hpq : P*Q=0) (hqp : Q*P=0) (hsum : P+Q=1)
    (d : ℂ) (hd : d ≠ 0)
    (h : let A := (Q.trace*d) • P + (P.trace*d) • Q
         Scalar ((A - (A.trace/4) • (1:M)) * (A - (A.trace/4) • (1:M)))) :
    P.trace = 2 ∧ Q.trace = 2 := by
  have ht : P.trace + Q.trace = 4 := by
    rw [← Matrix.trace_add, hsum]
    norm_num [Matrix.trace,Fintype.card_prod]
  let m := ((Q.trace*d) • P + (P.trace*d) • Q).trace / 4
  have ht' : m = (P.trace*Q.trace*d)/2 := by
    simp only [m, Matrix.trace_add,Matrix.trace_smul, smul_eq_mul]
    ring
  have he : (Q.trace*d) • P + (P.trace*d) • Q - m • (1:M) =
      (Q.trace*d-m) • P + (P.trace*d-m) • Q := by rw [← hsum]; module
  dsimp only at h
  rw [he] at h
  simp only [Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul, Matrix.mul_smul,smul_smul,
    hp,hq,hpq,hqp,smul_zero,add_zero,zero_add] at h
  have heq := scalar_unique_on P Q hn hm hp hq hpq hqp _ _ h
  rw [ht'] at heq
  have heq' : (Q.trace-P.trace)^3 * d^2 = 0 := by
    linear_combination 4*heq + (Q.trace-P.trace)*(P.trace+Q.trace)*d^2*ht
  have heq'' := sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp heq').resolve_right (pow_ne_zero _ hd)))
  constructor
  · linear_combination ht/2 - heq''/2
  · linear_combination ht/2 + heq''/2

end
end ActualJointSpectrum
