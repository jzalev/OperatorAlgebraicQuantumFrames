module
public import WindowSymmetryBound
public import ParentDerivedActiveResolution
public import OrderedCorners
@[expose] public section
namespace RectangleTest
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral ParentDerivedFullCarrier
  ParentDerivedScalar ParentDerivedActiveResolution CarrierTypes
open scoped Matrix BigOperators Classical ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

theorem product_ne_zero (P Q : M) (hp : P.rank = 3) (hq : Q.rank = 2) :
    Q * P ≠ 0 := by
  intro h
  have ht := Matrix.rank_mul_ge Q P
  rw [h, Matrix.rank_zero,hp,hq] at ht
  norm_num [Index,WindowIndex] at ht

theorem split_obstruction (P E : M) (hp : P.rank = 3) (ps : Pᴴ = P)
    (he : E.rank = 2) (es : Eᴴ = E) (ei : E * E = E) :
    ¬ ∃ z : ℂ, P * E * P = z • P := by
  rintro ⟨z,h⟩
  by_cases hz : z = 0
  · rw [hz,zero_smul] at h
    have hn : (E*P)ᴴ * (E*P) = 0 := by
      rw [Matrix.conjTranspose_mul,es,ps,← Matrix.mul_assoc,Matrix.mul_assoc P E E,ei,h]
    exact product_ne_zero P E hp he (Matrix.conjTranspose_mul_self_eq_zero.mp hn)
  · have ht := (Matrix.rank_mul_le_left (P*E) P).trans (Matrix.rank_mul_le_right P E)
    rw [h, Matrix.rank_smul_of_mem_nonZeroDivisors P (mem_nonZeroDivisors_of_ne_zero hz),
      hp, he] at ht
    omega

theorem active_trace_zero {V : U4} (hs : Shape V 1 1 4) (X : M)
    (hx : act (activeSupport V) X = X) : X.trace = 0 := by
  have hz : T V * activeSupport V = 0 := by
    unfold activeSupport
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro P hp
    have h := (ParentDerivedScalar.exact_active hs P).mp ((mem_active V P).mp hp)
    exact distinctMinimalCentralSectors_mul_zero (ParentDerivedScalar.minimal hs) h.1 (Ne.symm h.2)
  have hzero : act (T V) X = 0 := by
    rw [← hx, ← act_composition, hz]
    ext r s
    simp [act]
  have hi : (1:M) ∈ commonCommutantSpace V := (commonCommutant V).one_mem
  simpa only [hilbertSchmidtPair,Matrix.conjTranspose_one,one_mul] using
    ParentDerivedScalar.orthogonal V X 1 hzero hi

theorem scalar_obstruction {V : U4} (hs : Shape V 1 1 4) (P Q : M)
    (hp : P.rank = 3) (hq : Q.rank = 2) (ps : Pᴴ=P) (qs : Qᴴ=Q)
    (pi : P*P=P) (qi : Q*Q=Q) :
    ¬ ∀ X : M, act (activeSupport V) (P*X*Q) = P*X*Q := by
  intro hh
  have h := active_trace_zero hs _ (hh 1)
  rw [Matrix.mul_one] at h
  have hn : ((Q*P)ᴴ*(Q*P)).trace = 0 := by
    rw [Matrix.conjTranspose_mul,qs,ps,← Matrix.mul_assoc,Matrix.mul_assoc P Q Q,qi,
      Matrix.trace_mul_comm,← Matrix.mul_assoc,pi,h]
  exact product_ne_zero P Q hp hq (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hn)

/-- A complete 3-by-2 rectangle in the active window necessarily sees a
non-scalar compression of a left spectral projection of an actual face. -/
theorem active_rectangle (V : U4) (P Q : M) (hp : P.rank = 3) (hq : Q.rank = 2)
    (ps : Pᴴ=P) (qs : Qᴴ=Q) (pi : P*P=P) (qi : Q*Q=Q)
    (ha : ∀ X : M, act (activeSupport V) (P*X*Q) = P*X*Q) :
    ∃ (p : Face) (i : labels V p), ((res V p).proj i).rank = 2 ∧
      ¬ ∃ z : ℂ, P * (res V p).proj i * P = z • P := by
  have hh : ¬ ∀ p : Face, Scalar (faceLeftGram V p) := by
    intro he
    exact scalar_obstruction ((shape_iff V).mpr ((primary_iff V).mp he)) P Q hp hq ps qs pi qi ha
  push Not at hh
  obtain ⟨p,hp'⟩ := hh
  have hw : splitFace V p.val.1 p.val.2 = true := by
    exact decide_eq_true (show ¬Scalar (sampleLeftGram (defect V p.val.1 p.val.2)) from hp')
  have hcard : Fintype.card (labels V p) = 2 := by rw [card_res]; simp only [parts,hw,ite_true]
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card (labels V p) by omega)
  have hei : ((res V p).proj i).rank = 2 := by simp [rank_res,width,hw]
  exact ⟨p,i,hei,split_obstruction P _ hp ps hei ((res V p).selfadjoint i)
    (by simpa only [ite_true] using (res V p).orthogonal i i)⟩

/-- No direct 3 by 2 window has both complete active support and scalar
left compressions of the ordered face projections. -/
theorem direct_test (V : U4) (P Q : M) (hp : P.rank = 3) (hq : Q.rank = 2)
    (ps : Pᴴ=P) (qs : Qᴴ=Q) (pi : P*P=P) (qi : Q*Q=Q) :
    (∃ X : M, act (activeSupport V) (P*X*Q) ≠ P*X*Q) ∨
      (∃ (p : Face) (i : labels V p), ((res V p).proj i).rank = 2 ∧
        ¬ ∃ z : ℂ, P * (res V p).proj i * P = z • P) := by
  by_cases ha : ∀ X : M, act (activeSupport V) (P*X*Q) = P*X*Q
  · exact Or.inr (active_rectangle V P Q hp hq ps qs pi qi ha)
  · exact Or.inl (not_forall.mp ha)

end
end RectangleTest
