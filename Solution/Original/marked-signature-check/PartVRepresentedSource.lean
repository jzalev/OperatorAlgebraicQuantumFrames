module
public import PartVOccurrenceProducts
@[expose] public section

/-! Uniqueness of the represented action and state on the concrete source
inclusion. Extension by zero off the represented range is explicit. The
trace restriction is derived by agreement on every represented observable. -/
namespace PartVRepresentedSource
open BoundaryV2 ChallengeIV PartVSourceInclusion PartVOccurrenceProducts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem represented_action_unique (F : Matrix κ ι ℂ) (hF : Fᴴ*F=1)
    (S : Operator ι) (T : Operator κ) :
    (T*(F*Fᴴ)=T ∧ T*F=F*S) ↔ T=F*S*Fᴴ := by
  constructor
  · rintro ⟨hs,hi⟩
    calc
      T = T*(F*Fᴴ) := hs.symm
      _ = F*S*Fᴴ := by rw [← Matrix.mul_assoc,hi]
  · rintro rfl
    constructor
    · calc
        _ = F*S*(Fᴴ*F)*Fᴴ := by simp only [Matrix.mul_assoc]
        _ = F*S*Fᴴ := by rw [hF,Matrix.mul_one]
    · calc
        _ = F*S*(Fᴴ*F) := by simp only [Matrix.mul_assoc]
        _ = F*S := by rw [hF,Matrix.mul_one]

theorem represented_action_on_record (V : U4) (S : EndM) (X : M) :
    (sourceInclusion V*S*(sourceInclusion V)ᴴ)*ᵥ
        vec (closedColumn V*X*(closedColumn V)ᴴ) =
      vec (closedColumn V*act S X*(closedColumn V)ᴴ) := by
  have he : (sourceInclusion V*S*(sourceInclusion V)ᴴ)*sourceInclusion V=
      sourceInclusion V*S := by
    rw [Matrix.mul_assoc,sourceInclusion_gram,Matrix.mul_one]
  rw [← sourceInclusion_action,Matrix.mulVec_mulVec,he,
    ← Matrix.mulVec_mulVec,← vec_act,sourceInclusion_action]

theorem actual_defect_on_record (V : U4) (μ ν : Fin 4) (X : M) :
    (sourceInclusion V*defect V μ ν*(sourceInclusion V)ᴴ)*ᵥ
        vec (closedColumn V*X*(closedColumn V)ᴴ) =
      vec (closedColumn V*act (defect V μ ν) X*(closedColumn V)ᴴ) :=
  represented_action_on_record V _ X

theorem actual_corner_on_record (V : U4) (P Q X : M) :
    (sourceInclusion V*twoSided P Q*(sourceInclusion V)ᴴ)*ᵥ
        vec (closedColumn V*X*(closedColumn V)ᴴ) =
      vec (closedColumn V*(P*X*Q)*(closedColumn V)ᴴ) := by
  rw [represented_action_on_record,act_twoSided]

def restriction (F : Matrix κ ι ℂ) (R : Operator κ) : Operator ι := Fᴴ*R*F

theorem restriction_trace (F : Matrix κ ι ℂ) (R : Operator κ) (A : Operator ι) :
    (restriction F R*A).trace=(R*(F*A*Fᴴ)).trace := by
  unfold restriction
  calc
    _ = (Fᴴ*(R*F*A)).trace := by simp only [Matrix.mul_assoc]
    _ = ((R*F*A)*Fᴴ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

theorem restriction_unique (F : Matrix κ ι ℂ) (R : Operator κ) (Q : Operator ι) :
    (∀ A : Operator ι,(Q*A).trace=(R*(F*A*Fᴴ)).trace) ↔ Q=restriction F R := by
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro A
    exact (h A).trans (restriction_trace F R A).symm
  · rintro rfl
    exact restriction_trace F R

theorem restriction_positive (F : Matrix κ ι ℂ) (R : Operator κ)
    (hR : R.PosSemidef) : (restriction F R).PosSemidef :=
  hR.conjTranspose_mul_mul_same F

theorem restriction_weight (F : Matrix κ ι ℂ) (R : Operator κ) :
    (restriction F R).trace=(R*(F*Fᴴ)).trace := by
  simpa only [Matrix.mul_one] using restriction_trace F R (1:Operator ι)

theorem represented_type_resolution (V : U4) :
    ∃ s : Finset EndM,
      (∀ P, P∈s ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) ∧
      (∑ P ∈ s,sourceInclusion V*P*(sourceInclusion V)ᴴ)=
        sourceInclusion V*(sourceInclusion V)ᴴ ∧
      (∀ P∈s, (sourceInclusion V*P*(sourceInclusion V)ᴴ)ᴴ=
          sourceInclusion V*P*(sourceInclusion V)ᴴ) ∧
      (∀ P∈s, ∀ Q∈s,
        (sourceInclusion V*P*(sourceInclusion V)ᴴ)*
          (sourceInclusion V*Q*(sourceInclusion V)ᴴ)=
          if P=Q then sourceInclusion V*P*(sourceInclusion V)ᴴ else 0) := by
  obtain ⟨s,hs,h1,ho⟩ := actual_sector_resolution V
  refine ⟨s,hs,?_,?_,?_⟩
  · rw [← Matrix.sum_mul,← Matrix.mul_sum,h1,Matrix.mul_one]
  · intro P hp
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      ((hs P).mp hp).1.selfadjoint,Matrix.mul_assoc]
  · intro P hp Q hq
    have he : (sourceInclusion V*P*(sourceInclusion V)ᴴ)*
        (sourceInclusion V*Q*(sourceInclusion V)ᴴ)=
          sourceInclusion V*(P*Q)*(sourceInclusion V)ᴴ := by
      calc
        _ = sourceInclusion V*P*((sourceInclusion V)ᴴ*sourceInclusion V)*Q*
          (sourceInclusion V)ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [sourceInclusion_gram,Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [he]
    by_cases heq : P=Q
    · subst Q
      rw [((hs P).mp hp).1.idempotent,ite_eq_left rfl]
    · rw [ho P hp Q hq heq,Matrix.mul_zero,Matrix.zero_mul,ite_eq_right heq]






end
end PartVRepresentedSource
