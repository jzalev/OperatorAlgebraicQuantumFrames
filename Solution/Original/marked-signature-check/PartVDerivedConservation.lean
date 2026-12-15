module
public import PartVIncidentInteraction
public import Mathlib.Logic.Relation
@[expose] public section

/-! Derive every diagonal type-weight conservation law from the nonzero
components of the actual step. No conservation weights or zero-balance
equation are supplied as a hypothesis. -/
namespace PartVDerivedConservation
open BoundaryV2 ChallengeIV PartVInteractionBalance
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι α β : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def edge (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) : Sum α β → Sum α β → Prop
  | Sum.inl a,Sum.inr b => block P Q U b a≠0
  | _,_ => False

def linked (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) := Relation.EqvGen (edge P Q U)

def weights (nMinus : α → ℂ) (nPlus : β → ℂ) : Sum α β → ℂ
  | Sum.inl a => nMinus a
  | Sum.inr b => nPlus b

theorem conserved_iff_linked_constant
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (nMinus : α → ℂ) (nPlus : β → ℂ) :
    adjointAction (U:Operator ι)ᴴ (weighted Q nPlus)=weighted P nMinus ↔
      ∀ x y,linked P Q (U:Operator ι) x y →
        weights nMinus nPlus x=weights nMinus nPlus y := by
  rw [conserved_iff_block_selection P Q hP hQ U]
  constructor
  · intro h
    have he : ∀ x y,edge P Q (U:Operator ι) x y →
        weights nMinus nPlus x=weights nMinus nPlus y := by
      intro x y
      cases x with
      | inl a =>
          cases y with
          | inl a' => exact False.elim
          | inr b =>
              intro hn
              have hz : nPlus b-nMinus a=0 := (smul_eq_zero.mp (h b a)).resolve_right hn
              exact (sub_eq_zero.mp hz).symm
      | inr b => cases y <;> exact False.elim
    intro x y hxy
    induction hxy with
    | rel x y h => exact he x y h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2
  · intro h b a
    by_cases hz : block P Q (U:Operator ι) b a=0
    · simp [hz]
    · have he := h (Sum.inl a) (Sum.inr b) (Relation.EqvGen.rel _ _ hz)
      change nMinus a=nPlus b at he
      rw [he,sub_self,zero_smul]

def componentWeight (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (U : Operator ι) (v z : Sum α β) : ℂ := by
  classical
  exact if linked P Q U z v then 1 else 0

theorem component_conserved
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (v : Sum α β) :
    adjointAction (U:Operator ι)ᴴ
      (weighted Q (fun b => componentWeight P Q (U:Operator ι) v (Sum.inr b)))=
      weighted P (fun a => componentWeight P Q (U:Operator ι) v (Sum.inl a)) := by
  classical
  apply (conserved_iff_linked_constant P Q hP hQ U _ _).mpr
  intro x y hxy
  have he : linked P Q (U:Operator ι) x v ↔ linked P Q (U:Operator ι) y v :=
    ⟨fun hx => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hxy) hx,
      fun hy => Relation.EqvGen.trans _ _ _ hxy hy⟩
  have hw (z : Sum α β) :
      weights (fun a => componentWeight P Q (U:Operator ι) v (Sum.inl a))
        (fun b => componentWeight P Q (U:Operator ι) v (Sum.inr b)) z=
      componentWeight P Q (U:Operator ι) v z := by cases z <;> rfl
  rw [hw,hw]
  simp only [componentWeight,he]

theorem component_density_balance
    (P : ProjectionResolution α ι) (Q : ProjectionResolution β ι)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup ι ℂ)
    (R : Operator ι) (v : Sum α β) :
    (adjointAction (U:Operator ι) R*
      weighted Q (fun b => componentWeight P Q (U:Operator ι) v (Sum.inr b))).trace-
      (R*weighted P (fun a => componentWeight P Q (U:Operator ι) v (Sum.inl a))).trace=0 := by
  rw [PartVRegionalResponse.observable_change,component_conserved P Q hP hQ U,
    sub_self,Matrix.mul_zero,Matrix.trace_zero]




end
end PartVDerivedConservation
