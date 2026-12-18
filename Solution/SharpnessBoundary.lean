module
public import Solution.SharpPushforward
@[expose] public section
/-! Why the second moment is present for positive effects. At the root
a centered pair of answers reproduces even the first operator moments
of the zero displacement but has no mass at the origin. -/
namespace PalomarChallenge.Part9Draft.SharpPushforward
open Part8Draft RecordGeometry
open scoped ComplexOrder Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

private def half : Bool → Operator (Word 0) := fun _ => Matrix.diagonal (fun _ => (1/2 : ℂ))
private def split : Bool → EventPoint := fun b => if b then Pi.single 0 1 else -Pi.single 0 1

theorem first_moments_insufficient :
    ∃ (F : Bool → Operator (Word 0)) (z : Bool → EventPoint),
      Resolution F ∧ Mean F z 0 ∧
      (∀ i, ∑ a, (z a i : ℂ) • F a = coordinateObservable 0 0 i) ∧
      region F z {0} ≠ eventProjection 0 0 {0} ∧ ¬ Second F z 0 := by
  have h : Resolution half := by
    constructor
    · intro a
      exact Matrix.PosSemidef.diagonal (fun i => by norm_num [Complex.nonneg_iff])
    · ext a b
      have e : a = b := by cases a; cases b; rfl
      subst b
      norm_num [half]
  have hm : Mean half split 0 := by
    intro η i
    simp [weight, half, split]
  have hn : region half split {0} ≠ eventProjection 0 0 {0} := by
    intro e
    have ha : (Pi.single 0 1 : EventPoint) ≠ 0 := by
      intro eq
      simpa using congrFun eq 0
    have e' := congrArg (fun A : Operator (Word 0) => A () ()) e
    simp [region, split, ha, eventProjection] at e'
    have hz : (0 : Operator (Word 0)) () () = 0 := rfl
    have ho : (1 : Operator (Word 0)) () () = 1 := Matrix.one_apply_eq _
    exact zero_ne_one (hz.symm.trans (e'.trans ho))
  refine ⟨half,split,h,hm,?_,hn,fun hs => hn ((sharp_iff h).mp ⟨hm,hs⟩ _)⟩
  intro i
  simp [half,split,coordinateObservable]

end
end PalomarChallenge.Part9Draft.SharpPushforward
