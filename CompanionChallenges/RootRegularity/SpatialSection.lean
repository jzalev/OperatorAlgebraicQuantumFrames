module
public import Solution.WindowGeometry
@[expose] public section

/-!
At one common prefix, compare the two suffixes xy and yz in the ordered
arc construction. Each spatial coordinate difference is nonzero throughout
the arc. These are labelled events, independent of the choice of input state.
-/
namespace OAQF.SpatialSection
open PalomarChallenge PalomarChallenge.Part8Draft PalomarChallenge.Part9Draft
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (p : ArcFamily.Arc)

theorem self_inverse (a : Fin 4) :
    (ArcFamily.transport p a)⁻¹ = ArcFamily.transport p a := by
  apply Matrix.inv_eq_left_inv
  have ha := p.ha.ne'
  have hc := p.circle
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [ArcFamily.transport, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] <;>
    field_simp <;> nlinarith

theorem two_letters (k : ℕ) (h : Word k) (a b : Fin 4) :
    (ArcFamily.geometry p).events k h 2 (((),a),b) =
      Pi.single a 1 + ArcFamily.transport p a *ᵥ Pi.single b 1 := by
  let T : (k : ℕ) → Word k → Fin 4 → EventMatrix := fun _ _ => ArcFamily.transport p
  change rootedEventPosition T 2 k h (firstWord 1 a (firstWord 0 b ())) = _
  simp only [rootedEventPosition, splitFirst_firstWord, Matrix.mulVec_zero, add_zero]
  exact congrArg (fun M : EventMatrix => Pi.single a 1 + M *ᵥ Pi.single b 1)
      (self_inverse p a)

theorem xy_yz (k : ℕ) (h : Word k) :
    let X := (ArcFamily.geometry p).events k h 2
    X (((),1),2) = ![0,1-p.B,p.A,0] ∧
    X (((),2),3) = ![-p.B/p.A,0,1,-1/p.A] := by
  dsimp only
  constructor <;> rw [two_letters] <;> funext i <;> fin_cases i <;>
    norm_num [ArcFamily.transport, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four, Pi.single_apply]
  ring

def delta (k : ℕ) (h : Word k) : EventPoint :=
  (ArcFamily.geometry p).events k h 2 (((),2),3) -
    (ArcFamily.geometry p).events k h 2 (((),1),2)

theorem components (k : ℕ) (h : Word k) :
    delta p k h = ![-p.B/p.A,p.B-1,1-p.A,-1/p.A] := by
  obtain ⟨a,b⟩ := xy_yz p k h
  unfold delta
  rw [a,b]
  funext i
  fin_cases i <;> norm_num

theorem spatial_signs (k : ℕ) (h : Word k) :
    delta p k h 1 < 0 ∧ 0 < delta p k h 2 ∧ delta p k h 3 < 0 := by
  rw [components]
  change p.B - 1 < 0 ∧ 0 < 1 - p.A ∧ (-1:ℝ) / p.A < 0
  exact ⟨by nlinarith [p.circle,p.ha,p.hb],by nlinarith [p.circle,p.ha,p.hb],
    div_neg_of_neg_of_pos (by norm_num) p.ha⟩

def exampleArc : ArcFamily.Arc := ⟨4/5,3/5,by norm_num,by norm_num,by norm_num⟩

theorem example_components (k : ℕ) (h : Word k) :
    delta exampleArc k h = ![-3/4,-2/5,1/5,-5/4] := by
  rw [components]
  norm_num [exampleArc]

#print axioms self_inverse
#print axioms two_letters
#print axioms xy_yz
#print axioms components
#print axioms spatial_signs
#print axioms example_components
end
end OAQF.SpatialSection
