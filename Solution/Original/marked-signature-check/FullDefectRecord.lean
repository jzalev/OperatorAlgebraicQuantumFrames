module
public import ClosedBimoduleRecord
@[expose] public section

/-!
Keep each represented defect map and all four source and target lines.
Unlike its ternary hull, this recording recovers the original map exactly.
No enumeration or realization claim is made by this file.
-/
namespace FullDefectRecord
open ChallengeIV BoundaryV2
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def block (W : M) (a b c d : Fin 4) (X : M) : M :=
  pauliLine a *
    (W * (pauliLine c * X * pauliLine d) * Wᴴ -
      pauliLine c * X * pauliLine d) * pauliLine b

theorem source_sum (W X : M) (a b : Fin 4) :
    (∑ c : Fin 4, ∑ d : Fin 4, block W a b c d X) =
      pauliLine a * (W * X * Wᴴ - X) * pauliLine b := by
  simp only [block,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib,
    ← Matrix.sum_mul,← Matrix.mul_sum,pauliLine_sum,mul_one,one_mul]

theorem recover (W X : M) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      block W a b c d X) = W * X * Wᴴ - X := by
  simp only [source_sum,← Matrix.mul_sum,pauliLine_sum,mul_one,
    ← Matrix.sum_mul,one_mul]

theorem equality_iff (W Z : M) :
    (∀ a b c d X, block W a b c d X = block Z a b c d X) ↔
    (∀ X : M, W * X * Wᴴ - X = Z * X * Zᴴ - X) := by
  constructor
  · intro h X
    rw [← recover W X,← recover Z X]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => h a b c d X
  · intro h a b c d X
    exact congrArg (fun Y : M => pauliLine a * Y * pauliLine b)
      (h (pauliLine c * X * pauliLine d))

def parentBlocks (V : U4) (μ ν a b c d : Fin 4) (X : M) : M :=
  block (plaquette V μ ν) a b c d X

theorem parent_recover (V : U4) (μ ν : Fin 4) (X : M) :
    (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
      parentBlocks V μ ν a b c d X) = act (defect V μ ν) X := by
  rw [defect_apply]
  exact recover (plaquette V μ ν) X





end
end FullDefectRecord
