module
public import ChallengeIV.Core
@[expose] public section
namespace ClosedBimoduleRecord
open ChallengeIV BoundaryV2
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

abbrev Record := Matrix (Fin 4) (Fin 4) M
def record (X : M) : Record := fun a b => pauliLine a * X * pauliLine b
def recordStar (R : Record) : Record := fun a b => (R b a)ᴴ

theorem product (X Y : M) : record X * record Y = record (X * Y) := by
  ext a b : 1
  change (∑ c, (pauliLine a * X * pauliLine c) * (pauliLine c * Y * pauliLine b)) = _
  have ht (c : Fin 4) :
      (pauliLine a * X * pauliLine c) * (pauliLine c * Y * pauliLine b) =
      pauliLine a * X * pauliLine c * Y * pauliLine b := by
    simp only [Matrix.mul_assoc,← Matrix.mul_assoc (pauliLine c) (pauliLine c),
      pauliLine_product,ite_true]
  simp_rw [ht]
  rw [← Matrix.sum_mul,← Matrix.sum_mul,← Matrix.mul_sum,pauliLine_sum,mul_one]
  simp only [record,Matrix.mul_assoc]

theorem adjoint (X : M) : recordStar (record X) = record Xᴴ := by
  funext a b
  simp only [recordStar,record,Matrix.conjTranspose_mul,pauliLine_selfadjoint,Matrix.mul_assoc]

theorem identity :
    record (1 : M) = fun a b => if a=b then pauliLine a else 0 := by
  funext a b
  simp [record,pauliLine_product]

theorem recover (X : M) : (∑ a, ∑ b, record X a b) = X := by
  simp only [record,← Matrix.mul_sum,pauliLine_sum,mul_one,← Matrix.sum_mul,one_mul]

theorem faithful : Function.Injective record := by
  intro X Y h
  have hs := congrArg (fun R : Record => ∑ a, ∑ b, R a b) h
  simpa only [recover] using hs

theorem bimodule (A B X : M) :
    record (A * X * Bᴴ) = record A * record X * recordStar (record B) := by
  rw [adjoint,product,product]

theorem entry_action (A B X : M) (a b : Fin 4) :
    record (A * X * Bᴴ) a b =
      ∑ c : Fin 4, ∑ d : Fin 4,
        (pauliLine a * A * pauliLine c) * record X c d *
          (pauliLine d * Bᴴ * pauliLine b) := by
  rw [bimodule,adjoint]
  simp only [Matrix.mul_apply,Finset.sum_mul]
  rw [Finset.sum_comm]
  rfl

theorem ternary (X Y Z : M) :
    record X * recordStar (record Y) * record Z = record (X * Yᴴ * Z) := by
  rw [adjoint,product,product]








end
end ClosedBimoduleRecord
