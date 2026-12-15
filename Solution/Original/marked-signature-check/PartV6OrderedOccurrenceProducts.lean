module
public import PartV6RecursiveMassExchange
@[expose] public section

/-!
Ordered products in the actual retained occurrence algebra.  The empty
product is its range projector, not the identity of the padded matrix
space.  Every occurrence column, its Gram projector, and the forward
comparison below are the previously derived recursive ones.

This discharges the product-representation connection for those columns.
It does not identify their intrinsic observable with the independently
computed local-plus-incident momentum total of IV.5(iii).
-/
namespace PartV6OrderedOccurrenceProducts
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVPropagation
open PartVParticleSupport PartV6ActualMatchedInclusions
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance sourceCopyEq (n : ℕ) : DecidableEq (Copies Source n) := copiesDecidableEq _ n
local instance recordCopyEq (n : ℕ) : DecidableEq (Copies FullRecord n) := copiesDecidableEq _ n

section Products
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Products in the retained source algebra, with its own unit. -/
def sourceProduct (S : Operator ι) : List (Operator ι) → Operator ι
  | [] => S
  | X :: xs => (S*X*S)*sourceProduct S xs

/-- Products of the represented factors, with the actual range unit. -/
def rangeProduct (F : Matrix κ ι ℂ) : List (Operator ι) → Operator κ
  | [] => F*Fᴴ
  | X :: xs => (F*X*Fᴴ)*rangeProduct F xs

omit [DecidableEq ι] in
theorem sourceProduct_supported (S : Operator ι) (hS : S*S=S)
    (xs : List (Operator ι)) : S*sourceProduct S xs=sourceProduct S xs := by
  cases xs with
  | nil => exact hS
  | cons X xs =>
    simp only [sourceProduct,← Matrix.mul_assoc,hS]

omit [DecidableEq ι] [DecidableEq κ] in
/-- The hypotheses here state the elementary matrix lemma only.  The
actual application below supplies both equalities from the recursion. -/
theorem product_representation (F : Matrix κ ι ℂ) (S : Operator ι)
    (hGram : Fᴴ*F=S) (hFS : F*S=F)
    (xs : List (Operator ι)) :
    F*sourceProduct S xs*Fᴴ=rangeProduct F xs := by
  induction xs with
  | nil => simp only [sourceProduct,rangeProduct,hFS]
  | cons X xs ih =>
    rw [rangeProduct,← ih]
    calc
      _ = F*X*S*sourceProduct S xs*Fᴴ := by
        simp only [sourceProduct,← Matrix.mul_assoc,hFS]
      _ = _ := by rw [← hGram]; simp only [Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem commutator_product (H X Y : Operator ι) :
    H*(X*Y)-(X*Y)*H=(H*X-X*H)*Y+X*(H*Y-Y*H) := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
  abel

end Products

/-- IV.4(i)'s ordered-product equality on the actual retained columns,
for any number of factors and arbitrary operator elements. -/
theorem actual_ordered_product (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ)
    (xs : List (Operator (Copies Source n))) :
    representedAt W h ell k j n
      (sourceProduct (copiedSupport (parent W h ell) n) xs)=
      rangeProduct (occurrenceColumn W h ell k j n) xs :=
  product_representation _ _ (column_gram W h ell k j n)
    (column_supported W h ell k j n) xs

/-- Compare the products through the actual forward step.  No second
frame, matching condition, or conservation law is supplied. -/
theorem actual_product_change (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ)
    (xs ys : List (Operator (Copies Source n))) :
    adjointAction (actualStep W k j mu n)ᴴ
        (rangeProduct (occurrenceColumn W h ell (k+1) (j,mu) n) ys)-
      rangeProduct (occurrenceColumn W h ell k j n) xs=
      representedAt W h ell k j n
        (sourceProduct (copiedSupport (parent W h ell) n) ys-
          sourceProduct (copiedSupport (parent W h ell) n) xs) := by
  rw [← actual_ordered_product,← actual_ordered_product]
  exact actual_represented_difference W h ell k j mu n _ _

theorem actual_fixed_product_transport (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ)
    (xs : List (Operator (Copies Source n))) :
    adjointAction (actualStep W k j mu n)ᴴ
      (rangeProduct (occurrenceColumn W h ell (k+1) (j,mu) n) xs)=
      rangeProduct (occurrenceColumn W h ell k j n) xs := by
  rw [← actual_ordered_product,← actual_ordered_product]
  exact actual_fixed_observable_transport W h ell k j mu n _

/-- An exact test on the actual retained occurrence support.  A vanishing
represented difference is equivalent to this source compression, not to
unitarity of the comparison alone. -/
theorem actual_difference_zero_iff (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (mu : Fin 4) (n : ℕ)
    (A B : Operator (Copies Source n)) :
    adjointAction (actualStep W k j mu n)ᴴ
        (representedAt W h ell (k+1) (j,mu) n B)-
      representedAt W h ell k j n A=0 ↔
      copiedSupport (parent W h ell) n*(B-A)*copiedSupport (parent W h ell) n=0 := by
  rw [actual_represented_difference]
  let F := occurrenceColumn W h ell k j n
  let S := copiedSupport (parent W h ell) n
  have hg : Fᴴ*F=S := column_gram W h ell k j n
  have hf : F*S=F := column_supported W h ell k j n
  have hstar : Sᴴ=S := copiedSupport_star (parent W h ell) n
  have hs : S*Fᴴ=Fᴴ := by
    simpa only [Matrix.conjTranspose_mul,hstar] using
      congrArg Matrix.conjTranspose hf
  change F*(B-A)*Fᴴ=0 ↔ S*(B-A)*S=0
  constructor
  · intro he
    have hh := congrArg (fun X => Fᴴ*X*F) he
    simpa only [Matrix.mul_assoc,← Matrix.mul_assoc Fᴴ F,hg,
      Matrix.mul_zero,Matrix.zero_mul] using hh
  · intro he
    calc
      _ = (F*S)*(B-A)*(S*Fᴴ) := by rw [hf,hs]
      _ = F*(S*(B-A)*S)*Fᴴ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [he,Matrix.mul_zero,Matrix.zero_mul]

/-- The mass current acts on a product by the matrix commutator rule.
This is the algebraic action, not an equality of separately formed mass
roots on different endpoint windows. -/
theorem actual_mass_product_action (W : WindowUnitaryFamily)
    (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (P : EndM) (v : ℝ)
    (xs ys : List (Operator (Copies Source 1))) :
    let H := PartV6RecursiveMassExchange.currentAt W h ell k j P v
    let X := rangeProduct (occurrenceColumn W h ell k j 1) xs
    let Y := rangeProduct (occurrenceColumn W h ell k j 1) ys
    H*(X*Y)-(X*Y)*H=(H*X-X*H)*Y+X*(H*Y-Y*H) := by
  exact commutator_product _ _ _









end
end PartV6OrderedOccurrenceProducts
