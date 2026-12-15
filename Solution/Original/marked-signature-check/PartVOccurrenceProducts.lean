module
public import PartVSourceInclusion
@[expose] public section

/-! Ordered copies of the concrete closed-record inclusion. All formulas
are linear on the full tensor coordinate space, so they also apply to
correlated operators. No independence of a source state is imposed. -/
namespace PartVOccurrenceProducts
open BoundaryV2 ChallengeIV PartVSourceInclusion
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false

def Copies (ι : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => ι × Copies ι n

instance copiesFintype (ι : Type) [Fintype ι] (n : ℕ) : Fintype (Copies ι n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (Fintype (ι × Copies ι n))

instance copiesDecidableEq (ι : Type) [DecidableEq ι] (n : ℕ) :
    DecidableEq (Copies ι n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ n ih =>
    letI := ih
    exact inferInstanceAs (DecidableEq (ι × Copies ι n))

def copyMap {ι κ : Type} (F : Matrix κ ι ℂ) : (n : ℕ) →
    Matrix (Copies κ n) (Copies ι n) ℂ
  | 0 => (1:Operator Unit)
  | n+1 => F ⊗ₖ copyMap F n

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem copyMap_gram (F : Matrix κ ι ℂ) (hF : Fᴴ*F=1) (n : ℕ) :
    (copyMap F n)ᴴ*copyMap F n=1 := by
  induction n with
  | zero =>
    change ((1:Operator Unit)ᴴ*(1:Operator Unit))=(1:Operator Unit)
    simp
  | succ n ih =>
    change (F ⊗ₖ copyMap F n)ᴴ*(F ⊗ₖ copyMap F n)=1
    rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,hF,ih,
      Matrix.one_kronecker_one]

abbrev Source := Index × Index
abbrev FullRecord := (Fin 4 × Index) × (Fin 4 × Index)

def occurrenceInclusion (V : U4) (m : ℕ) :
    Matrix (Copies FullRecord m) (Copies Source m) ℂ := copyMap (sourceInclusion V) m

theorem occurrenceInclusion_gram (V : U4) (m : ℕ) :
    (occurrenceInclusion V m)ᴴ*occurrenceInclusion V m=1 :=
  copyMap_gram _ (sourceInclusion_gram V) m

theorem disjoint_product (A : Operator ι) (B : Operator κ) :
    (A ⊗ₖ (1:Operator κ))*((1:Operator ι) ⊗ₖ B)=A ⊗ₖ B := by
  rw [← Matrix.mul_kronecker_mul,mul_one,one_mul]

theorem disjoint_commute (A : Operator ι) (B : Operator κ) :
    Commute (A ⊗ₖ (1:Operator κ)) ((1:Operator ι) ⊗ₖ B) := by
  change (A ⊗ₖ (1:Operator κ))*((1:Operator ι) ⊗ₖ B)=
    ((1:Operator ι) ⊗ₖ B)*(A ⊗ₖ (1:Operator κ))
  rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul]
  simp

/-- The tensor formula follows from the product of the two distinct
factor inclusions, at the operator level. -/
theorem two_occurrence_action (V : U4) (A B : Operator Source) :
    (sourceInclusion V ⊗ₖ sourceInclusion V)*(A ⊗ₖ B)*
      (sourceInclusion V ⊗ₖ sourceInclusion V)ᴴ =
      (sourceInclusion V*A*(sourceInclusion V)ᴴ) ⊗ₖ
        (sourceInclusion V*B*(sourceInclusion V)ᴴ) := by
  rw [Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul]

/-- Restriction to any actual orthogonal type support needs no new
isometry premise: the full inclusion's Gram is already derived. -/
theorem represented_support_gram (V : U4) (m : ℕ)
    (P : Operator (Copies Source m)) (hs : Pᴴ=P) (hi : P*P=P) :
    (occurrenceInclusion V m*P)ᴴ*(occurrenceInclusion V m*P)=P := by
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Pᴴ*((occurrenceInclusion V m)ᴴ*occurrenceInclusion V m)*P := by
      simp only [Matrix.mul_assoc]
    _ = P := by rw [occurrenceInclusion_gram,hs,mul_one,hi]

def represented (V : U4) (m : ℕ) (A : Operator (Copies Source m)) :
    Operator (Copies FullRecord m) :=
  occurrenceInclusion V m*A*(occurrenceInclusion V m)ᴴ

theorem represented_mul (V : U4) (m : ℕ) (A B : Operator (Copies Source m)) :
    represented V m (A*B)=represented V m A*represented V m B := by
  unfold represented
  calc
    _ = occurrenceInclusion V m*A*
        ((occurrenceInclusion V m)ᴴ*occurrenceInclusion V m)*B*
        (occurrenceInclusion V m)ᴴ := by rw [occurrenceInclusion_gram]; simp [Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

theorem represented_star (V : U4) (m : ℕ) (A : Operator (Copies Source m)) :
    represented V m Aᴴ=(represented V m A)ᴴ := by
  simp only [represented,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem represented_faithful (V : U4) (m : ℕ) (A : Operator (Copies Source m)) :
    (occurrenceInclusion V m)ᴴ*represented V m A*occurrenceInclusion V m=A := by
  calc
    _ = ((occurrenceInclusion V m)ᴴ*occurrenceInclusion V m)*A*
        ((occurrenceInclusion V m)ᴴ*occurrenceInclusion V m) := by
      simp only [represented,Matrix.mul_assoc]
    _ = A := by rw [occurrenceInclusion_gram,one_mul,mul_one]






end
end PartVOccurrenceProducts
