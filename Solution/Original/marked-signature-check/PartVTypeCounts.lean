module
public import PartVSupportedOccurrenceAlgebra
public import PartVPositiveTensor
@[expose] public section

/-! V.4(i): count the retained orthogonal sectors of the existing source
algebra on ordered occurrence factors. No particle list, multiplicity
assignment, state or statistical distribution is supplied. -/
namespace PartVTypeCounts
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRetainedSource
open PartVPositiveTensor
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Sector (A : StarSubalgebra ℂ EndM) (V : U4) :=
  {P : EndM // P ∈ retained A V}

theorem sector_product (A : StarSubalgebra ℂ EndM) (V : U4)
    (P Q : Sector A V) :
    P.val*Q.val=if P=Q then P.val else 0 := by
  classical
  by_cases h : P=Q
  · subst Q
    simpa only [ite_true] using
      (((sectors_spec A).1 P.val).mp (Finset.mem_filter.mp P.property).1).1.idempotent
  · rw [ite_eq_right h]
    exact (sectors_spec A).2.2 P.val (Finset.mem_filter.mp P.property).1
      Q.val (Finset.mem_filter.mp Q.property).1 (fun he => h (Subtype.ext he))

theorem sector_positive (A : StarSubalgebra ℂ EndM) (V : U4)
    (P : Sector A V) : P.val.PosSemidef := by
  classical
  have hp := (((sectors_spec A).1 P.val).mp (Finset.mem_filter.mp P.property).1).1
  have hg := Matrix.posSemidef_conjTranspose_mul_self P.val
  simpa only [hp.selfadjoint,hp.idempotent] using hg

def count (P : EndM) : (m : ℕ) → Operator (Copies Source m)
  | 0 => 0
  | m+1 => P ⊗ₖ (1:Operator (Copies Source m)) +
      (1:Operator Source) ⊗ₖ count P m

def jointSector (A : StarSubalgebra ℂ EndM) (V : U4) :
    (m : ℕ) → Copies (Sector A V) m → Operator (Copies Source m)
  | 0, _ => 1
  | m+1, q => q.1.val ⊗ₖ jointSector A V m q.2

def occurrenceMultiplicity (A : StarSubalgebra ℂ EndM) (V : U4) (P : Sector A V) :
    (m : ℕ) → Copies (Sector A V) m → ℕ
  | 0, _ => 0
  | m+1, q => (if P=q.1 then 1 else 0) + occurrenceMultiplicity A V P m q.2

theorem count_on_joint_sector (A : StarSubalgebra ℂ EndM) (V : U4)
    (P : Sector A V) (m : ℕ) (q : Copies (Sector A V) m) :
    count P.val m * jointSector A V m q =
      (occurrenceMultiplicity A V P m q : ℂ) • jointSector A V m q := by
  classical
  induction m with
  | zero =>
    simp [count,occurrenceMultiplicity]
  | succ m ih =>
    rcases q with ⟨Q,q⟩
    change (P.val ⊗ₖ (1:Operator (Copies Source m)) +
      (1:Operator Source) ⊗ₖ count P.val m) *
      (Q.val ⊗ₖ jointSector A V m q) = _
    rw [Matrix.add_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      Matrix.one_mul,Matrix.one_mul,ih q,sector_product]
    by_cases h : P=Q
    · subst Q
      simp only [ite_true,jointSector,occurrenceMultiplicity,Nat.cast_add,Nat.cast_one,
        Matrix.kronecker_smul]
      simpa only [one_smul] using
        (add_smul (1:ℂ) (occurrenceMultiplicity A V P m q:ℂ)
          (P.val ⊗ₖ jointSector A V m q)).symm
    · simp only [ite_eq_right h,jointSector,occurrenceMultiplicity,
        Matrix.zero_kronecker,zero_add,Matrix.kronecker_smul]

theorem count_positive (A : StarSubalgebra ℂ EndM) (V : U4)
    (P : Sector A V) (m : ℕ) : (count P.val m).PosSemidef := by
  induction m with
  | zero => exact Matrix.PosSemidef.zero
  | succ m ih =>
    exact (positive_kronecker (sector_positive A V P) Matrix.PosSemidef.one).add
      (positive_kronecker Matrix.PosSemidef.one ih)

theorem inclusion_represents_count (A : StarSubalgebra ℂ EndM) (V : U4)
    (P : Sector A V) (m : ℕ) :
    ((PartVRetainedSource.occurrenceInclusion A V m) *
      count P.val m * (PartVRetainedSource.occurrenceInclusion A V m)ᴴ).PosSemidef := by
  simpa using (count_positive A V P m).conjTranspose_mul_mul_same
    (PartVRetainedSource.occurrenceInclusion A V m)ᴴ






end
end PartVTypeCounts
