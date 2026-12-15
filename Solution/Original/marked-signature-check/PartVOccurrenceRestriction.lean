module
public import PartVForcedIncomingRestriction
public import PartVPositiveRankOne
@[expose] public section

/-! Restrict the same represented source operator to its first two
occurrences, retaining every other occurrence and history in the trace.
The partner operator is then determined by its full observable pairing.
No product state or assigned partner correlation is an input. -/
namespace PartVOccurrenceRestriction
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVLocalRecord
open PartVRepresentedSource PartVActualSourceState
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
variable {ι κ σ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ]

theorem trace_reindex (e : ι ≃ κ) (R : Operator ι) :
    (R.submatrix e.symm e.symm).trace=R.trace :=
  e.symm.sum_comp (fun a => R a a)

theorem trace_reindex_mul (e : ι ≃ κ) (R : Operator ι) (A : Operator κ) :
    (R.submatrix e.symm e.symm*A).trace=(R*A.submatrix e e).trace := by
  have he : (R*A.submatrix e e).submatrix e.symm e.symm=
      R.submatrix e.symm e.symm*A := by
    calc
      _ = R.submatrix e.symm e.symm*(A.submatrix e e).submatrix e.symm e.symm :=
        (Matrix.submatrix_mul_equiv R (A.submatrix e e) e.symm e.symm e.symm).symm
      _ = _ := by
        congr 1
        ext a b
        simp
  rw [← he,trace_reindex]

def twoCoordinates (m : ℕ) : Copies Source (m+2) ≃
    Copies Source m × (Source × Source) where
  toFun p := (p.2.2,(p.1,p.2.1))
  invFun p := (p.2.1,(p.2.2,p.1))
  left_inv := by intro ⟨a,b,c⟩; rfl
  right_inv := by intro ⟨c,a,b⟩; rfl

def twoObservable (m : ℕ) (C : Operator (Source × Source)) :
    Operator (Copies Source (m+2)) :=
  ((1:Operator (Copies Source m)) ⊗ₖ C).submatrix (twoCoordinates m) (twoCoordinates m)

def pairRestriction (m : ℕ) (F : Matrix κ (Copies Source (m+2)) ℂ)
    (R : Operator (σ × κ)) : Operator (Source × Source) :=
  marginal ((restriction F (marginal R)).submatrix
    (twoCoordinates m).symm (twoCoordinates m).symm)

theorem pair_positive (m : ℕ) (F : Matrix κ (Copies Source (m+2)) ℂ)
    (R : Operator (σ × κ)) (hR : R.PosSemidef) :
    (pairRestriction m F R).PosSemidef :=
  marginal_positive _ ((restriction_positive F _ (marginal_positive R hR)).submatrix _)

theorem pair_expectation (m : ℕ) (F : Matrix κ (Copies Source (m+2)) ℂ)
    (R : Operator (σ × κ)) (C : Operator (Source × Source)) :
    (pairRestriction m F R*C).trace=
      (R*((1:Operator σ) ⊗ₖ (F*twoObservable m C*Fᴴ))).trace := by
  rw [pairRestriction,marginal_expectation,trace_reindex_mul,
    restriction_trace,marginal_expectation]
  rfl

theorem pair_unique (m : ℕ) (F : Matrix κ (Copies Source (m+2)) ℂ)
    (R : Operator (σ × κ)) (Q : Operator (Source × Source)) :
    (∀ C : Operator (Source × Source),(Q*C).trace=
      (R*((1:Operator σ) ⊗ₖ (F*twoObservable m C*Fᴴ))).trace) ↔
      Q=pairRestriction m F R := by
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro C
    exact (h C).trans (pair_expectation m F R C).symm
  · rintro rfl
    exact pair_expectation m F R

theorem pair_unique_joint_observables (m : ℕ)
    (F : Matrix κ (Copies Source (m+2)) ℂ) (R : Operator (σ × κ))
    (Q : Operator (Source × Source)) :
    (∀ A B : Operator Source,(Q*(A ⊗ₖ B)).trace=
      (R*((1:Operator σ) ⊗ₖ (F*twoObservable m (A ⊗ₖ B)*Fᴴ))).trace) ↔
      Q=pairRestriction m F R := by
  constructor
  · intro h
    ext ⟨i,j⟩ ⟨k,l⟩
    have he : (Matrix.single k i (1:ℂ) ⊗ₖ Matrix.single l j (1:ℂ))=
        Matrix.single (k,l) (i,j) (1:ℂ) := by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp [Matrix.kroneckerMap_apply,Matrix.single_apply,Prod.mk.injEq,ite_and]
      split_ifs <;> simp_all
    have hh := (h (Matrix.single k i 1) (Matrix.single l j 1)).trans
      (pair_expectation m F R (Matrix.single k i 1 ⊗ₖ Matrix.single l j 1)).symm
    rw [he] at hh
    simpa [Matrix.trace_mul_single] using hh
  · rintro rfl A B
    exact pair_expectation m F R (A ⊗ₖ B)

def partner (m : ℕ) (F : Matrix κ (Copies Source (m+2)) ℂ)
    (R : Operator (σ × κ)) : Operator Source := marginal (pairRestriction m F R)

theorem partner_positive (m : ℕ) (F : Matrix κ (Copies Source (m+2)) ℂ)
    (R : Operator (σ × κ)) (hR : R.PosSemidef) :
    (partner m F R).PosSemidef := marginal_positive _ (pair_positive m F R hR)

theorem partner_expectation (m : ℕ) (F : Matrix κ (Copies Source (m+2)) ℂ)
    (R : Operator (σ × κ)) (B : Operator Source) :
    (partner m F R*B).trace=
      (R*((1:Operator σ) ⊗ₖ
        (F*twoObservable m ((1:Operator Source) ⊗ₖ B)*Fᴴ))).trace := by
  rw [partner,marginal_expectation,pair_expectation]

theorem partner_unique (m : ℕ) (F : Matrix κ (Copies Source (m+2)) ℂ)
    (R : Operator (σ × κ)) (Q : Operator Source) :
    (∀ B : Operator Source,(Q*B).trace=
      (R*((1:Operator σ) ⊗ₖ
        (F*twoObservable m ((1:Operator Source) ⊗ₖ B)*Fᴴ))).trace) ↔
      Q=partner m F R := by
  constructor
  · intro h
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro B
    exact (h B).trans (partner_expectation m F R B).symm
  · rintro rfl
    exact partner_expectation m F R

local instance sourceCopyEq (m : ℕ) : DecidableEq (Copies FullRecord m) :=
  copiesDecidableEq _ m

/-- This is the actual retained occurrence inclusion in the complete
source/current frames. Its Gram on the source support is already derived. -/
def currentInclusion (A : StarSubalgebra ℂ EndM) (V : U4) (m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord m) ℂ) :=
  (G:Operator (Copies FullRecord m))*(F:Operator (Copies FullRecord m))ᴴ*
    PartVRetainedSource.occurrenceInclusion A V m

theorem actual_source_pair_positive (A : StarSubalgebra ℂ EndM)
    (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord (m+2)) ℂ) :
    (pairRestriction m (currentInclusion A (PartVPropagation.parent W h ell) (m+2) F G)
      (jointSourceRecord W k j L (m+2))).PosSemidef :=
  pair_positive _ _ _ (jointSourceRecord_positive W k j L (m+2))

theorem actual_incident_partner (A : StarSubalgebra ℂ EndM)
    (W : WindowUnitaryFamily) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (L m : ℕ)
    (F G : Matrix.unitaryGroup (Copies FullRecord (m+2)) ℂ)
    (U H : Matrix.unitaryGroup (Copies FullRecord (m+2)) ℂ)
    (μ : Fin 4) (x : Word L → EventPoint) (B : Operator Source) :
    let R := retainedContribution A W h ell k j L (m+2) F G
    let J := currentInclusion A (PartVPropagation.parent W h ell) (m+2) F H
    let O := (1:Operator (Word L)) ⊗ₖ
      (J*twoObservable m ((1:Operator Source) ⊗ₖ B)*Jᴴ)
    (partner m J (PartVCarrierHistory.incidentChild R 1 U μ x)*B).trace=
      (PartVCarrierHistory.recordBlock R μ μ *
        adjointAction (PartVCarrierHistory.liftCarrier (σ:=Word L) (U:Operator _))ᴴ
          (PartVCarrierHistory.zeroEvent x*O*PartVCarrierHistory.zeroEvent x)).trace := by
  dsimp only
  rw [partner_expectation,PartVCarrierHistory.delivered_expectation]
  simp only [Submonoid.coe_one,Matrix.mul_one]







end
end PartVOccurrenceRestriction
