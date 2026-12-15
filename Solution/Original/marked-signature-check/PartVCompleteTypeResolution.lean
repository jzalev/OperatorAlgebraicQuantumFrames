module
public import PartVParticleEventUpdate
@[expose] public section

/-! Complete source-sector resolution for interaction balance. Retained
defect types are among these derived central sectors; the remaining
sectors are kept in the identity resolution. No particle table or new
species is supplied to obtain completeness. -/
namespace PartVCompleteTypeResolution
open BoundaryV2 ChallengeIV PartVOccurrenceProducts PartVRetainedSource
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev CompleteSector (A : StarSubalgebra ℂ EndM) := ↥(sectors A)

theorem complete_star (A : StarSubalgebra ℂ EndM) (c : CompleteSector A) :
    c.valᴴ=c.val := (((sectors_spec A).1 c.val).mp c.property).1.selfadjoint

theorem complete_product (A : StarSubalgebra ℂ EndM) (c d : CompleteSector A) :
    c.val*d.val=if c=d then c.val else 0 := by
  classical
  by_cases h : c=d
  · subst d
    simpa using (((sectors_spec A).1 c.val).mp c.property).1.idempotent
  · rw [ite_eq_right h]
    exact (sectors_spec A).2.2 c.val c.property d.val d.property
      (fun he => h (Subtype.ext he))

def sourceResolution (A : StarSubalgebra ℂ EndM) :
    ProjectionResolution (CompleteSector A) Source where
  proj c := c.val
  support := 1
  selfadjoint := complete_star A
  orthogonal := complete_product A
  sum_eq := by
    exact (Finset.sum_coe_sort (sectors A) (fun X : EndM => X)).trans (sectors_spec A).2.1

def activeAsComplete (A : StarSubalgebra ℂ EndM) (V : U4)
    (c : PartVTypeCounts.Sector A V) : CompleteSector A := by
  classical
  exact ⟨c.val,(Finset.mem_filter.mp c.property).1⟩

def joint (A : StarSubalgebra ℂ EndM) :
    (m : ℕ) → Copies (CompleteSector A) m → Operator (Copies Source m)
  | 0, _ => 1
  | m+1, q => q.1.val ⊗ₖ joint A m q.2

theorem joint_star (A : StarSubalgebra ℂ EndM) (m : ℕ)
    (q : Copies (CompleteSector A) m) : (joint A m q)ᴴ=joint A m q := by
  induction m with
  | zero => change (1:Operator Unit)ᴴ=1; simp
  | succ m ih =>
      rcases q with ⟨c,q⟩
      change (c.val ⊗ₖ joint A m q)ᴴ= _
      rw [Matrix.conjTranspose_kronecker,complete_star,ih]
      rfl

theorem joint_product (A : StarSubalgebra ℂ EndM) (m : ℕ)
    (q r : Copies (CompleteSector A) m) :
    joint A m q*joint A m r=if q=r then joint A m q else 0 := by
  classical
  induction m with
  | zero => cases q; cases r; simp [joint]
  | succ m ih =>
      rcases q with ⟨c,q⟩
      rcases r with ⟨d,r⟩
      change (c.val ⊗ₖ joint A m q)*(d.val ⊗ₖ joint A m r)= _
      rw [← Matrix.mul_kronecker_mul,complete_product,ih]
      change (if c=d then c.val else 0) ⊗ₖ (if q=r then joint A m q else 0)=
        if ((c,q):CompleteSector A × Copies (CompleteSector A) m)=(d,r)
          then c.val ⊗ₖ joint A m q else 0
      by_cases h : c=d <;> by_cases hr : q=r <;>
        simp [h,hr,Prod.mk.injEq]

theorem joint_complete (A : StarSubalgebra ℂ EndM) (m : ℕ) :
    (∑ q : Copies (CompleteSector A) m,joint A m q)=1 := by
  induction m with
  | zero => change (∑ _ : Unit,(1:Operator Unit))=1; simp
  | succ m ih =>
      change (∑ q : CompleteSector A × Copies (CompleteSector A) m,
        q.1.val ⊗ₖ joint A m q.2)=1
      ext ⟨i,a⟩ ⟨j,b⟩
      simp only [Matrix.sum_apply,Fintype.sum_prod_type,Matrix.kroneckerMap_apply]
      have hs : (∑ c : CompleteSector A,c.val i j)=(1:EndM) i j := by
        have h0 : (∑ c : CompleteSector A,c.val)=(1:EndM) := (sourceResolution A).sum_eq
        simpa using congrArg (fun Z : EndM => Z i j) h0
      have ht : (∑ q : Copies (CompleteSector A) m,joint A m q a b)=
          (1:Operator (Copies Source m)) a b := by
        simpa using congrArg (fun Z : Operator (Copies Source m) => Z a b) ih
      calc
        _ = (∑ c : CompleteSector A,c.val i j)*
            (∑ q : Copies (CompleteSector A) m,joint A m q a b) := by
          simp only [Finset.sum_mul,Finset.mul_sum]
          exact Finset.sum_comm
        _ = _ := by
          rw [hs,ht]
          by_cases hij : i=j <;> by_cases hab : a=b <;>
            simp [Matrix.one_apply,hij,hab]

def jointResolution (A : StarSubalgebra ℂ EndM) (m : ℕ) :
    ProjectionResolution (Copies (CompleteSector A) m) (Copies Source m) where
  proj := joint A m
  support := 1
  selfadjoint := joint_star A m
  orthogonal := joint_product A m
  sum_eq := joint_complete A m

def multiplicity (A : StarSubalgebra ℂ EndM) (c : CompleteSector A) :
    (m : ℕ) → Copies (CompleteSector A) m → ℕ
  | 0, _ => 0
  | m+1, q => (if c=q.1 then 1 else 0)+multiplicity A c m q.2

theorem count_on_joint (A : StarSubalgebra ℂ EndM) (c : CompleteSector A)
    (m : ℕ) (q : Copies (CompleteSector A) m) :
    PartVTypeCounts.count c.val m*joint A m q=(multiplicity A c m q:ℂ) • joint A m q := by
  classical
  induction m with
  | zero => simp [PartVTypeCounts.count,multiplicity]
  | succ m ih =>
      rcases q with ⟨d,q⟩
      change (c.val ⊗ₖ (1:Operator (Copies Source m))+
        (1:EndM) ⊗ₖ PartVTypeCounts.count c.val m)*(d.val ⊗ₖ joint A m q)= _
      rw [Matrix.add_mul,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
        Matrix.one_mul,Matrix.one_mul,ih,complete_product]
      by_cases h : c=d
      · subst d
        simp only [ite_true,joint,multiplicity,Nat.cast_add,Nat.cast_one,
          Matrix.kronecker_smul]
        simpa only [one_smul] using
          (add_smul (1:ℂ) (multiplicity A c m q:ℂ) (c.val ⊗ₖ joint A m q)).symm
      · simp [h,joint,multiplicity,Matrix.kronecker_smul]

theorem count_spectral_sum (A : StarSubalgebra ℂ EndM) (c : CompleteSector A)
    (m : ℕ) :
    PartVTypeCounts.count c.val m=
      ∑ q : Copies (CompleteSector A) m,(multiplicity A c m q:ℂ) • joint A m q := by
  calc
    _ = PartVTypeCounts.count c.val m*(∑ q : Copies (CompleteSector A) m,joint A m q) := by
      rw [joint_complete,Matrix.mul_one]
    _ = _ := by rw [Matrix.mul_sum]; simp_rw [count_on_joint]

def retainedTuple (A : StarSubalgebra ℂ EndM) (V : U4) :
    (m : ℕ) → Copies (CompleteSector A) m → Prop
  | 0, _ => True
  | m+1, q => q.1.val∈retained A V ∧ retainedTuple A V m q.2

attribute [local instance] Classical.propDecidable

theorem support_on_complete (A : StarSubalgebra ℂ EndM) (V : U4)
    (c : CompleteSector A) :
    support A V*c.val=if c.val∈retained A V then c.val else 0 := by
  classical
  unfold support
  rw [Matrix.sum_mul]
  by_cases h : c.val∈retained A V
  · rw [ite_eq_left h,Finset.sum_eq_single c.val]
    · exact (((sectors_spec A).1 c.val).mp c.property).1.idempotent
    · intro d hd hdc
      exact (sectors_spec A).2.2 d (Finset.mem_filter.mp hd).1 c.val c.property hdc
    · exact fun hn => False.elim (hn h)
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro d hd
    exact (sectors_spec A).2.2 d (Finset.mem_filter.mp hd).1 c.val c.property
      (fun he => h (he ▸ hd))

theorem copied_support_on_joint (A : StarSubalgebra ℂ EndM) (V : U4)
    (m : ℕ) (q : Copies (CompleteSector A) m) :
    copiedSupport A V m*joint A m q=if retainedTuple A V m q then joint A m q else 0 := by
  classical
  induction m with
  | zero => simp [copiedSupport,copyMap,joint,retainedTuple]
  | succ m ih =>
      rcases q with ⟨c,q⟩
      change (support A V ⊗ₖ copiedSupport A V m)*(c.val ⊗ₖ joint A m q)= _
      rw [← Matrix.mul_kronecker_mul,support_on_complete,ih]
      by_cases hc : c.val∈retained A V <;> by_cases hq : retainedTuple A V m q <;>
        simp [hc,hq,retainedTuple,joint]

theorem joint_on_copied_support (A : StarSubalgebra ℂ EndM) (V : U4)
    (m : ℕ) (q : Copies (CompleteSector A) m) :
    joint A m q*copiedSupport A V m=if retainedTuple A V m q then joint A m q else 0 := by
  classical
  have h := congrArg Matrix.conjTranspose (copied_support_on_joint A V m q)
  simpa only [Matrix.conjTranspose_mul,copiedSupport_star,joint_star,
    apply_ite,Matrix.conjTranspose_zero] using h

def retainedMultiplicity (A : StarSubalgebra ℂ EndM) (V : U4)
    (c : CompleteSector A) (m : ℕ) (q : Copies (CompleteSector A) m) : ℕ := by
  classical
  exact if retainedTuple A V m q then multiplicity A c m q else 0

theorem retained_count_spectral (A : StarSubalgebra ℂ EndM) (V : U4)
    (c : CompleteSector A) (m : ℕ) :
    copiedSupport A V m*PartVTypeCounts.count c.val m*copiedSupport A V m=
      ∑ q : Copies (CompleteSector A) m,(retainedMultiplicity A V c m q:ℂ) • joint A m q := by
  classical
  rw [count_spectral_sum,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro q _
  rw [Matrix.mul_smul,Matrix.smul_mul,copied_support_on_joint]
  by_cases hq : retainedTuple A V m q
  · simp only [hq,ite_true,joint_on_copied_support,retainedMultiplicity]
  · simp [hq,retainedMultiplicity]








end
end PartVCompleteTypeResolution
