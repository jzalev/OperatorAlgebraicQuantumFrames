module
public import PartVRegionalResponse
@[expose] public section

/-! V.6(iii)(f). Exact finite event-space continuity, including the change
of the observable on the same compatible contribution. The joint density
operator is not dephased; only its pairing with record observables is used. -/
namespace PartV6EventContinuity
open BoundaryV2 PartVRegionalCount
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
attribute [local instance] Classical.propDecidable

variable {i X : Type*} [Fintype i]

def eventValue (x : i → X) (q : i → ℂ) (M : Set X) : ℂ :=
  ∑ a,if x a∈M then q a else 0

def flow (xm xp : i → X) (q : i → ℂ) (x y : X) : ℂ :=
  ∑ a,if xm a=x ∧ xp a=y then q a else 0

def sourceAt (xp : i → X) (qm qp : i → ℂ) (y : X) : ℂ :=
  eventValue xp (fun a => qp a-qm a) {y}

def eventSpectrum [DecidableEq X] (xm xp : i → X) : Finset X :=
  Finset.univ.image xm ∪ Finset.univ.image xp

theorem source_difference (xp : i → X) (qm qp : i → ℂ) (y : X) :
    sourceAt xp qm qp y=eventValue xp qp {y}-eventValue xp qm {y} := by
  classical
  unfold sourceAt eventValue
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : xp a∈({y}:Set X) <;> simp [h]

theorem flow_column [DecidableEq X] (xm xp : i → X) (q : i → ℂ) (y : X) :
    (∑ x∈eventSpectrum xm xp,flow xm xp q x y)=eventValue xp q {y} := by
  classical
  unfold flow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hm : xm a∈eventSpectrum xm xp :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  by_cases h : xp a=y <;> simp [h,eq_comm,hm]

theorem flow_row [DecidableEq X] (xm xp : i → X) (q : i → ℂ) (y : X) :
    (∑ x∈eventSpectrum xm xp,flow xm xp q y x)=eventValue xm q {y} := by
  classical
  unfold flow
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have hp : xp a∈eventSpectrum xm xp :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  by_cases h : xm a=y <;> simp [h,eq_comm,hp]

theorem pointwise_continuity [DecidableEq X]
    (xm xp : i → X) (qm qp : i → ℂ) (y : X) :
    eventValue xp qp {y}-eventValue xm qm {y}=
      (∑ x∈eventSpectrum xm xp,(flow xm xp qm x y-flow xm xp qm y x))+
        sourceAt xp qm qp y := by
  rw [Finset.sum_sub_distrib,flow_column,flow_row,source_difference]
  ring

def netFlux [DecidableEq X] (S : Finset X) (J : X → X → ℂ) (M : Set X) : ℂ :=
  ∑ x∈S,∑ y∈S,
    ((if x∉M ∧ y∈M then J x y else 0)-(if x∈M ∧ y∉M then J x y else 0))

theorem finite_region_divergence [DecidableEq X]
    (S : Finset X) (J : X → X → ℂ) (M : Set X) :
    (∑ y∈S,if y∈M then ∑ x∈S,(J x y-J y x) else 0)=netFlux S J M := by
  classical
  have hs (y : X) :
      (if y∈M then ∑ x∈S,(J x y-J y x) else 0)=
        (∑ x∈S,if y∈M then J x y else 0)-
        (∑ x∈S,if y∈M then J y x else 0) := by
    by_cases h : y∈M <;> simp [h,Finset.sum_sub_distrib]
  simp_rw [hs,Finset.sum_sub_distrib]
  conv_lhs => lhs; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  unfold netFlux
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hx : x∈M <;> by_cases hy : y∈M <;> simp [hx,hy]

theorem atomic_eventValue [DecidableEq X]
    (S : Finset X) (x : i → X) (hx : ∀ a,x a∈S) (q : i → ℂ) (M : Set X) :
    eventValue x q M=∑ p∈S,if p∈M then eventValue x q {p} else 0 := by
  classical
  calc
    eventValue x q M = ∑ a,∑ p∈S,
        if p∈M then (if x a=p then q a else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      symm
      rw [Finset.sum_eq_single (x a)]
      · by_cases h : x a∈M <;> simp [h]
      · intro p _ hp
        have hne : x a≠p := Ne.symm hp
        simp [hne]
      · exact fun hn => False.elim (hn (hx a))
    _ = ∑ p∈S,if p∈M then eventValue x q {p} else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      by_cases h : p∈M <;> simp [h,eventValue]

theorem regional_continuity [DecidableEq X]
    (xm xp : i → X) (qm qp : i → ℂ) (M : Set X) :
    eventValue xp qp M-eventValue xm qm M=
      netFlux (eventSpectrum xm xp) (flow xm xp qm) M+
        ∑ y∈eventSpectrum xm xp,if y∈M then sourceAt xp qm qp y else 0 := by
  classical
  have hm (a : i) : xm a∈eventSpectrum xm xp :=
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  have hp (a : i) : xp a∈eventSpectrum xm xp :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩)
  rw [atomic_eventValue _ xp hp,atomic_eventValue _ xm hm,← Finset.sum_sub_distrib]
  have he (y : X) :
      (if y∈M then eventValue xp qp {y} else 0)-(if y∈M then eventValue xm qm {y} else 0)=
        (if y∈M then ∑ x∈eventSpectrum xm xp,(flow xm xp qm x y-flow xm xp qm y x) else 0)+
        (if y∈M then sourceAt xp qm qp y else 0) := by
    by_cases h : y∈M
    · simpa [h] using pointwise_continuity xm xp qm qp y
    · simp [h]
  simp_rw [he,Finset.sum_add_distrib]
  rw [finite_region_divergence]

theorem source_zero (xp : i → X) (q : i → ℂ) (y : X) : sourceAt xp q q y=0 := by
  classical
  simp [sourceAt,eventValue]

variable {kappa : Type*} [Fintype kappa] [DecidableEq kappa] [DecidableEq i]

theorem trace_record (R : Operator (i × kappa)) (A : i → Operator kappa) :
    (R*recordOperator A).trace=∑ a,(diagonalBlock R a*A a).trace := by
  have h := value_leaf_sum R (fun _ => (0:EventPoint)) A Set.univ
  simpa [value,regional,eventIndicator] using h

def pairedProjector (xm xp : i → X) (x y : X) : Operator (i × kappa) :=
  recordOperator (fun a => if xm a=x ∧ xp a=y then 1 else 0)

theorem flow_trace (xm xp : i → X) (R : Operator (i × kappa))
    (A : i → Operator kappa) (x y : X) :
    flow xm xp (fun a => (diagonalBlock R a*A a).trace) x y=
      (R*pairedProjector xm xp x y*recordOperator A).trace := by
  classical
  rw [Matrix.mul_assoc,pairedProjector,record_mul,trace_record]
  unfold flow
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : xm a=x ∧ xp a=y <;> simp [h]

theorem record_observable_continuity
    (xm xp : i → EventPoint) (R U : Operator (i × kappa))
    (A B : i → Operator kappa) (M : Set EventPoint) :
    let qm := fun a => (diagonalBlock R a*A a).trace
    let qp := fun a => (diagonalBlock (adjointAction U R) a*B a).trace
    PartVRegionalCount.value (adjointAction U R) xp B M-
        PartVRegionalCount.value R xm A M=
      netFlux (eventSpectrum xm xp) (flow xm xp qm) M+
        ∑ y∈eventSpectrum xm xp,if y∈M then sourceAt xp qm qp y else 0 := by
  dsimp only
  have hm : value R xm A M=eventValue xm (fun a => (diagonalBlock R a*A a).trace) M := by
    rw [value_leaf_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : xm a∈M <;> simp [eventIndicator,h]
  have hp : value (adjointAction U R) xp B M=
      eventValue xp (fun a => (diagonalBlock (adjointAction U R) a*B a).trace) M := by
    rw [value_leaf_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases h : xp a∈M <;> simp [eventIndicator,h]
  rw [hm,hp]
  exact regional_continuity _ _ _ _ _

omit [DecidableEq kappa] in
/-- A carrier comparison acts on each suffix block; this is an identity
of the original joint operator, with its coherences retained. -/
theorem diagonalBlock_comparison (R : Operator (i × kappa))
    (V : Operator kappa) (a : i) :
    diagonalBlock (adjointAction ((1:Operator i) ⊗ₖ V) R) a=
      adjointAction V (diagonalBlock R a) := by
  ext p q
  simp [diagonalBlock,adjointAction,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,Matrix.one_apply,apply_ite]

theorem diagonalBlock_weight_preserved (R : Operator (i × kappa))
    (V : Matrix.unitaryGroup kappa ℂ) (a : i) :
    (diagonalBlock (adjointAction ((1:Operator i) ⊗ₖ (V:Operator kappa)) R) a).trace=
      (diagonalBlock R a).trace := by
  rw [diagonalBlock_comparison]
  exact PartVRegionalResponse.branch_weight_preserved _ _

local instance sourceCopyEq (m : ℕ) : DecidableEq (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) :=
  PartVOccurrenceProducts.copiesDecidableEq _ m

theorem generated_continuity (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (L m : ℕ) (μ : Fin 4) (xm xp : Word L → EventPoint)
    (A B : Word L → Operator (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m))
    (M : Set EventPoint) :
    let R := PartVRegionalResponse.incomingSource W k j L m μ
    let U : Operator (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) :=
      PartVRegionalResponse.childComparison W k j L m μ
    let qm := fun a => (diagonalBlock R a*A a).trace
    let qp := fun a => (diagonalBlock (adjointAction U R) a*B a).trace
    value (adjointAction U R) xp B M-value R xm A M=
      netFlux (eventSpectrum xm xp) (flow xm xp qm) M+
        ∑ y∈eventSpectrum xm xp,if y∈M then sourceAt xp qm qp y else 0 :=
  record_observable_continuity _ _ _ _ _ _ _

/-- For the identity observable the actual child comparison preserves
every suffix weight. No conservation equation is supplied as a premise. -/
theorem generated_identity_source_zero (W : WindowUnitaryFamily) (k : ℕ)
    (j : Word k) (L m : ℕ) (μ : Fin 4) (xp : Word L → EventPoint) (y : EventPoint) :
    let R := PartVRegionalResponse.incomingSource W k j L m μ
    let U : Operator (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) :=
      PartVRegionalResponse.childComparison W k j L m μ
    sourceAt xp (fun a => (diagonalBlock R a).trace)
      (fun a => (diagonalBlock (adjointAction U R) a).trace) y=0 := by
  dsimp only
  let V := PartVActualCarrierAdvance.nextComparison W k 0 j () μ
  let C : Matrix.unitaryGroup (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) ℂ :=
    ⟨PartVOccurrenceProducts.copyMap (V:Operator PartVOccurrenceProducts.Source) m,
      PartVRegionalResponse.copy_unitary V m⟩
  have he : (PartVRegionalResponse.childComparison W k j L m μ :
      Operator (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m))=
      (1:Operator (Word L)) ⊗ₖ (C:Operator _) := rfl
  rw [he]
  simp_rw [diagonalBlock_weight_preserved]
  exact source_zero _ _ _

end
end PartV6EventContinuity
