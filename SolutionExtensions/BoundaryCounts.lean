module
public import BoundaryComposition
public import ParentDerivedAlgebra
@[expose] public section
namespace BoundaryCounts
open BoundaryV2 ChallengeIV ParentDerivedAlgebra ParentDerivedActiveResolution
  ActualJointSpectrum RotatedRecordBaskets CommonParentOuterProducts
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1100000

def values (A : M) := Finset.univ.image (response A)
def overlap (A B : M) (z w : ℂ) : ℕ :=
  (Finset.univ.filter fun a : Fin 4 => response A a = z ∧ response B a = w).card

theorem left_sum (A B : M) (z : ℂ) :
    ∑ w ∈ values B, overlap A B z w = classSize A z := by
  let S := Finset.univ.filter fun a : Fin 4 => response A a = z
  have h : Set.MapsTo (response B) (↑S) (↑(values B)) :=
    fun a _ => Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  simpa only [S,Finset.filter_filter,overlap,classSize] using
    (Finset.card_eq_sum_card_fiberwise h).symm

theorem right_sum (A B : M) (w : ℂ) :
    ∑ z ∈ values A, overlap A B z w = classSize B w := by
  simpa only [overlap,and_comm] using left_sum B A w

theorem sizes (A : M) : ∑ z ∈ values A, classSize A z = 4 := by
  have h : Set.MapsTo (response A) (↑(Finset.univ : Finset (Fin 4))) (↑(values A)) :=
    fun a _ => Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩
  simpa [classSize] using (Finset.card_eq_sum_card_fiberwise h).symm

theorem totals (V : U4) (A B : M) :
    (∑ z ∈ values A, ∑ w ∈ values B, overlap A B z w) = 4 ∧
    (∑ z ∈ values A, ∑ w ∈ values B,
      (twoSided (basket V A z) (basket V B w)).rank) = 16 := by
  constructor
  · simp_rw [left_sum,sizes]
  · simp_rw [CommonParentOuterProducts.corner_rank, ← Finset.mul_sum,sizes,
      ← Finset.sum_mul,sizes]
    decide

theorem restricted_ranks (V : U4) (p q : Face) {P : EndM} (hp : P ∈ activeSectors V) :
    (∑ i : labels V p, ∑ n : labels V q,
       (spectralCorner V p q i.val n.val * P).rank) = P.rank := by
  have hP := ((mem_active V P).mp hp).1.1
  have hi (i : labels V p) (n : labels V q) :
      (spectralCorner V p q i.val n.val * P).trace =
      ((spectralCorner V p q i.val n.val * P).rank : ℂ) := by
    let T := spectralCorner V p q i.val n.val
    have ht : T * T = T := by
      simpa only [ite_true,T,spectral_as_resolution,true_and] using
        cornerProjection_product (res V p) (res V q) i i n n
    have hc := (hP.central T (StarAlgebra.mem_adjoin_of_mem ℂ
      (Or.inl ⟨p,q,i.val,n.val,rfl⟩))).eq
    apply idempotent_trace_rank
    change T * P * (T * P) = T * P
    rw [← mul_assoc, mul_assoc T P T,hc,← mul_assoc,ht,mul_assoc,hP.idempotent]
  have h : (∑ i : labels V p, ∑ n : labels V q,
       ((spectralCorner V p q i.val n.val * P).rank : ℂ)) = (P.rank : ℂ) := by
    simp_rw [← hi, ← Matrix.trace_sum, ← Finset.sum_mul,actual_pair_complete,
      one_mul,idempotent_trace_rank hP.idempotent]
  exact_mod_cast h

end
end BoundaryCounts
