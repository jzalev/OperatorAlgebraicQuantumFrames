module
public import PartVEventRadialResponse
public import PartVPositiveTensor
public import PartVDistanceResponse
@[expose] public section

/-! V.6(i), (ii), (iv): prefix histories, change of pair separation, and escape
from a proposed binding radius. The binding criterion is quantified over actual
continuations; no sector is assumed to satisfy it. -/
namespace PartV6FramePairCheck
open BoundaryV2 ChallengeIV
open scoped BigOperators Matrix ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Split a full word at its first departure from a specified child of h. -/
def cousinWords (r n : ℕ) (h : Word r) (μ : Fin 4) :=
  {i : Word ((r+1)+n) //
    ((splitWord (r+1) n i).1).1 = h ∧ ((splitWord (r+1) n i).1).2 ≠ μ}

def cousinEquiv (r n : ℕ) (h : Word r) (μ : Fin 4) :
    cousinWords r n h μ ≃ {ν : Fin 4 // ν ≠ μ} × Word n where
  toFun i := (⟨((splitWord (r+1) n i.val).1).2, i.property.2⟩,
    (splitWord (r+1) n i.val).2)
  invFun q := ⟨(splitWord (r+1) n).symm ((h, q.1.val), q.2), by simp [q.1.property]⟩
  left_inv i := by
    apply Subtype.ext
    apply (splitWord (r+1) n).injective
    simp only [Equiv.apply_symm_apply]
    exact Prod.ext (Prod.ext i.property.1.symm rfl) rfl
  right_inv q := by simp

theorem cousin_count (r n : ℕ) (h : Word r) (μ : Fin 4) :
    Nat.card (cousinWords r n h μ) = 3 * 4^n := by
  classical
  rw [Nat.card_congr (cousinEquiv r n h μ), Nat.card_eq_fintype_card,
    Fintype.card_prod, word_card]
  have hthree : Fintype.card {ν : Fin 4 // ν ≠ μ} = 3 := by
    fin_cases μ <;> decide
  rw [hthree]

/-- Count the continuations of any fixed prefix, including a fixed first
symbol. Thus exactly one quarter of positive-grade words share that symbol. -/
theorem prefix_count (r n : ℕ) (h : Word r) :
    Nat.card {i : Word (r+n) // (splitWord r n i).1=h} = 4^n := by
  let e : {i : Word (r+n) // (splitWord r n i).1=h} ≃ Word n :=
    { toFun := fun i => (splitWord r n i.val).2
      invFun := fun v => ⟨(splitWord r n).symm (h,v), by simp⟩
      left_inv := fun i => by
        apply Subtype.ext
        apply (splitWord r n).injective
        simp only [Equiv.apply_symm_apply]
        exact Prod.ext i.property.symm rfl
      right_inv := fun v => by simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, word_card]

theorem common_kernel (W : WindowUnitaryFamily) (r : ℕ) (h : Word r)
    (n m : ℕ) (a : Word n) (b : Word m) (D : M) :
    adjointAction (PartVCarrierAdvance.relative W r h n m a b)
      (adjointAction (sharedRootWindowTransport W r h n a) D) =
      adjointAction (sharedRootWindowTransport W r h m b) D := by
  rw [adjointAction_comp, PartVCarrierAdvance.relative, Matrix.mul_assoc,
    (sharedRootWindowTransport_unitary W r h n a).1, Matrix.mul_one]

/-- Translation of the observer cancels, even when the event-basis map is not
an isometry for the three spatial components. -/
theorem displacement_translation (L : EventPoint →ₗ[ℝ] EventPoint)
    (origin a b : EventPoint) :
    (origin + L b) - (origin + L a) = L (b-a) := by rw [map_sub]; abel

/-- One matched mass level has the same scalar in the two snapshots.
The temporal columns themselves are the inputs to this covariance identity. -/
theorem temporal_momentum_change (L : EventPoint →ₗ[ℝ] EventPoint)
    (massLevel : ℝ) (uMinus uPlus : EventPoint) :
    L (Real.sqrt massLevel • uPlus) - Real.sqrt massLevel • uMinus =
      Real.sqrt massLevel • (L uPlus - uMinus) := by rw [map_smul, smul_sub]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private theorem square_pullback (U X : Operator ι) (hU : IsMatrixUnitary U) :
    adjointAction Uᴴ (X*X) = adjointAction Uᴴ X * adjointAction Uᴴ X := by
  simp only [adjointAction, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc U Uᴴ, hU.2, Matrix.one_mul]

theorem pair_mean_square_change (ρ U : Operator ι) (hU : IsMatrixUnitary U)
    (incoming receiving : Fin 3 → Operator ι) :
    let δ := fun i => adjointAction Uᴴ (receiving i) - incoming i
    ((adjointAction U ρ) * ∑ i, receiving i * receiving i).trace -
      (ρ * ∑ i, incoming i * incoming i).trace =
      ∑ i, (ρ * (incoming i * δ i + δ i * incoming i + δ i * δ i)).trace := by
  dsimp only
  rw [Finset.mul_sum, Finset.mul_sum, Matrix.trace_sum, Matrix.trace_sum,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [PartVRegionalResponse.observable_change, square_pullback U _ hU]
  congr 2
  noncomm_ring

local instance sourceDecidableEq (m : ℕ) :
    DecidableEq (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) :=
  PartVOccurrenceProducts.copiesDecidableEq _ m

/-- Both represented occurrences carry the same child comparison on their
own factors. The terminal factor indexed by Unit is the empty tensor product. -/
theorem two_occurrence_comparison (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (μ : Fin 4) :
    let V : Operator PartVOccurrenceProducts.Source := PartVActualCarrierAdvance.nextComparison W k 0 j () μ
    (PartVRegionalResponse.childComparison W k j L 2 μ).val =
      (1 : Operator (Word L)) ⊗ₖ (V ⊗ₖ (V ⊗ₖ (1 : Operator Unit))) := rfl

/-- Specialization to the same selected density and actual window comparison
used to compute the V.4 regional response. -/
theorem actual_pair_mean_square_change (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (μ : Fin 4)
    (incoming receiving : Fin 3 → Operator (Word L × PartVOccurrenceProducts.Copies
      PartVOccurrenceProducts.Source m)) :
    let ρ := PartVRegionalResponse.incomingSource W k j L m μ
    let U := PartVRegionalResponse.childComparison W k j L m μ
    let δ := fun i => adjointAction (U : Operator _)ᴴ (receiving i) - incoming i
    (adjointAction (U : Operator _) ρ * ∑ i, receiving i * receiving i).trace -
      (ρ * ∑ i, incoming i * incoming i).trace =
      ∑ i, (ρ * (incoming i * δ i + δ i * incoming i + δ i * δ i)).trace := by
  exact pair_mean_square_change _ _ (Unitary.mem_iff.mp
    (PartVRegionalResponse.childComparison W k j L m μ).property) _ _

/-- Two coordinates on each common spectral component. This computes the
expectation of squared separations on those components, for a joint density
with arbitrary coherences. It requires a joint position assignment. -/
theorem joint_separation_expectation (ρ : Operator ι) (a b : ι → EventPoint) :
    let Y := fun d : Fin 3 => coordinateObservable (fun i => b i - a i) d.succ
    (ρ * ∑ d : Fin 3, Y d * Y d).trace =
      ∑ i : ι, ρ i i * ∑ d : Fin 3, ((b i d.succ - a i d.succ : ℝ) : ℂ)^2 := by
  dsimp only
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp only [coordinateObservable, Matrix.diagonal_mul_diagonal, Matrix.trace, Matrix.diag,
    Matrix.mul_diagonal, Pi.sub_apply, pow_two]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- Each matched pair is resolved on a common configuration before its
squared spatial distance is averaged. Both arrays use the same word. -/
def resolvedRadiusSq {ω : Type*} (a b : ω → EventPoint) (η : ω) : ℂ :=
  ∑ d : Fin 3, ((b η d.succ - a η d.succ : ℝ) : ℂ)^2

/-- With the generated selected state and its actual comparison, the change
in a pair's record-resolved radius is the incoming-weighted sum of its two
snapshot radius differences. The two positions per record are inputs. -/
theorem generated_radius_change (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (μ : Fin 4) (a b aNext bNext : Word L → EventPoint) :
    let ρ := PartVRegionalResponse.incomingSource W k j L m μ
    let U := PartVRegionalResponse.childComparison W k j L m μ
    let Iocc := (1 : Operator (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m))
    let old := Matrix.diagonal (resolvedRadiusSq a b)
    let new := Matrix.diagonal (resolvedRadiusSq aNext bNext)
    (adjointAction (U : Operator _) ρ * (new ⊗ₖ Iocc)).trace -
      (ρ * (old ⊗ₖ Iocc)).trace =
      ∑ p, ρ p p * (resolvedRadiusSq aNext bNext p.1 - resolvedRadiusSq a b p.1) := by
  dsimp only
  rw [PartVRegionalResponse.observable_change, PartVEventRadialResponse.receiving_record_pullback]
  have tensorDiag (f : Word L → ℂ) :
      Matrix.diagonal f ⊗ₖ (1 : Operator (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m)) =
        Matrix.diagonal (fun p => f p.1) := by
    rw [← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    simp
  rw [tensorDiag, tensorDiag, Matrix.diagonal_sub]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]

/-- Positive spectral square root, expressed in the same eigenbasis used
by the existing Part V positive-state factorization. -/
def densitySqrt {ρ : Operator ι} (positive : ρ.PosSemidef) : Operator ι :=
  let U : Operator ι := positive.isHermitian.eigenvectorUnitary
  U * (Matrix.diagonal fun i => (Real.sqrt (positive.isHermitian.eigenvalues i) : ℂ)) * Uᴴ

private theorem densitySqrt_star {ρ : Operator ι} (positive : ρ.PosSemidef) :
    (densitySqrt positive)ᴴ = densitySqrt positive := by
  simp [densitySqrt, Matrix.conjTranspose_mul, Matrix.mul_assoc, Pi.star_def]

private theorem densitySqrt_square {ρ : Operator ι} (positive : ρ.PosSemidef) :
    densitySqrt positive * densitySqrt positive = ρ := by
  let U : Operator ι := positive.isHermitian.eigenvectorUnitary
  let D : Operator ι := Matrix.diagonal fun i =>
    (Real.sqrt (positive.isHermitian.eigenvalues i) : ℂ)
  have hU : Uᴴ * U = 1 := (Unitary.mem_iff.mp positive.isHermitian.eigenvectorUnitary.property).1
  have hd : D*D = Matrix.diagonal fun i => (positive.isHermitian.eigenvalues i : ℂ) := by
    dsimp only [D]; rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i
    change (Real.sqrt _ : ℂ) * (Real.sqrt _ : ℂ) = _
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (positive.eigenvalues_nonneg i)]
  change (U*D*Uᴴ)*(U*D*Uᴴ)=ρ
  calc
    _ = U*(D*(Uᴴ*U)*D)*Uᴴ := by simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hU, Matrix.mul_one, hd]; exact positive.isHermitian.spectral_theorem.symm

/-- Loss through an orthogonal survival-and-distance projection is the square
of the Hilbert–Schmidt norm of the escaped amplitude, in trace convention.
K may map the source and receiver spaces of different dimensions. -/
theorem escape_square (ρ : Operator ι) (positive : ρ.PosSemidef)
    (K : Matrix κ ι ℂ) (B : Operator κ) (selfadj : B.IsHermitian) (idem : B*B=B) :
    let X := (1-B)*K*densitySqrt positive
    ((1-B)*(K*ρ*Kᴴ)).trace = (Xᴴ*X).trace := by
  let Q := 1-B
  have hQ : Qᴴ=Q := by simp [Q, selfadj.eq]
  have hQQ : Q*Q=Q := by dsimp [Q]; rw [sub_mul, one_mul, mul_sub, mul_one, idem, sub_self, sub_zero]
  let S := densitySqrt positive
  have hS : Sᴴ = S := densitySqrt_star positive
  have hSS : S*S=ρ := densitySqrt_square positive
  change (Q*(K*ρ*Kᴴ)).trace = (((Q*K*S)ᴴ)*(Q*K*S)).trace
  rw [Matrix.trace_mul_comm ((Q*K*S)ᴴ)]
  have hfactor : (Q*K*S)*(Q*K*S)ᴴ = (Q*(K*ρ*Kᴴ))*Q := by
    simp only [Matrix.conjTranspose_mul, hS, hQ, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc S S, hSS]
  rw [hfactor, Matrix.trace_mul_comm (Q*(K*ρ*Kᴴ)) Q, ← Matrix.mul_assoc Q Q, hQQ]

/-- On each jointly resolved configuration keep the represented survival
projector precisely when the two event positions lie within the radius. -/
def pairInside (a b : ι → EventPoint) (R : ℝ) (S : ι → Operator κ) : Operator (ι × κ) :=
  PartVRegionalCount.recordOperator (fun η =>
    if PartVDistanceResponse.spatialDistance (a η) (b η) ≤ R then S η else 0)

theorem pairInside_projector (a b : ι → EventPoint) (R : ℝ) (S : ι → Operator κ)
    (hstar : ∀ η, (S η).IsHermitian) (hid : ∀ η, S η * S η = S η) :
    (pairInside a b R S).IsHermitian ∧ pairInside a b R S * pairInside a b R S = pairInside a b R S := by
  constructor
  · change (pairInside a b R S)ᴴ = pairInside a b R S
    unfold pairInside
    rw [PartVRegionalCount.record_star]
    congr 1
    funext η
    by_cases hin : PartVDistanceResponse.spatialDistance (a η) (b η) ≤ R
    · simp [hin, (hstar η).eq]
    · simp [hin]
  · unfold pairInside
    rw [PartVRegionalCount.record_mul]
    congr 1
    funext η
    split <;> simp [*]

/-- On a selected generated branch both the selected density's positivity
and the survival-and-radius operator's projection properties are discharged. -/
theorem generated_escape_square (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (μ : Fin 4) (a b : Word L → EventPoint) (R : ℝ)
    (S : Word L → Operator (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m))
    (hstar : ∀ η, (S η).IsHermitian) (hid : ∀ η, S η*S η=S η) :
    let ρ := PartVRegionalResponse.incomingSource W k j L m μ
    let hρ := PartVRegionalResponse.incomingSource_positive W k j L m μ
    let U := (PartVRegionalResponse.childComparison W k j L m μ).val
    let B := pairInside a b R S
    let X := (1-B)*U*densitySqrt hρ
    ((1-B)*adjointAction U ρ).trace = (Xᴴ*X).trace := by
  exact escape_square _ _ _ _ (pairInside_projector a b R S hstar hid).1
    (pairInside_projector a b R S hstar hid).2

theorem bound_on_all_paths_iff {Path : Type*} (ρ : Operator ι) (positive : ρ.PosSemidef)
    (K : Path → Matrix κ ι ℂ) (B : Path → Operator κ)
    (selfadj : ∀ η, (B η).IsHermitian) (idem : ∀ η, B η*B η=B η) :
    (∀ η, ((1-B η)*(K η*ρ*(K η)ᴴ)).trace=0) ↔
    ∀ η, (1-B η)*K η*densitySqrt positive=0 := by
  apply forall_congr'
  intro η
  rw [escape_square ρ positive (K η) (B η) (selfadj η) (idem η)]
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff

/-- The whole image of the initial density square root lies in every escape
kernel exactly when this particular density has zero escape along every path. -/
theorem full_support_binding_iff {Path : Type*} (ρ : Operator ι) (positive : ρ.PosSemidef)
    (K : Path → Matrix κ ι ℂ) (B : Path → Operator κ)
    (selfadj : ∀ η, (B η).IsHermitian) (idem : ∀ η, B η*B η=B η) :
    (∀ η, ((1-B η)*(K η*ρ*(K η)ᴴ)).trace=0) ↔
    ∀ η (v : ι → ℂ), ((1-B η)*K η).mulVec ((densitySqrt positive).mulVec v) = 0 := by
  rw [bound_on_all_paths_iff ρ positive K B selfadj idem]
  constructor
  · intro h η v
    rw [Matrix.mulVec_mulVec, h η, Matrix.zero_mulVec]
  · intro h η
    ext i j
    have hj := congrFun (h η (Pi.single j 1)) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one] at hj
    exact hj

/-- Existence of some nonzero bound positive operator is a different claim
from binding a specified density. A common kernel column produces that
positive operator as a rank-one outer product, without rescaling. -/
theorem bound_state_exists_iff {Path : Type*}
    (K : Path → Matrix κ ι ℂ) (B : Path → Operator κ)
    (selfadj : ∀ η, (B η).IsHermitian) (idem : ∀ η, B η*B η=B η) :
    (∃ ρ : Operator ι, ρ ≠ 0 ∧ ρ.PosSemidef ∧
      ∀ η, ((1-B η)*(K η*ρ*(K η)ᴴ)).trace=0) ↔
    ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ η, ((1-B η)*K η).mulVec v=0 := by
  classical
  constructor
  · rintro ⟨ρ, hρ, pos, h⟩
    have hs := (full_support_binding_iff ρ pos K B selfadj idem).mp h
    have hv : ∃ v : ι → ℂ, (densitySqrt pos).mulVec v ≠ 0 := by
      by_contra! allzero
      have hS : densitySqrt pos = 0 := by
        ext i j
        have hj := congrFun (allzero (Pi.single j 1)) i
        rw [Matrix.mulVec_single_one] at hj
        exact hj
      apply hρ
      rw [← densitySqrt_square pos, hS, Matrix.zero_mul]
    obtain ⟨v,hv⟩ := hv
    exact ⟨(densitySqrt pos).mulVec v, hv, fun η => hs η v⟩
  · rintro ⟨v, hv, hk⟩
    let C : Matrix ι Unit ℂ := fun i _ => v i
    have hC : C ≠ 0 := by
      intro hz
      apply hv
      funext i
      exact congrFun (congrFun hz i) ()
    refine ⟨C*Cᴴ, ?_, Matrix.posSemidef_self_mul_conjTranspose C, ?_⟩
    · intro hz
      exact hC (Matrix.self_mul_conjTranspose_eq_zero.mp hz)
    · intro η
      have hprod : (((1-B η)*K η)*C) = 0 := by
        ext i j
        exact congrFun (hk η) i
      calc
        ((1-B η)*(K η*(C*Cᴴ)*(K η)ᴴ)).trace =
            (((((1-B η)*K η)*C)*Cᴴ)*(K η)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = (0 : ℂ) := by rw [hprod, Matrix.zero_mul, Matrix.zero_mul, Matrix.trace_zero]

/-- Splitting survival from selection loss on a complete or incomplete
family. When the selected components exhaust the dilation, the first term
on the right vanishes. -/
theorem survival_weight_accounting {Path : Type*} [Fintype Path]
    (ρ : Operator ι) (K : Path → Matrix κ ι ℂ) (B : Path → Operator κ) :
    ρ.trace - (∑ η, ((B η)*(K η*ρ*(K η)ᴴ)).trace) =
      (ρ * (1-∑ η, (K η)ᴴ*K η)).trace +
      ∑ η, ((1-B η)*(K η*ρ*(K η)ᴴ)).trace := by
  have h (η : Path) : (ρ * ((K η)ᴴ*K η)).trace = (K η*ρ*(K η)ᴴ).trace := by
    calc
      _ = (((K η)ᴴ*K η)*ρ).trace := Matrix.trace_mul_comm ρ ((K η)ᴴ*K η)
      _ = ((K η)ᴴ*(K η*ρ)).trace := by rw [Matrix.mul_assoc]
      _ = _ := Matrix.trace_mul_comm (K η)ᴴ (K η*ρ)
  simp only [mul_sub, Matrix.mul_one, Matrix.trace_sub, Finset.mul_sum, Matrix.trace_sum,
    sub_mul, Matrix.one_mul, Finset.sum_sub_distrib, h]
  abel


















end
end PartV6FramePairCheck
