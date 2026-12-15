module
public import PartVMomentumSpectralApplication
public import PartV6ExistingMatchedStep
@[expose] public section

/-!
In S.V.6(iv)(d) we evaluate the exact finite momentum change
for definite, diagonal and coherent incoming operators. Full eigenspaces
are derived from each Hermitian momentum operator. No zero-balance,
classical transition law, distinct-eigenvector premise or absolute event
coordinate is supplied.

Generic resolution helpers display completeness/unitarity explicitly;
the Hermitian endpoints discharge completeness by the spectral theorem.
-/
namespace PartV6MomentumEvaluationCases
open BoundaryV2 ChallengeIV PartVInteractionBalance PartVMomentumSpectralApplication
open PartVRegionalResponse PartV2TraceCoherence
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {κ : Type} {α β : Type*} [Fintype κ] [DecidableEq κ]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def cell (P : ProjectionResolution α κ) (Q : ProjectionResolution β κ)
    (U R : Operator κ) (b : β) (a w : α) : ℂ :=
  (block P Q U b a*R*(block P Q U b w)ᴴ).trace

theorem cell_trace (P : ProjectionResolution α κ) (Q : ProjectionResolution β κ)
    (U R : Operator κ) (b : β) (a w : α) :
    cell P Q U R b a w=(R*((block P Q U b w)ᴴ*block P Q U b a)).trace := by
  simpa only [cell,Matrix.mul_assoc] using
    Matrix.trace_mul_comm (block P Q U b a) (R*(block P Q U b w)ᴴ)

theorem column_cross_sum (P : ProjectionResolution α κ) (Q : ProjectionResolution β κ)
    (hP : P.support=1) (U : Operator κ) (b : β) (a : α) :
    (∑ w : α,(block P Q U b w)ᴴ*block P Q U b a)=Uᴴ*block P Q U b a := by
  rw [← Matrix.sum_mul,← Matrix.conjTranspose_sum,block_row_sum P Q hP]
  have hq := Q.orthogonal b b
  simp only [ite_true] at hq
  simp only [block,Matrix.conjTranspose_mul,Q.selfadjoint,Matrix.mul_assoc,
    ← Matrix.mul_assoc (Q.proj b) (Q.proj b),hq]

theorem coherent_resolution_change
    (P : ProjectionResolution α κ) (Q : ProjectionResolution β κ)
    (hP : P.support=1) (hQ : Q.support=1) (U : Matrix.unitaryGroup κ ℂ)
    (R : Operator κ) (nm : α → ℂ) (np : β → ℂ) :
    (adjointAction (U:Operator κ) R*weighted Q np).trace-(R*weighted P nm).trace=
      ∑ b : β,∑ a : α,∑ w : α,(np b-nm a)*cell P Q (U:Operator κ) R b a w := by
  have hu : (U:Operator κ)ᴴ*(U:Operator κ)=1 := Unitary.coe_star_mul_self U
  have he : weighted Q np*(U:Operator κ)-(U:Operator κ)*weighted P nm=
      ∑ b : β,∑ a : α,(np b-nm a) • block P Q (U:Operator κ) b a := by
    rw [← reconstruct_operator P Q hP hQ
      (weighted Q np*(U:Operator κ)-(U:Operator κ)*weighted P nm)]
    simp_rw [weighted_defect_block]
  rw [observable_change]
  have hd : adjointAction (U:Operator κ)ᴴ (weighted Q np)-weighted P nm=
      (U:Operator κ)ᴴ*(weighted Q np*(U:Operator κ)-(U:Operator κ)*weighted P nm) := by
    simp only [adjointAction,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sub,← Matrix.mul_assoc,hu,Matrix.one_mul]
  rw [hd,he]
  simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [cell_trace]
  rw [← Matrix.trace_sum,← Matrix.mul_sum,column_cross_sum P Q hP]

theorem definite_resolution_change
    (P : ProjectionResolution α κ) (Q : ProjectionResolution β κ)
    (hQ : Q.support=1) (U : Matrix.unitaryGroup κ ℂ)
    (R : Operator κ) (nm : α → ℂ) (np : β → ℂ) (a : α)
    (hR : P.proj a*R*P.proj a=R) :
    (adjointAction (U:Operator κ) R*weighted Q np).trace-(R*weighted P nm).trace=
      ∑ b : β,(np b-nm a)*(R*adjointAction (U:Operator κ)ᴴ (Q.proj b)).trace := by
  have hr : R*weighted P nm=nm a • R := by
    calc
      _ = (P.proj a*R*P.proj a)*weighted P nm := by rw [hR]
      _ = nm a • (P.proj a*R*P.proj a) := by
        rw [Matrix.mul_assoc,projection_weighted]
        simp only [Matrix.mul_smul]
      _ = _ := by rw [hR]
  have hs : (∑ b : β,adjointAction (U:Operator κ)ᴴ (Q.proj b))=1 := by
    simp only [adjointAction,Matrix.conjTranspose_conjTranspose,
      ← Matrix.sum_mul,← Matrix.mul_sum,Q.sum_eq,hQ,Matrix.mul_one]
    exact (Unitary.mem_iff.mp U.property).1
  rw [observable_change]
  simp only [Matrix.mul_sub,Matrix.trace_sub,hr,Matrix.trace_smul,smul_eq_mul]
  have hw : adjointAction (U:Operator κ)ᴴ (weighted Q np)=
      ∑ b : β,np b • adjointAction (U:Operator κ)ᴴ (Q.proj b) := by
    simp only [adjointAction,weighted,Matrix.conjTranspose_conjTranspose,
      Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul]
  rw [hw]
  simp only [Matrix.mul_sum,Matrix.trace_sum,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,sub_mul,Finset.sum_sub_distrib]
  congr 1
  rw [← Finset.mul_sum,← Matrix.trace_sum,← Matrix.mul_sum,hs,Matrix.mul_one]

theorem diagonal_resolution_change
    (P : ProjectionResolution α κ) (Q : ProjectionResolution β κ)
    (hQ : Q.support=1) (U : Matrix.unitaryGroup κ ℂ)
    (R : Operator κ) (nm : α → ℂ) (np : β → ℂ)
    (hR : R=∑ a : α,P.proj a*R*P.proj a) :
    (adjointAction (U:Operator κ) R*weighted Q np).trace-(R*weighted P nm).trace=
      ∑ a : α,∑ b : β,(np b-nm a)*
        (R*P.proj a*adjointAction (U:Operator κ)ᴴ (Q.proj b)*P.proj a).trace := by
  have hp (a : α) : P.proj a*(P.proj a*R*P.proj a)*P.proj a=
      P.proj a*R*P.proj a := by
    have hi := P.orthogonal a a
    simp only [ite_true] at hi
    calc
      _ = (P.proj a*P.proj a)*R*(P.proj a*P.proj a) := by noncomm_ring
      _ = _ := by rw [hi]
  have hc (a : α) := definite_resolution_change P Q hQ U
    (P.proj a*R*P.proj a) nm np a (hp a)
  have ht (a : α) (b : β) :
      (P.proj a*R*P.proj a*adjointAction (U:Operator κ)ᴴ (Q.proj b)).trace=
      (R*P.proj a*adjointAction (U:Operator κ)ᴴ (Q.proj b)*P.proj a).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (P.proj a)
      (R*P.proj a*adjointAction (U:Operator κ)ᴴ (Q.proj b))
  have hsum := congrArg (fun X : Operator κ =>
    (adjointAction (U:Operator κ) X*weighted Q np).trace-(X*weighted P nm).trace) hR
  simp only [adjointAction,Matrix.mul_sum,Matrix.sum_mul,Matrix.trace_sum,
    ← Finset.sum_sub_distrib] at hsum
  change ((U:Operator κ)*R*(U:Operator κ)ᴴ*weighted Q np).trace-
    (R*weighted P nm).trace=∑ a : α,∑ b : β,_
  rw [hsum]
  apply Finset.sum_congr rfl
  intro a _
  have ha := hc a
  simp_rw [ht] at ha
  simpa only [adjointAction] using ha

/-- Actual eigenspace resolutions, including all repeated and zero levels.
Hermiticity is the ambient condition on an observable, not conservation. -/
theorem coherent_momentum_change (U : Matrix.unitaryGroup κ ℂ)
    (R A B : Operator κ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (adjointAction (U:Operator κ) R*B).trace-(R*A).trace=
      ∑ b : Level hB,∑ a : Level hA,∑ w : Level hA,
        ((b.val:ℂ)-(a.val:ℂ))*cell (resolution hA) (resolution hB)
          (U:Operator κ) R b a w := by
  simpa only [actual_spectral_weights] using coherent_resolution_change
    (resolution hA) (resolution hB) rfl rfl U R
      (fun a => (a.val:ℂ)) (fun b => (b.val:ℂ))

theorem definite_momentum_change (U : Matrix.unitaryGroup κ ℂ)
    (R A B : Operator κ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (a : Level hA)
    (hR : hermitianSpectralProjector hA a.val*R*hermitianSpectralProjector hA a.val=R) :
    (adjointAction (U:Operator κ) R*B).trace-(R*A).trace=
      ∑ b : Level hB,((b.val:ℂ)-(a.val:ℂ))*
        (R*adjointAction (U:Operator κ)ᴴ (hermitianSpectralProjector hB b.val)).trace := by
  have he := definite_resolution_change
    (resolution hA) (resolution hB) rfl U R
      (fun a => (a.val:ℂ)) (fun b => (b.val:ℂ)) a hR
  simp only [actual_spectral_weights] at he
  simpa only [resolution] using he

theorem diagonal_momentum_change (U : Matrix.unitaryGroup κ ℂ)
    (R A B : Operator κ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hR : R=∑ a : Level hA,
      hermitianSpectralProjector hA a.val*R*hermitianSpectralProjector hA a.val) :
    (adjointAction (U:Operator κ) R*B).trace-(R*A).trace=
      ∑ a : Level hA,∑ b : Level hB,((b.val:ℂ)-(a.val:ℂ))*
        (R*hermitianSpectralProjector hA a.val*
          adjointAction (U:Operator κ)ᴴ (hermitianSpectralProjector hB b.val)*
            hermitianSpectralProjector hA a.val).trace := by
  have hr : R=∑ a : Level hA,(resolution hA).proj a*R*(resolution hA).proj a := hR
  have he := diagonal_resolution_change (resolution hA) (resolution hB) rfl U R
    (fun a => (a.val:ℂ)) (fun b => (b.val:ℂ)) hr
  simp only [actual_spectral_weights] at he
  simpa only [resolution] using he

theorem transition_weight_nonnegative (Q : ProjectionResolution β κ)
    (U R : Operator κ) (hR : R.PosSemidef) (b : β) :
    0≤(R*adjointAction Uᴴ (Q.proj b)).trace := by
  have hq : (Q.proj b).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (Q.proj b)
    simpa only [Q.selfadjoint,Q.orthogonal,ite_true] using h
  exact PartVRegionalCount.positive_pairing _ _ hR
    (by simpa only [adjointAction,Matrix.conjTranspose_conjTranspose] using
      hq.conjTranspose_mul_mul_same U)

theorem transition_weights_sum (Q : ProjectionResolution β κ) (hQ : Q.support=1)
    (U : Matrix.unitaryGroup κ ℂ) (R : Operator κ) :
    (∑ b : β,(R*adjointAction (U:Operator κ)ᴴ (Q.proj b)).trace)=R.trace := by
  simp only [adjointAction,Matrix.conjTranspose_conjTranspose,← Matrix.trace_sum,
    ← Matrix.mul_sum,← Matrix.sum_mul,Q.sum_eq,hQ,Matrix.mul_one]
  have hu : (U:Operator κ)ᴴ*(U:Operator κ)=1 := (Unitary.mem_iff.mp U.property).1
  rw [hu,Matrix.mul_one]

open PartVOccurrenceProducts PartVRegionalCount PartV6SpectralEventCurrent
open PartV6ConditionalMomentumStep PartV6MatchedEventMomentum PartV6ExistingMatchedStep

theorem record_hermitian {σ τ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype τ] [DecidableEq τ] (A : σ → Operator τ)
    (hA : ∀ s,(A s).IsHermitian) : (recordOperator A).IsHermitian := by
  change (recordOperator A)ᴴ=recordOperator A
  rw [record_star]
  exact congrArg recordOperator (funext (fun s => (hA s).eq))

theorem momentum_matrix_hermitian (L : ℕ) (V : Word L → U4)
    (P : Word L → EndM) (a : PauliFourierAmplitude L)
    (aNext : PauliFourierAmplitude (L+1)) (alpha : Fin 4) :
    (recordOperator (momentumObservable L V P a aNext alpha)).IsHermitian := by
  apply record_hermitian
  intro eta
  exact (currentBlock_hermitian (V eta) (P eta)
    (temporalDisplacement L a aNext eta alpha)).submatrix
      (fun p : Copies Source 1 => p.1)

theorem before_hermitian (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (P : Word L → EndM) (alpha : Fin 4) :
    (recordOperator (beforeMomentum W a k L j mu P alpha)).IsHermitian :=
  momentum_matrix_hermitian _ _ _ _ _ _

theorem after_hermitian (W : WindowUnitaryFamily) (a : EventCoefficientFamily)
    (k L : ℕ) (j : Word k) (mu : Fin 4) (P : Word L → EndM) (alpha : Fin 4) :
    (recordOperator (afterMomentum W a k L j mu P alpha)).IsHermitian :=
  momentum_matrix_hermitian _ _ _ _ _ _

/-- The approved general coherent formula applied to the earlier actual
momentum definition and same RECEIVING event on both endpoints. The
event coefficient family is still an explicit upstream argument; this
application does not purport to derive it from W or prove a zero balance. -/
theorem existing_current_coherent_evaluation (W : WindowUnitaryFamily)
    (a : EventCoefficientFamily) (k L : ℕ) (j : Word k) (mu : Fin 4)
    (Pm Pp : Word L → EndM) (alpha : Fin 4) :
    let hm := before_hermitian W a k L j mu Pm alpha
    let hp := after_hermitian W a k L j mu Pp alpha
    let R := selectedSource W a k L j mu {0}
    let U := childComparison W k j L 1 mu
    existingMatchedChange W a k L j mu Pm Pp alpha=
      ∑ b : Level hp,∑ s : Level hm,∑ w : Level hm,
        ((b.val:ℂ)-(s.val:ℂ))*cell (resolution hm) (resolution hp)
          (U:Operator (Word L × Copies Source 1)) R b s w := by
  dsimp only
  rw [existing_matched_current_pairing,← observable_change]
  exact coherent_momentum_change _ _ _ _ _ _













end
end PartV6MomentumEvaluationCases
