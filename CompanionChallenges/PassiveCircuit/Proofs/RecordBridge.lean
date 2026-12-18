module
public import NetworkTail
@[expose] public section

/-!
# D033 to D055–D056 and the D061 snapshot with no carrier factors

At multiplicity zero the retained inclusion and carrier frame are identities.
The unnormalized joint operator keeps the prefix weight and every pair of
suffix indices. After a positive-weight prefix, the normalized record and
the receiving temporal corner reproduce the entire local coherent state.
-/
namespace PalomarChallenge.RecordBridge
open Part8Draft Part9Draft Part9Draft.FutureMarginal NetworkTail
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (V : ParentDirections) (h : ℕ) (ell : Word h) (k : ℕ) (j : Word k) (L : ℕ)

/-- All off-diagonal entries, even when the prefix has zero weight. -/
theorem prefix_entry (η ξ : Word L) :
    prefixMatrix V k j L η ξ =
      (historyWeight V 0 () k j : ℂ) * Matrix.trace (omegaBlock V k j L η ξ) := by
  unfold prefixMatrix historyMatrix
  rw [prefix_factor, Matrix.trace_smul, smul_eq_mul]

/-- No retained factor is present at m = 0. -/
theorem joint_prefix :
    jointState V h ell k j L 0 = recordLift L 0 (prefixMatrix V k j L) := by
  let J : Operator (Word L × Unit) := jointRecord V k j L 0
  change adjointAction ((1 : Operator (Word L)) ⊗ₖ (1 : Operator Unit))
    (((1 : Operator (Word L)) ⊗ₖ (1 : Operator Unit))ᴴ * J *
      ((1 : Operator (Word L)) ⊗ₖ (1 : Operator Unit))) =
      (prefixMatrix V k j L ⊗ₖ (1 : Operator Unit))
  rw [Matrix.one_kronecker_one, Matrix.conjTranspose_one, Matrix.one_mul,
      Matrix.mul_one, adjointAction, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one]
  ext ⟨η,⟨⟩⟩ ⟨ξ,⟨⟩⟩ : 1
  rw [Matrix.kroneckerMap_apply, Matrix.one_apply_eq, mul_one]
  rfl

theorem joint_entry (η ξ : Word L) :
    jointState V h ell k j L 0 (η,()) (ξ,()) =
      (historyWeight V 0 () k j : ℂ) * Matrix.trace (omegaBlock V k j L η ξ) := by
  rw [joint_prefix, recordLift, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      mul_one, prefix_entry]

theorem prefix_mass (hu : UnitaryDirections V) :
    Matrix.trace (prefixMatrix V k j L) = (historyWeight V 0 () k j : ℂ) := by
  have ha : Matrix.trace (prefixMatrix V k j L) =
      (historyWeight V 0 () k j : ℂ) * Matrix.trace (Omega V k j L) := by
    simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, prefix_entry, Finset.mul_sum]
    rfl
  rw [ha, Omega_trace V hu, mul_one]

theorem joint_mass (hu : UnitaryDirections V) :
    Matrix.trace (jointState V h ell k j L 0) = (historyWeight V 0 () k j : ℂ) := by
  rw [joint_prefix, recordLift, Matrix.trace_kronecker, prefix_mass V k j L hu]
  change _ * Matrix.trace (1 : Operator Unit) = _
  simp

theorem future_entry (hu : UnitaryDirections V) (hp : 0 < historyWeight V 0 () k j)
    (η ξ : Word L) :
    futureRecord V k j L η ξ = Matrix.trace (omegaBlock V k j L η ξ) := by
  have hw : (historyWeight V 0 () k j : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [futureRecord, Matrix.smul_apply, prefix_mass V k j L hu, prefix_entry,
      smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hw, one_mul]

/-- The receiving residual carries the temporal line. The complete operator
is recoverable from the normalized record, including its coherences. -/
theorem receiving_state (hu : UnitaryDirections V) (hp : 0 < historyWeight V 0 () k j) :
    Omega V k j L = futureRecord V k j L ⊗ₖ pauliLine 0 := by
  have ht : Matrix.trace (pauliLine 0) = 1 := by
    norm_num [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, pauliLine, rawOuter, pauli, vec, Matrix.vecMulVec_apply]
  ext ⟨η,a⟩ ⟨ξ,b⟩ : 1
  rw [Matrix.kroneckerMap_apply, future_entry V k j L hu hp]
  change omegaBlock V k j L η ξ a b = _
  rw [omega_overlap, Matrix.trace_smul, ht, smul_eq_mul, mul_one,
      Matrix.smul_apply, smul_eq_mul]

theorem normalized_joint (hu : UnitaryDirections V) :
    (Matrix.trace (jointState V h ell k j L 0))⁻¹ • jointState V h ell k j L 0 =
      recordLift L 0 (futureRecord V k j L) := by
  rw [joint_mass V h ell k j L hu, joint_prefix, futureRecord,
    prefix_mass V k j L hu, recordLift, recordLift, Matrix.smul_kronecker]

/-- Any record observable can be evaluated before or after lifting to the
empty carrier tensor product. -/
theorem joint_expectation (A : Operator (Word L)) :
    Matrix.trace (jointState V h ell k j L 0 * recordLift L 0 A) =
      Matrix.trace (prefixMatrix V k j L * A) := by
  rw [joint_prefix, recordLift, recordLift, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, Matrix.trace_kronecker]
  change _ * Matrix.trace (1 : Operator Unit) = _
  simp

theorem atomic_weight (η : Word L) :
    Matrix.trace (jointState V h ell k j L 0 * recordLift L 0 (E η η)) =
      (historyWeight V 0 () k j : ℂ) * (historyWeight V k j L η : ℂ) := by
  have ht : Matrix.trace (pauliLine 0) = 1 := by
    norm_num [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, pauliLine, rawOuter, pauli, vec, Matrix.vecMulVec_apply]
  rw [atomicWeight_source]
  change Matrix.trace (fun _ _ : Unit => jointState V h ell k j L 0 (η,()) (η,())) = _
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_unique]
  rw [joint_entry, omega_overlap, Matrix.trace_smul, ht, smul_eq_mul, mul_one,
      weight_overlap V k j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- D061 evaluates the local suffix weights with their common prefix factor. -/
theorem regional_numerator (x : EventQuery L) (o : Word L → ℂ) (M : Set EventPoint) :
    eventNumerator L 0 (jointState V h ell k j L 0) x o M =
      (historyWeight V 0 () k j : ℂ) *
        eventPushforward L x (fun η => (historyWeight V k j L η : ℂ) * o η) M := by
  classical
  rw [event_pushforward, eventPushforward, eventPushforward, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  rw [atomic_weight]
  split <;> simp [mul_assoc]

/-- For any operator A on the continuation register, the incoming D056
expectation equals the D033 local expectation times the prefix weight.
There is no dephasing of A or Omega in this comparison. -/
theorem coherent_expectation (A : Operator (Word L)) :
    Matrix.trace (jointState V h ell k j L 0 * recordLift L 0 A) =
      (historyWeight V 0 () k j : ℂ) *
        Matrix.trace (Omega V k j L * (A ⊗ₖ (1 : WindowOperator))) := by
  rw [joint_expectation]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    prefix_entry, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  simp only [Omega, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]

/-- In the passive description the same expectation is read on the
original blank register and temporal window, with the test pulled back
through the already specified network. -/
theorem passive_expectation (A : Operator (Word L)) :
    let N := BranchNetwork.network V k j L
    let B := BranchNetwork.prepare L
    Matrix.trace (jointState V h ell k j L 0 * recordLift L 0 A) =
      (historyWeight V 0 () k j : ℂ) *
        Matrix.trace ((B * pauliLine 0 * Bᴴ) *
          adjointAction Nᴴ (A ⊗ₖ (1 : WindowOperator))) := by
  dsimp only
  rw [coherent_expectation, ← BranchNetwork.joint_state, Matrix.conjTranspose_mul, adjointAction,
      Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (BranchNetwork.network V k j L)]
  simp only [Matrix.mul_assoc]

theorem regional_weight (x : EventQuery L) (M : Set EventPoint) :
    eventWeight L 0 (jointState V h ell k j L 0) x M =
      (historyWeight V 0 () k j : ℂ) *
        eventPushforward L x (fun η => (historyWeight V k j L η : ℂ)) M := by
  simp only [eventWeight, regional_numerator, mul_one]

/-- D061 uses this quotient at positive event weight. The prefix factor
cancels when it is positive. -/
theorem conditional_snapshot (hp : 0 < historyWeight V 0 () k j)
    (x : EventQuery L) (o : Word L → ℂ) (p : EventPoint) :
    snapshotValue L 0 (jointState V h ell k j L 0) x o p =
      eventPushforward L x (fun η => (historyWeight V k j L η : ℂ) * o η) {p} /
      eventPushforward L x (fun η => (historyWeight V k j L η : ℂ)) {p} := by
  have hw : (historyWeight V 0 () k j : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [snapshotValue, regional_numerator, regional_weight, mul_div_mul_left _ _ hw]

#print axioms joint_entry
#print axioms joint_mass
#print axioms receiving_state
#print axioms passive_expectation
#print axioms conditional_snapshot

end
end PalomarChallenge.RecordBridge
