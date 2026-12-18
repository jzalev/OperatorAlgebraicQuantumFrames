module
public import BranchNetwork
public import FutureMarginal
@[expose] public section

/-!
# A prefix cut of the full recorded circuit

The output prefix u controls the remaining circuit. The input prefix v
can be independent, and fresh registers need not be blank. All sums below
contract the intermediate carrier alone.
-/
namespace PalomarChallenge.NetworkTail
open BranchNetwork Part9Draft.FutureMarginal
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (V : ParentDirections)

/-- Associativity of addresses as seen by an arbitrary family of windows. -/
theorem address_assoc (d : ℕ) (h : Word d) (k : ℕ) (u : Word k) (L : ℕ) (η : Word L) :
    V (d+(k+L)) (appendWord h (k+L) (appendWord u L η)) =
    V ((d+k)+L) (appendWord (appendWord h k u) L η) := by
  induction L generalizing V with
  | zero => rfl
  | succ L ih =>
    obtain ⟨η,μ⟩ := η
    exact ih (fun n w => V (n+1) (w,μ)) η

theorem empty_prefix (k : ℕ) (u : Word k) :
    V (0+k) (appendWord (k:=0) () k u) = V k u := by
  induction k generalizing V with
  | zero => cases u; rfl
  | succ k ih =>
    obtain ⟨u,μ⟩ := u
    exact ih (fun n w => V (n+1) (w,μ)) u

/-- Local carrier operator at fixed output and input records. -/
def carrier (d : ℕ) (h : Word d) (k : ℕ) (u v : Word k) : WindowOperator :=
  fun a b => network V d h k (u,a) (v,b)

theorem carrier_step (d : ℕ) (h : Word d) (k : ℕ) (u v : Word k) (μ ν : Fin 4) :
    carrier V d h (k+1) (u,μ) (v,ν) =
    dilationBlock (closedDilation (V (d+k) (appendWord h k u))) μ ν * carrier V d h k u v := by
  ext a b : 1
  unfold carrier
  rw [network, step_entry, Matrix.mul_apply]
  rfl

/-- Exact factorization of each carrier block at an arbitrary cut and root. -/
theorem carrier_split (d : ℕ) (h : Word d) (k : ℕ) (u v : Word k) (L : ℕ) (η ξ : Word L) :
    carrier V d h (k+L) (appendWord u L η) (appendWord v L ξ) =
    carrier V (d+k) (appendWord h k u) L η ξ * carrier V d h k u v := by
  induction L with
  | zero =>
    cases η; cases ξ
    have e : carrier V (d+k) (appendWord h k u) 0 () () = 1 := by
      ext a b : 1
      simp [carrier, network, Matrix.one_apply]
    rw [e, Matrix.one_mul]
    rfl
  | succ L ih =>
    obtain ⟨η,μ⟩ := η
    obtain ⟨ξ,ν⟩ := ξ
    change carrier V d h ((k+L)+1) (appendWord u L η,μ) (appendWord v L ξ,ν) = _
    rw [carrier_step, address_assoc V d h k u L η, ih, carrier_step, Matrix.mul_assoc]

theorem root_carrier (k : ℕ) (u : Word k) (L : ℕ) (η ξ : Word L) :
    carrier V (0+k) (appendWord (k:=0) () k u) L η ξ = carrier V k u L η ξ :=
  empty_prefix (fun n w => carrier V n w L η ξ) k u

/-- Paired prefix cut, including nonblank inputs and off-diagonal blocks. -/
theorem network_split (k : ℕ) (u v : Word k) (L : ℕ) (η ξ : Word L) (a b : WindowIndex) :
    network V 0 () (k+L) (appendWord u L η,a) (appendWord v L ξ,b) =
      ∑ c, network V k u L (η,a) (ξ,c) * network V 0 () k (u,c) (v,b) := by
  change carrier V 0 () (k+L) (appendWord u L η) (appendWord v L ξ) a b = _
  rw [carrier_split, root_carrier, Matrix.mul_apply]
  rfl

theorem blank_append (k L : ℕ) :
    appendWord (blank k) L (blank L) = blank (k+L) := by
  induction L with
  | zero => rfl
  | succ L ih =>
    change (appendWord (blank k) L (blank L), (0:Fin 4)) = (blank (k+L), (0:Fin 4))
    rw [ih]

theorem blank_carrier (d : ℕ) (h : Word d) (L : ℕ) (η : Word L) :
    carrier V d h L η (blank L) = continuation V d h L η := by
  ext a b : 1
  exact blank_entry V d h L η a b

theorem continuation_split_at (d : ℕ) (h : Word d) (k : ℕ) (u : Word k) (L : ℕ) (η : Word L) :
    continuation V d h (k+L) (appendWord u L η) =
    continuation V (d+k) (appendWord h k u) L η * continuation V d h k u := by
  rw [← blank_carrier, ← blank_append, carrier_split, blank_carrier, blank_carrier]

theorem continuation_split (k : ℕ) (u : Word k) (L : ℕ) (η : Word L) :
    continuation V 0 () (k+L) (appendWord u L η) =
    continuation V k u L η * continuation V 0 () k u := by
  rw [continuation_split_at, empty_prefix (fun n w => continuation V n w L η) k u]

theorem omega_split (k : ℕ) (u v : Word k) (L : ℕ) (η ξ : Word L) :
    omegaBlock V 0 () (k+L) (appendWord u L η) (appendWord v L ξ) =
    continuation V k u L η * omegaBlock V 0 () k u v * (continuation V k v L ξ)ᴴ := by
  unfold omegaBlock
  rw [continuation_split, continuation_split, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- The prefix carries its scalar weight times the canonical recording corner.
This equality also covers prefixes of zero weight. -/
theorem prefix_weighted_line (k : ℕ) (u : Word k) :
    omegaBlock V 0 () k u u = (historyWeight V 0 () k u : ℂ) • pauliLine 0 := by
  rw [omega_overlap, weight_overlap, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]

/-- A prefix cut preserves every coherence between the two suffix labels. -/
theorem prefix_factor (k : ℕ) (u : Word k) (L : ℕ) (η ξ : Word L) :
    omegaBlock V 0 () (k+L) (appendWord u L η) (appendWord u L ξ) =
    (historyWeight V 0 () k u : ℂ) • omegaBlock V k u L η ξ := by
  rw [omega_split, prefix_weighted_line, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem weight_factor (k : ℕ) (u : Word k) (L : ℕ) (η : Word L) :
    historyWeight V 0 () (k+L) (appendWord u L η) =
    historyWeight V 0 () k u * historyWeight V k u L η := by
  unfold historyWeight
  rw [prefix_factor, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rfl

/-- Conditioning the entire joint circuit on u gives the full local state
including its off-diagonal suffix entries. Only the prefix must be positive. -/
theorem conditioned_state (k : ℕ) (u : Word k) (L : ℕ)
    (hp : 0 < historyWeight V 0 () k u) :
    let e : Word L × WindowIndex → Word (k+L) × WindowIndex :=
      fun p => (appendWord u L p.1, p.2)
    (historyWeight V 0 () k u : ℂ)⁻¹ • (Omega V 0 () (k+L)).submatrix e e =
    Omega V k u L := by
  have hn : (historyWeight V 0 () k u : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  dsimp only
  ext ⟨η,a⟩ ⟨ξ,b⟩ : 1
  simp only [Matrix.smul_apply, Matrix.submatrix_apply, Omega, prefix_factor,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem conditioned_weight (k : ℕ) (u : Word k) (L : ℕ) (η : Word L)
    (hp : 0 < historyWeight V 0 () k u) :
    historyWeight V 0 () (k+L) (appendWord u L η) / historyWeight V 0 () k u =
    historyWeight V k u L η := by
  rw [weight_factor, mul_div_cancel_left₀ _ hp.ne']

/-- The two normalized terminal records agree whenever the local continuation
is positive. A zero-weight continuation has no operational conditional state. -/
theorem conditioned_record (k : ℕ) (u : Word k) (L : ℕ) (η : Word L)
    (hp : 0 < historyWeight V 0 () k u) (hs : 0 < historyWeight V k u L η) :
    conditionalRecord V 0 () (k+L) (appendWord u L η) = conditionalRecord V k u L η := by
  have hw : 0 < historyWeight V 0 () (k+L) (appendWord u L η) := by
    rw [weight_factor]
    exact mul_pos hp hs
  exact (conditional_line V 0 () (k+L) _ hw.ne').trans
    (conditional_line V k u L η hs.ne').symm

end
end PalomarChallenge.NetworkTail

#print axioms PalomarChallenge.NetworkTail.carrier_split
#print axioms PalomarChallenge.NetworkTail.network_split
#print axioms PalomarChallenge.NetworkTail.continuation_split_at
#print axioms PalomarChallenge.NetworkTail.continuation_split
#print axioms PalomarChallenge.NetworkTail.omega_split
#print axioms PalomarChallenge.NetworkTail.prefix_weighted_line
#print axioms PalomarChallenge.NetworkTail.prefix_factor
#print axioms PalomarChallenge.NetworkTail.weight_factor
#print axioms PalomarChallenge.NetworkTail.conditioned_state
#print axioms PalomarChallenge.NetworkTail.conditioned_weight
#print axioms PalomarChallenge.NetworkTail.conditioned_record
