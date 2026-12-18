module
public import PassiveCircuit
public import MaskedCircuit
public import PassiveBorn
public import PassiveDirection
@[expose] public section

/-!
# Conditional unitary dynamics in the instantaneous frame

Read from top to bottom for the three identifications.

1. The D020 flow comparisons of the masked relative operator give the
   same unitary as restricting the closed circuit at the present line.
2. Its one-step column recovers the actual parent window. Recursion uses
   all four controls of that window at each address.
3. On the prescribed input, retaining both suffix indices gives D062.
   Tracing the explicit labels and conditioning on a nonnull component
   gives precisely the next frame's own construction at the shorter horizon.

The history projector, the rank-one frame and the label-traced marginal
are separate operators. No experiment, choice of direction, extra gate,
or rule for feedback is used. Knowing a relative operator is a stronger
input than knowing its value on one prepared state.
-/
namespace PalomarChallenge.PassiveInduction
open Part8Draft Part9Draft Part9Draft.FutureMarginal BranchNetwork
open PassiveCircuit (induced controls start)
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (V : ParentDirections) (hV : UnitaryDirections V)
  (k : ℕ) (j : Word k) (L : ℕ)

/-! ## Induction in the age k of the current frame

Here k counts the part already composed. L below counts a continuation.
No choice of a gate after reading a state occurs in this recurrence.
-/

/-- The current circuit written at each address in its own chart. -/
abbrev Family := (n : ℕ) → Word n → Operator (Coord n × WindowIndex)

/-- The whole new layer in the child's chart, including the other
addresses and the four C028 controls inside each gate. -/
def nextLayer (μ : Fin 4) :=
  let T := PresentCircuit.coordinates V (k+1) (j,μ)
  T * controlled k (fun i => FrameStep.gate (V k i)) * Tᴴ

def follows (Z : Family) : Prop :=
  Z 0 () = 1 ∧ ∀ n (i : Word n) (μ : Fin 4),
    Z (n+1) (i,μ) = nextLayer V n i μ * FrameStep.inherited n (Z n i)

include hV in
theorem current_follows : follows V (PresentCircuit.present V) := by
  constructor
  · rw [PresentCircuit.present,network,Matrix.mul_one]
    exact (PresentCircuit.coordinates_unitary V hV 0 ()).2
  · intro n i μ
    exact (FrameStep.passive_step V hV n i μ (nextLayer V n i μ)).mpr rfl

include hV in
/-- For the specified windows, the recursion from the unit determines
the entire instantaneous operator at every grade and address. -/
theorem age_induction (Z : Family) : follows V Z ↔ Z = PresentCircuit.present V := by
  constructor
  · intro hz
    have ht := current_follows V hV
    funext n i
    induction n with
    | zero =>
      cases i
      exact hz.1.trans ht.1.symm
    | succ n ih =>
      obtain ⟨i,μ⟩ := i
      rw [hz.2 n i μ,ht.2 n i μ,ih i]
  · rintro rfl
    exact current_follows V hV

/-- Express the completed evolution at a later address back in the
current prefix chart. Only the coordinates of the chosen later address
are undone. The argument Z is the sequence of instantaneous operators. -/
def atCut (Z : Family) (u : Word (k+L)) :=
  let T := PresentCircuit.coordinates V (k+L) u
  let G := Tᴴ * Z (k+L) u * T
  PassiveCircuit.view V k j L
    (G.submatrix (CircuitSplit.split k L) (CircuitSplit.split k L))

def paddedPresent (Z : Family) :=
  (Z k j ⊗ₖ (1 : Operator (Word L))).submatrix
    (PassiveCircuit.regroup k L) (PassiveCircuit.regroup k L)

/-- All flow comparisons are in grade k. The two indices need not
coincide. x and y include the suffix and the receiving window. -/
def throughHistory : Circuit L := fun x y =>
  ∑ r : Fin (k+1), ∑ s : Fin (k+1),
    let U := cumulativeFlow k j r.val
    let T := cumulativeFlow k j s.val
    Matrix.trace (frameCorner k j * (U * MaskedCircuit.flowBlock V k j L x y r s * Tᴴ))

/-- The entire one-step column, with each label expressed back in
the parent orientation. Only the register input is fixed to t. -/
def decode (D : Circuit 1) : WindowOperator :=
  ∑ μ : Fin 4, windowLeft μ * D.submatrix
    (fun a => (((),μ),a)) (fun b => (blank 1,b))

/-- Apply exactly the temporal input of S.V.0. The trace here is
over the window, leaving both word indices free. -/
def record (L : ℕ) (D : Circuit L) : Operator (Word L) :=
  fun η ξ => Matrix.trace ((D * start L * Dᴴ).submatrix
    (fun a => (η,a)) (fun b => (ξ,b)))

def coherent := futureAssembly k j L (record L (throughHistory V k j L))
def marginal := traceLabels k L (coherent V k j L)

include hV

/-- The continuation obtained using only the retained comparisons
of the relative operator agrees entry by entry with the S.V.0 circuit. -/
theorem local_circuit : throughHistory V k j L = network V k j L := by
  ext x y : 1
  exact (MaskedCircuit.read_flows V hV k j L x y).symm

/-- The two ways of doing the calculation coincide, before preparing
a state or discarding any record. -/
theorem same_operator : throughHistory V k j L = induced V k j L := by
  rw [local_circuit V hV,induced,PassiveCircuit.extract V hV]

/-- The two instantaneous operators at ages k and k+L give the same
answer as all the retained comparisons. The later chart can be any u.
This identity needs both complete operators, even when only one block
of the relative action is of interest. -/
theorem from_present (Z : Family) (hz : follows V Z) (u : Word (k+L)) :
    PassiveCircuit.read k L (PassiveCircuit.corner k L *
      (atCut V k j L Z u * (paddedPresent k j L Z)ᴴ)) =
        throughHistory V k j L := by
  rw [(age_induction V hV Z).mp hz,same_operator V hV]
  unfold atCut paddedPresent
  dsimp only
  rw [(PresentCircuit.full_circuit V hV (k+L) u).2,← PassiveCircuit.past_is_present V k j L]
  rfl

theorem unitary : IsMatrixUnitary (throughHistory V k j L) := by
  rw [local_circuit V hV]
  exact network_of_directions V k j hV L

/-- Equivalence between history compression via the branch flows and
the one possible solution of the passive row equation. -/
theorem characterization (Y : Circuit L) :
    PassiveCircuit.corner k L * PassiveCircuit.total V k j L =
      (PassiveConditioning.origin k ⊗ₖ Y) * PassiveCircuit.past V k j L ↔
    Y = throughHistory V k j L := by
  rw [local_circuit V hV,PassiveCircuit.identifies V hV]

/-- Actual induction in the suffix length. At depth L there are 4^L
control slots, and the four input effects at each slot are C028.
The equality is of complete matrices for every L, including zero. -/
theorem unique_recursion (Z : (n : ℕ) → Circuit n) :
    (Z 0 = 1 ∧ ∀ n, Z (n+1) = controlled n (controls V k j n) * padded n (Z n)) ↔
      ∀ n, Z n = throughHistory V k j n := by
  simp_rw [same_operator V hV]
  exact PassiveCircuit.induction_iff V hV k j Z

/-- In particular the next layer acts on the previously read circuit. -/
theorem recursive_step :
    throughHistory V k j (L+1) =
      controlled L (controls V k j L) * padded L (throughHistory V k j L) := by
  rw [same_operator V hV,same_operator V hV,PassiveCircuit.successor V hV]

/-- A Fourier change of representation sums every mode of this layer
on the same inherited circuit. -/
theorem fourier_step :
    throughHistory V k j (L+1) =
      (∑ s : Word L,
        (FourierLayer.coefficient L (controls V k j L) s ⊗ₖ FourierLayer.mode L s).submatrix
          (prefixOrder L) (prefixOrder L)) * padded L (throughHistory V k j L) := by
  rw [recursive_step V hV,FourierLayer.full_layer]

/-- Restore each receiving orientation. The sum is the actual U(4)
parent action on the entire window, including its phase. -/
theorem recover_window : decode (throughHistory V k j 1) = V k j := by
  rw [local_circuit V hV]
  have he (μ : Fin 4) :
      (network V k j 1).submatrix (fun a => (((),μ),a)) (fun b => (blank 1,b)) =
        recordedBlock (V k j) μ := by
    ext a b : 1
    rw [Matrix.submatrix_apply,blank_entry,continuation,continuation,Matrix.mul_one]
    rfl
  have hr (μ : Fin 4) : windowLeft μ * recordedBlock (V k j) μ = pauliLine μ * V k j := by
    have hu : windowLeft μ * (windowLeft μ)ᴴ = 1 := (BoundaryV2.windowBranch_unitary μ).2
    rw [recordedBlock,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,Matrix.one_mul]
  simp only [decode,he,hr,← Finset.sum_mul,pauliLine_sum,Matrix.one_mul]

/-- The coherent word record is derived from the given closed input.
No assertion that it determines the operator in recover_window is made. -/
theorem record_eq (hp : 0 < historyWeight V 0 () k j) :
    record L (throughHistory V k j L) = futureRecord V k j L := by
  rw [local_circuit V hV]
  have he : network V k j L * start L * (network V k j L)ᴴ = Omega V k j L := by
    rw [start,← joint_state]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  ext η ξ : 1
  rw [RecordBridge.future_entry V k j L hV hp]
  simp only [record,he]
  rfl

theorem coherent_eq (hp : 0 < historyWeight V 0 () k j) :
    coherent V k j L = futureState V k j L := by
  rw [coherent,record_eq V hV k j L hp]
  rfl

theorem marginal_eq (hp : 0 < historyWeight V 0 () k j) :
    marginal V k j L = MixedReadout.mixed V k j L := by
  rw [marginal,coherent_eq V hV k j L hp]
  rfl

/-- The next frame is obtained in either order. Read its own retained
comparisons, or take the chosen Pauli block of the parent's passive
marginal and normalize by that block's trace. No child state is
postulated. The remaining horizon L refers to the same final grade. -/
theorem advance (μ : Fin 4) (hp : 0 < historyWeight V 0 () k j)
    (hy : selectedQ V k j μ ≠ 0) :
    let B := MixedReadout.block k j 1 ((),μ) L (marginal V k j (1+L))
    let S := suffixMap (k+1) (j,μ) L
    let θ := RadialShell.buresAngle (predecessorQ V k j) (selectedQ V k j μ)
    0 < B.trace.re ∧
    B.trace.re = (Matrix.trace (measurementEffect (decode (throughHistory V k j 1)) μ *
      pauliLine 0)).re ∧
    B.trace.re = Real.cos θ ^ 2 ∧
    S * (B.trace⁻¹ • B) * Sᴴ = marginal V (k+1) (j,μ) L := by
  have hw := (RadialShell.born_angle V hV k j μ hy).1
  have hchild : 0 < historyWeight V 0 () (k+1) (j,μ) := by
    have he := NetworkTail.weight_factor V k j 1 ((),μ)
    exact he.symm ▸ mul_pos hp hw
  rw [marginal_eq V hV k j (1+L) hp,marginal_eq V hV _ _ L hchild,recover_window V hV]
  exact ⟨(PassiveBorn.nonzero_iff V hV k j μ L hp).2.mpr hy,
    PassiveBorn.conditioned V hV k j μ L hp hy⟩

/-- The same statement before tracing any word label, at any cut.
A zero-weight path contributes the zero operator. In particular the
formula never divides by the probability of a null path. -/
theorem path_contribution (n : ℕ) (ζ : Word n) (hp : 0 < historyWeight V 0 () k j) :
    CoherentReadout.contribution k j n ζ L (coherent V k j (n+L)) =
      ((‖PassiveBorn.polarProduct V k j n ζ‖^2 : ℝ) : ℂ) •
        coherent V (k+n) (appendWord j n ζ) L := by
  rw [coherent_eq V hV _ _ _ hp, CoherentReadout.contribution_eq V hV k j n ζ L hp,
    ← PassiveBorn.path_weight V hV]
  by_cases hz : historyWeight V k j n ζ = 0
  · simp only [hz,Complex.ofReal_zero,zero_smul]
  have hn : 0 < historyWeight V k j n ζ := by
    rw [weight_overlap] at hz ⊢
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  have hs : 0 < historyWeight V 0 () (k+n) (appendWord j n ζ) := by
    rw [NetworkTail.weight_factor]
    exact mul_pos hp hn
  rw [coherent_eq V hV _ _ _ hs]

/-- All 4^n contributions to the label-traced marginal, in the matched
suffix basis. Every child operator on the right is obtained from its
own retained comparisons by the same rule used for the parent. -/
theorem all_children (n : ℕ) (hp : 0 < historyWeight V 0 () k j) :
    let S := suffixMap k j (n+L)
    marginal V k j (n+L) =
      S * blocks (PassiveBorn.order n L) (fun ζ : Word n =>
        ((‖PassiveBorn.polarProduct V k j n ζ‖^2 : ℝ) : ℂ) •
        MixedReadout.read (k+n) (appendWord j n ζ) L
          (marginal V (k+n) (appendWord j n ζ) L)) * Sᴴ := by
  dsimp only
  rw [marginal_eq V hV k j (n+L) hp,PassiveBorn.reconstruction V hV k j n L hp]
  apply congrArg (fun f => suffixMap k j (n+L) * blocks (PassiveBorn.order n L) f *
    (suffixMap k j (n+L))ᴴ)
  funext ζ
  rw [← PassiveBorn.path_weight V hV]
  by_cases hz : historyWeight V k j n ζ = 0
  · simp only [hz,Complex.ofReal_zero,zero_smul]
  have hn : 0 < historyWeight V k j n ζ := by
    rw [weight_overlap] at hz ⊢
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm hz)
  have hs : 0 < historyWeight V 0 () (k+n) (appendWord j n ζ) := by
    rw [NetworkTail.weight_factor]
    exact mul_pos hp hn
  rw [marginal_eq V hV _ _ _ hs]

/-- The current frame is a rank-one leaf at its own grade. Its passive
marginal fixes the retained prefix. History gains one direction even
on a repeated temporal selection. No claim of strict increase is made
about the entropy or rank of the marginal itself. -/
theorem retained (hp : 0 < historyWeight V 0 () k j) :
    LeafHistory.recoverPrefix k L (marginal V k j L) = piHistory k j ∧
    (frameCorner k j).rank = 1 ∧ (piHistory k j).rank = k+1 ∧
    ∀ μ : Fin 4, (frameCorner (k+1) (j,μ)).rank = 1 ∧
      (piHistory (k+1) (j,μ)).rank = (piHistory k j).rank + 1 ∧
      historyEntropy k j < historyEntropy (k+1) (j,μ) := by
  have ht : Matrix.trace (prefixMatrix V k j L) ≠ 0 := by
    rw [RecordBridge.prefix_mass V k j L hV]
    exact_mod_cast hp.ne'
  rw [marginal_eq V hV k j L hp]
  refine ⟨LeafHistory.recover_snapshot V k j L ht,corner_rank k j,piHistory_rank k j,?_⟩
  intro μ
  obtain ⟨_,h1,h2,_,h3⟩ := ObserverRecord.retained_step k j μ
  exact ⟨h1,h2,h3⟩

/-- A U(2) direction is a matrix in the incoming window. Its four
responses are computed from the same history comparison. The identity
case is the original D033 input. -/
theorem directional (X : PassiveDirection.Two) (hx : IsMatrixUnitary X) :
    let A := decode (throughHistory V k j 1)
    let p := PassiveDirection.weight A X
    (∑ μ : Fin 4, p μ) = 1 ∧
    ∀ μ : Fin 4, p μ = ‖(PassiveDirection.arrow k j A X μ).trace‖^2 ∧
      (PassiveDirection.component k j A X μ ≠ 0 →
        p μ = Real.cos (RadialShell.buresAngle (PassiveDirection.incoming k j A X)
          (PassiveDirection.component k j A X μ))^2) ∧
      (X = 1 → p μ = historyWeight V k j 1 ((),μ)) := by
  rw [recover_window V hV]
  refine ⟨PassiveDirection.normalized _ (hV k j) X hx,fun μ => ?_⟩
  obtain ⟨ht,_,hs⟩ := PassiveDirection.response k j _ (hV k j) X hx μ
  refine ⟨ht,fun h => (hs h).2.1,?_⟩
  dsimp only
  rintro rfl
  rw [PassiveDirection.weight,PassiveDirection.reference,RadialShell.born_trace]

end
end PalomarChallenge.PassiveInduction
