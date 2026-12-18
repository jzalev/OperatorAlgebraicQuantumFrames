module
public import PassivePerspectiveSolution
public import WindowBinaryShift
public import WindowLeafEndpoint
public import LeafFlowCircuit
@[expose] public section

/-! # Explicit circuits for the passive perspective and the ordered branch comparisons -/
namespace PalomarChallenge.CircuitEdition
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

abbrev Bit := Fin 2
def high (r : Fin 4) := Fin.ofNat 2 (r.val / 2)
def low (r : Fin 4) := Fin.ofNat 2 r.val
def cx (c x : Bit) := x + c
def ccx (a b x : Bit) := x + a * b
/-- Compute the carry before changing either input low bit. -/
def writeBits (r n : Fin 4) : Fin 4 :=
  let h := cx (high r) (ccx (low r) (low n) (high n))
  let l := cx (low r) (low n)
  Fin.ofNat 4 (2*h.val + l.val)

def shift (r : Fin 4) : Operator (Fin 4) :=
  fun m n => if m = writeBits r n then 1 else 0

def mux {I A : Type} [Fintype I] [DecidableEq I] (U : I → Operator A) : Operator (I × A) :=
  ∑ i, (Matrix.single i i (1:ℂ)) ⊗ₖ U i

/-- In matrix-unit coordinates this gate acts on the row bit. The
conditional phase is required by the chosen Y matrix. -/
def rowPauli (m : Fin 4) : Operator (Fin 2) :=
  (if high m = 1 ∧ low m = 0 then Complex.I else (1 : ℂ)) •
    ((if high m + low m = 1 then pauli 1 else 1) *
     (if high m = 1 then pauli 3 else 1))

def orient := mux windowLeft
def split := ∑ r : Fin 4, shift r ⊗ₖ pauliLine r

/-- The outcome register is first. Gate products act right to left. -/
def hop (W : WindowOperator) := orientᴴ * (split * ((1 : Operator (Fin 4)) ⊗ₖ W))

/-- The record positions are interleaved with a common final window.
Both addresses in every matrix entry are retained. -/
def bank (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) :=
  mux (fun η : Word n => hop (V (k+n) (appendWord j n η)))

def advance (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ)
    (A : PerspectiveDraft.Circuit n) : PerspectiveDraft.Circuit (n+1) :=
  let L : PerspectiveDraft.Circuit (n+1) :=
    fun ((η,μ),a) ((ξ,ν),b) => bank V k j n (η,μ,a) (ξ,ν,b)
  let P : PerspectiveDraft.Circuit (n+1) :=
    fun ((η,μ),a) ((ξ,ν),b) => if μ = ν then A (η,a) (ξ,b) else 0
  L * P

/-- The recording circuit and boundary endpoints use the same parent W. -/
def GateLaw (V : ParentDirections) (G : PerspectiveDraft.Program) : Prop :=
  ∀ k (j : Word k),
    closedDilation (V k j) = hop (V k j) ∧
    mux (childWindow V k j) =
      orient * ((1 : Operator (Fin 4)) ⊗ₖ V k j) * orientᴴ ∧
    (∀ μ : Fin 4, tensorCoordinates k (boundaryEndpoint V (k+1) (j,μ)) =
      (boundaryAlignment V k j * boundaryEndpoint V k j) ⊗ₖ (windowLeft μ * V k j)) ∧
    (∀ n, PerspectiveDraft.read G k j (n+1) =
      advance V k j n (PerspectiveDraft.read G k j n))

/-- Look inside the local circuit at j, at an arbitrary cut after d more
symbols. The 4^d leaves index whole residual circuits on L later registers. -/
def SubtreeLaw (G : PerspectiveDraft.Program) : Prop :=
  ∀ k (j : Word k) d L,
    let N := PerspectiveDraft.read G k j
    PerspectiveDraft.whole N d L * (PerspectiveDraft.inherited N d L)ᴴ =
      mux (fun u : Word d =>
        PerspectiveDraft.read G (k+d) (appendWord j d u) L)

/-- A frame advance by μ takes exactly the μ-block of the previous
one-step cut. The parameter L is the remaining horizon. -/
def ChildLaw (G : PerspectiveDraft.Program) : Prop :=
  ∀ k (j : Word k) (μ : Fin 4) (L : ℕ),
    let N := PerspectiveDraft.read G k j
    let R := PerspectiveDraft.whole N 1 L * (PerspectiveDraft.inherited N 1 L)ᴴ
    R.submatrix (fun x => (((),μ),x)) (fun y => (((),μ),y)) =
      PerspectiveDraft.read G (k+1) (j,μ) L

/-- Re-express the already composed root evolution in the leaf's chart.
This circuit has k recorded positions regardless of the future horizon. -/
def chart (V : ParentDirections) (k : ℕ) (j : Word k) :=
  ((boundaryAlignment V k j * boundaryEndpoint V k j)ᴴ *
      PerspectiveDraft.pauliBasis k) ⊗ₖ (1 : WindowOperator)

def present (V : ParentDirections) (G : PerspectiveDraft.Program) (k : ℕ) (j : Word k) :=
  chart V k j * G k * (chart V k j)ᴴ

abbrev Now (k : ℕ) := Operator (PerspectiveDraft.Index k × WindowIndex)

def keep (k : ℕ) (A : Now k) : Now (k+1) :=
  let p := fun x : PerspectiveDraft.Index (k+1) × WindowIndex =>
    (((operatorStepIndex k x.1).1,x.2),(operatorStepIndex k x.1).2)
  (A ⊗ₖ (1 : WindowOperator)).submatrix p p

def nextLayer (V : ParentDirections) (k : ℕ) : PerspectiveDraft.Circuit (k+1) :=
  fun ((i,μ),a) ((j,ν),b) => mux (fun u => hop (V k u)) (i,μ,a) (j,ν,b)

/-- The circuit update of the instantaneous state is unique among all
matrices, including candidates with no assumed control structure. -/
def PresentLaw (V : ParentDirections) (G : PerspectiveDraft.Program) : Prop :=
  ∀ k (j : Word k) (μ : Fin 4) (Y : Now (k+1)),
    let T := chart V (k+1) (j,μ)
    present V G (k+1) (j,μ) = Y * keep k (present V G k j) ↔
      Y = T * nextLayer V k * Tᴴ

abbrev Whole (K : ℕ) := Operator (Word K × PerspectiveDraft.Index K)
def block (K : ℕ) (X : Whole K) (i j : Word K) :=
  X.submatrix (fun a => (i,a)) (fun b => (j,b))

/-- Direct sums of the D020 comparisons from the chosen G009 frames.
The full word indexes the comparison. No prefix consistency is assumed. -/
def step (K n : ℕ) := mux (fun j : Word K => branchFlow K j n)
def run (K n : ℕ) := mux (fun j : Word K => cumulativeFlow K j n)

def FlowLaw (K : ℕ) : Prop :=
  run K 0 = 1 ∧
  (∀ n, n < K →
    IsMatrixUnitary (step K n) ∧ run K (n+1) = step K n * run K n ∧
    (∀ (X : Whole K) (i j : Word K),
      block K (adjointAction (step K n) X) i j =
        branchFlow K i n * block K X i j * (branchFlow K j n)ᴴ) ∧
    (∀ (X : Whole K) (j : Word K),
      block K (adjointAction (step K n) X) j j =
        branchAdjointFlow K j n (block K X j j))) ∧
  (∀ n, n ≤ K → IsMatrixUnitary (run K n)) ∧
  (∀ j : Word K, piHistory K j = ∑ n : Fin (K+1),
    adjointAction (block K (run K n.val) j j) (historyCorner K j 0))

/-- Retain every conclusion of the passive challenge. Require the circuit
form of the reading and the branch-flow decomposition of its actual mask. -/
def Claim : Prop :=
  PerspectiveDraft.Claim ∧
  (∀ r n : Fin 4, writeBits r n = r + n) ∧
  (∀ m : Fin 4, windowLeft m = rowPauli m ⊗ₖ (1 : Operator (Fin 2))) ∧
  (∀ V : ParentDirections, UnitaryDirections V →
    ∀ G : PerspectiveDraft.Program, PerspectiveDraft.Builds V 0 () G →
      GateLaw V G ∧ SubtreeLaw G ∧ ChildLaw G ∧ PresentLaw V G) ∧
  (∀ K, FlowLaw K)

/-- Reindexing is a change of coordinates in the direct sum. -/
theorem mux_eq {I A : Type} [Fintype I] [DecidableEq I] (U : I → Operator A) :
    mux U = LeafFlowCircuit.select U := (LeafFlowCircuit.select_tensor U).symm

theorem orient_eq : orient = WindowLeafEndpoint.labelControl windowLeft := by
  rw [orient,mux_eq]
  rfl

theorem bits_eq : ∀ r n : Fin 4, writeBits r n = WindowBinaryShift.threeGates r n := by
  decide

theorem row_eq (m : Fin 4) : windowLeft m = rowPauli m ⊗ₖ (1 : Operator (Fin 2)) := by
  have h : pauli m = rowPauli m := by
    fin_cases m
    · change pauli 0 = (1 : ℂ) • ((1 : Operator (Fin 2)) * 1)
      simp [pauli]
    · change pauli 1 = (1 : ℂ) • (pauli 1 * 1)
      simp
    · change pauli 2 = Complex.I • (pauli 1 * pauli 3)
      ext a b : 1
      fin_cases a <;> fin_cases b <;>
        simp [pauli]
    · change pauli 3 = (1 : ℂ) • (1 * pauli 3)
      simp
  rw [windowLeft,leftAction,twoSided,h,Matrix.transpose_one]

theorem hop_eq (W : WindowOperator) (hW : IsMatrixUnitary W) :
    closedDilation W = hop W := by
  have hs : split = WindowControl.split := by
    rw [WindowBinaryShift.split_eq]
    have same (r : Fin 4) : shift r = WindowBinaryShift.shiftGate r := by
      ext m n : 1
      rw [shift,WindowBinaryShift.shiftGate,bits_eq]
    simp only [split,same]
  rw [hop,hs,orient_eq,WindowLeafEndpoint.receiving,WindowControl.gate_split W hW]

theorem circuit_eq (V : ParentDirections) (h : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) :
    BranchNetwork.network V k j (n+1) =
      advance V k j n (BranchNetwork.network V k j n) := by
  have b : (fun η : Word n => hop (V (k+n) (appendWord j n η))) =
      BranchNetwork.gates V k j n := by
    funext η
    exact (hop_eq _ (h _ _)).symm
  unfold advance bank
  rw [b,mux_eq]
  rfl

theorem explicit_gates (V : ParentDirections) (h : UnitaryDirections V)
    (G : PerspectiveDraft.Program) (hg : PerspectiveDraft.Builds V 0 () G) :
    GateLaw V G := by
  rw [(PerspectiveDraft.builds_iff V 0 () _).mp hg]
  intro k j
  refine ⟨hop_eq _ (h _ _), ?_, WindowLeafEndpoint.endpoint V k j, ?_⟩
  · rw [orient_eq,mux_eq]
    exact WindowLeafEndpoint.child_factor V k j
  · rw [PerspectiveDraft.read_eq V h]
    exact circuit_eq V h k j

/-- The old registrations and their continuation use the same window. -/
theorem inherited_unitary (N : PerspectiveDraft.Program) (d L : ℕ)
    (h : IsMatrixUnitary (N d)) :
    IsMatrixUnitary (PerspectiveDraft.inherited N d L) := by
  let e := CircuitSplit.order d L
  have eq : PerspectiveDraft.inherited N d L =
      BranchNetwork.blocks e (fun _ => N d) := by
    ext ⟨i,η,a⟩ ⟨r,ξ,b⟩ : 1
    rfl
  rw [eq]
  exact BranchNetwork.blocks_unitary _ _ (fun _ => h)

theorem subtree_factor (V : ParentDirections) (k : ℕ) (j : Word k) (d L : ℕ) :
    PerspectiveDraft.whole (BranchNetwork.network V k j) d L =
    mux (fun u : Word d => BranchNetwork.network V (k+d) (appendWord j d u) L) *
      PerspectiveDraft.inherited (BranchNetwork.network V k j) d L := by
  rw [mux_eq]
  ext ⟨u,η,a⟩ ⟨v,ξ,b⟩ : 1
  change NetworkTail.carrier V k j (d+L) (appendWord u L η) (appendWord v L ξ) a b = _
  rw [NetworkTail.carrier_split,Matrix.mul_apply,Matrix.mul_apply]
  simp [NetworkTail.carrier,Fintype.sum_prod_type,LeafFlowCircuit.select,
    BranchNetwork.blocks,Matrix.blockDiagonal_apply,PerspectiveDraft.inherited,
    ite_mul,mul_ite]

theorem all_subtrees (V : ParentDirections) (h : UnitaryDirections V)
    (G : PerspectiveDraft.Program) (hg : PerspectiveDraft.Builds V 0 () G) :
    SubtreeLaw G := by
  rw [(PerspectiveDraft.builds_iff V 0 () _).mp hg]
  intro k j d L
  dsimp only
  simp only [PerspectiveDraft.read_eq V h]
  rw [subtree_factor,Matrix.mul_assoc,
    (inherited_unitary _ d L (BranchNetwork.network_of_directions V k j h d)).2,
    Matrix.mul_one]

theorem next_child (G : PerspectiveDraft.Program) (hg : SubtreeLaw G) : ChildLaw G := by
  intro k j μ L
  dsimp only
  rw [hg k j 1 L,mux_eq]
  ext x y : 1
  simp [LeafFlowCircuit.select,BranchNetwork.blocks,Matrix.blockDiagonal_apply,appendWord]
  exact fun hn => (hn rfl).elim

theorem present_update (V : ParentDirections) (h : UnitaryDirections V)
    (G : PerspectiveDraft.Program) (hg : PerspectiveDraft.Builds V 0 () G) :
    PresentLaw V G := by
  rw [(PerspectiveDraft.builds_iff V 0 () _).mp hg]
  intro k j μ Y
  have gates : (fun i => hop (V k i)) = (fun i => FrameStep.gate (V k i)) := by
    funext i
    rw [← hop_eq _ (h k i),WindowControl.effect_control _ (h k i)]
    rfl
  have layer : nextLayer V k = BranchNetwork.controlled k (fun i => FrameStep.gate (V k i)) := by
    unfold nextLayer
    rw [gates,mux_eq]
    rfl
  dsimp only
  rw [layer]
  exact FrameStep.passive_step V h k j μ Y

theorem explicit_flow (K : ℕ) : FlowLaw K := by
  unfold FlowLaw
  simp only [run,step,mux_eq]
  refine ⟨LeafFlowCircuit.run_zero K, ?_,LeafFlowCircuit.run_unitary K,?_⟩
  · intro n hn
    exact ⟨LeafFlowCircuit.layer_unitary K n hn, LeafFlowCircuit.run_step K n,
      fun X i j => LeafFlowCircuit.coherent_action _ X i j, LeafFlowCircuit.branch_action K n⟩
  · intro j
    rw [PassiveFlow.sum_flow]
    apply Finset.sum_congr rfl
    intro n _
    have eq : block K (LeafFlowCircuit.select (fun i : Word K => cumulativeFlow K i n.val)) j j =
        cumulativeFlow K j n.val := by
      ext a b : 1
      simp [block,LeafFlowCircuit.select,BranchNetwork.blocks,Matrix.blockDiagonal_apply]
    rw [eq]

/-- For a given family of unitary windows, the recursion Builds fixes
the whole program. Factoring out its first d layers leaves a direct sum
of continuation circuits indexed by length-d words. Reading a block
requires no probability assignment. Conditioning on the corresponding
history requires positive weight. The binary gate decomposition concerns
the cyclic shift in the specified Pauli basis. -/
theorem passive_circuit : Claim :=
  ⟨PerspectiveDraft.passive_perspective,
    fun r n => (bits_eq r n).trans (WindowBinaryShift.all_inputs r n),
    row_eq, fun V h G hg => ⟨explicit_gates V h G hg, all_subtrees V h G hg,
      next_child G (all_subtrees V h G hg), present_update V h G hg⟩, explicit_flow⟩

end
end PalomarChallenge.CircuitEdition
