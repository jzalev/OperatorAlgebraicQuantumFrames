module
public import Challenge
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
@[expose] public section

/-!
# Passive self-recovery under recursive Pauli refinement

This is the common definition and statement block for the problem and
the proof. The only mathematical input is a family of unitary windows
in the ordered OAQF frame. The root evolution is fixed by the rule
below. No local continuation, marginal or policy is given as data.
The requested theorem is named passive_perspective.
-/
namespace PalomarChallenge.PerspectiveDraft
open Part8Draft Part9Draft
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Slot (L : ℕ) := Word L × WindowIndex
abbrev Circuit (L : ℕ) := Operator (Slot L)
abbrev Program := (n : ℕ) → Circuit n
abbrev Index (k : ℕ) := FrameIndex k × FrameIndex k
abbrev Grade (k : ℕ) := Operator (Index k)

/-- The word η selects the window. Its four Pauli lines control the
register shift inside closedDilation. All input columns are included. -/
def Builds (V : ParentDirections) (k : ℕ) (j : Word k) (G : Program) : Prop :=
  G 0 = 1 ∧ ∀ (n : ℕ) (η ξ : Word n) (μ ν : Fin 4) (a b : WindowIndex),
    G (n+1) ((η,μ),a) ((ξ,ν),b) =
      ∑ c, closedDilation (V (k+n) (appendWord j n η)) (μ,a) (ν,c) *
        G n (η,c) (ξ,b)

/-- Retain the whole output row at j. Y is any matrix. -/
def Cut (G : Program) (k : ℕ) (j : Word k) (L : ℕ) (Y : Circuit L) : Prop :=
  ∀ (i : Word k) (η ξ : Word L) (a b : WindowIndex),
    G (k+L) (appendWord j L η,a) (appendWord i L ξ,b) =
      ∑ c, Y (η,a) (ξ,c) * G k (j,c) (i,b)

/-- Regroup the completed operator, leaving suffix and window together. -/
def whole (G : Program) (k L : ℕ) : Operator (Word k × Slot L) :=
  fun (i,η,a) (r,ξ,b) => G (k+L) (appendWord i L η,a) (appendWord r L ξ,b)

/-- The prefix operator acts trivially on the newly added registers. -/
def inherited (G : Program) (k L : ℕ) : Operator (Word k × Slot L) :=
  fun (i,η,a) (r,ξ,b) => if η = ξ then G k (i,a) (r,b) else 0

def pauliBasis (k : ℕ) : Matrix (Index k) (Word k) ℂ :=
  fun a i => vec (normalizedQ (Q k i)) a

/-- Form the relative operator before applying any mask. -/
def slice (G : Program) (k L : ℕ) (x y : Slot L) : Grade k :=
  let D := whole G k L * (inherited G k L)ᴴ
  pauliBasis k * D.submatrix (fun i => (i,x)) (fun i => (i,y)) * (pauliBasis k)ᴴ

/-- This expression uses only the two root operators and the history.
It is a candidate, with no assumption of unitarity or a local recursion. -/
def read (G : Program) (k : ℕ) (j : Word k) : Program :=
  fun L x y => Matrix.trace (frameCorner k j *
    (piHistory k j * slice G k L x y * piHistory k j))

def blank : (L : ℕ) → Word L
  | 0 => ()
  | L+1 => (blank L,0)

def column (L : ℕ) (Y : Circuit L) (η : Word L) : WindowOperator :=
  fun a b => Y (η,a) (blank L,b)

/-- Keep both continuation indices when taking the window trace. -/
def record (L : ℕ) (Y : Circuit L) : Operator (Word L) :=
  fun η ξ => Matrix.trace (column L Y η * pauliLine 0 * (column L Y ξ)ᴴ)

/-- D062 followed by the partial trace of its explicit label. -/
def assemble (k : ℕ) (j : Word k) (L : ℕ) (R : Operator (Word L)) : Grade (k+L) :=
  fun a b => ∑ η : Word L, futureAssembly k j L R (a,η) (b,η)

def view (G : Program) (k : ℕ) (j : Word k) (L : ℕ) :=
  assemble k j L (record L (read G k j L))

/-- Trace out one operator factor, with both binary indices summed. -/
def last (k : ℕ) (A : Grade (k+1)) : Grade k :=
  fun a b => ∑ r : Fin 2, ∑ s : Fin 2, A ((a.1,r),(a.2,s)) ((b.1,r),(b.2,s))

/-- A fixed cut, independent of the address and the windows. -/
def reduce (k : ℕ) : (L : ℕ) → Grade (k+L) → Grade k
  | 0, A => A
  | L+1, A => reduce k L (last (k+L) A)

def columns (k : ℕ) (j : Word k) (L : ℕ) : Matrix (Index (k+L)) (Word L) ℂ :=
  fun a η => pauliBasis (k+L) a (appendWord j L η)

/-- Express the marginal in its matched Pauli coordinates, then
select the same first letter on its two word indices. -/
def branch (G : Program) (k : ℕ) (j : Word k) (μ : Fin 4) (L : ℕ) :=
  let S := columns k j (1+L)
  let f := appendWord (k:=1) ((),μ) L
  (Sᴴ * view G k j (1+L) * S).submatrix f f

def angle (V : ParentDirections) (k : ℕ) (j : Word k) (μ : Fin 4) :=
  Real.arccos ‖pairing (normalizedQ (selectedQ V k j μ))
    (normalizedQ (predecessorQ V k j))‖

/-- Recover the entire conditional unitary from the passive expression.
Derive both its local recursion and the marginal of its prescribed input. -/
def AtFrame (V : ParentDirections) (G : Program) (k : ℕ) (j : Word k) : Prop :=
  (frameCorner k j).rank = 1 ∧ (piHistory k j).rank = k+1 ∧
  Builds V k j (read G k j) ∧
  (∀ L : ℕ,
    (∀ Y : Circuit L, Cut G k j L Y ↔ Y = read G k j L) ∧
    IsMatrixUnitary (read G k j L) ∧ Fintype.card (Word L) = 4^L ∧
    (0 < historyWeight V 0 () k j → record L (read G k j L) = futureRecord V k j L) ∧
    reduce k L (view G k j L) = frameCorner k j ∧
    last (k+L) (view G k j (L+1)) = view G k j L ∧
    (view G k j L).rank = Nat.card {η : Word L // 0 < historyWeight V k j L η}) ∧
  (∀ μ : Fin 4,
    historyWeight V k j 1 ((),μ) = (Matrix.trace (measurementEffect (V k j) μ * pauliLine 0)).re ∧
    historyWeight V k j 1 ((),μ) = ‖(polarStep V k j μ).trace‖^2 ∧
    historyEntropy k j < historyEntropy (k+1) (j,μ)) ∧
  (0 < historyWeight V 0 () k j →
    ∀ (μ : Fin 4) (L : ℕ), selectedQ V k j μ ≠ 0 →
      let B := branch G k j μ L
      let S := columns (k+1) (j,μ) L
      0 < B.trace.re ∧
      B.trace.re = historyWeight V k j 1 ((),μ) ∧
      B.trace.re = Real.cos (angle V k j μ)^2 ∧
      S * (B.trace⁻¹ • B) * Sᴴ = view G (k+1) (j,μ) L)

/-- The formal challenge. The last equivalence tests the exact
normalization required for self-recovery even for arbitrary records. -/
def Claim : Prop :=
  (∀ V : ParentDirections, UnitaryDirections V →
    (∃! G : Program, Builds V 0 () G) ∧
    (∀ G : Program, Builds V 0 () G →
      (∀ n, IsMatrixUnitary (G n)) ∧ ∀ k (j : Word k), AtFrame V G k j)) ∧
  (∀ k (j : Word k) L (R : Operator (Word L)),
    reduce k L (assemble k j L R) = frameCorner k j ↔ R.trace = 1)

end
end PalomarChallenge.PerspectiveDraft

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

-- Prove the following proposition. The challenge supplies no proof.
-- theorem passive_circuit : Claim
#check Claim

end
end PalomarChallenge.CircuitEdition
