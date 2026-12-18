module
public import PassivePerspective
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

/-- Equality on the selected row determines even an unrestricted
candidate Y, since the inherited circuit is unitary. -/
theorem cut_iff (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (L : ℕ) (Y : BranchNetwork.Circuit L) :
    Cut (BranchNetwork.network V 0 ()) k j L Y ↔ Y = BranchNetwork.network V k j L := by
  constructor
  · intro h
    let H := BranchNetwork.network V 0 () k
    have hu : H * Hᴴ = 1 := (BranchNetwork.network_of_directions V 0 () hV k).2
    ext ⟨η,a⟩ ⟨ξ,c⟩ : 1
    let row (D : BranchNetwork.Circuit L) :
        Matrix (Word L × WindowIndex) (Word k × WindowIndex) ℂ :=
      fun p q => if j = q.1 then D p (ξ,q.2) else 0
    have entry (D : BranchNetwork.Circuit L) (u : Word L) (x : WindowIndex)
        (i : Word k) (b : WindowIndex) :
        (row D * H) (u,x) (i,b) = ∑ d, D (u,x) (ξ,d) * H (j,d) (i,b) := by
      rw [Matrix.mul_apply,Fintype.sum_prod_type]
      simp [row]
    have eq : row Y * H = row (BranchNetwork.network V k j L) * H := by
      ext ⟨u,x⟩ ⟨i,b⟩ : 1
      rw [entry,entry]
      exact (h i u ξ x b).symm.trans (NetworkTail.network_split V k j i L u ξ x b)
    have e := congrArg (fun A => A * Hᴴ) eq
    simp only [Matrix.mul_assoc,hu,Matrix.mul_one] at e
    simpa only [row,ite_true] using congrArg (fun A => A (η,a) (j,c)) e
  · rintro rfl i η ξ a b
    exact NetworkTail.network_split V k j i L η ξ a b


open BranchNetwork (network)
open Part9Draft.FutureMarginal (traceLabels corner_rank)
variable (V : ParentDirections) (hV : UnitaryDirections V)
  (k : ℕ) (j : Word k) (L : ℕ)

theorem builds_iff (G : Program) : Builds V k j G ↔ G = network V k j := by
  have h : Builds V k j (network V k j) := by
    refine ⟨rfl,?_⟩
    intro n η ξ μ ν a b
    rw [network,BranchNetwork.step_entry]
    rfl
  constructor
  · intro g
    funext n
    induction n with
    | zero => exact g.1.trans h.1.symm
    | succ n ih =>
      ext ⟨⟨η,μ⟩,a⟩ ⟨⟨ξ,ν⟩,b⟩ : 1
      rw [g.2 n η ξ μ ν a b,h.2 n η ξ μ ν a b,ih]
  · rintro rfl
    exact h

theorem blank_eq (n : ℕ) : blank n = BranchNetwork.blank n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [blank,BranchNetwork.blank,ih]

theorem column_eq (η : Word L) :
    column L (network V k j L) η = continuation V k j L η := by
  ext a b : 1
  change network V k j L (η,a) (blank L,b) = _
  rw [blank_eq, BranchNetwork.blank_entry]

theorem actual_record :
    record L (network V k j L) = CoherentRestriction.rho V k j L := by
  ext η ξ : 1
  simp only [record,column_eq]
  rfl

theorem reduce_eq (A : Grade (k+L)) : reduce k L A = SelfTrace.reduce k L A := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [reduce,ih]
    rfl

include hV

/-- The input data in read are the two root operators. Recover their
local conditional unitary through the actual retained history. -/
theorem read_eq :
    read (network V 0 ()) k j = network V k j := by
  funext n
  have hg : whole (network V 0 ()) k n = CircuitSplit.whole V k n := by
    ext ⟨i,η,a⟩ ⟨r,ξ,b⟩ : 1
    rw [CircuitSplit.whole, Matrix.submatrix_apply, CircuitSplit.split_apply,
      CircuitSplit.split_apply]
    rfl
  have hh : inherited (network V 0 ()) k n = CircuitSplit.inherited V k n := by
    ext ⟨i,η,a⟩ ⟨r,ξ,b⟩ : 1
    rw [CircuitSplit.inherited_entry]
    rfl
  ext x y : 1
  rw [MaskedCircuit.read V hV k j n x y]
  simp only [read,slice,hg,hh]
  rfl

theorem view_eq :
    view (network V 0 ()) k j L = PassiveInduction.marginal V k j L := by
  rw [view,read_eq V hV,actual_record,PassiveInduction.marginal,
    PassiveInduction.coherent,BoundaryEnsemble.local_record V hV]
  rfl

theorem branch_eq (μ : Fin 4) :
    branch (network V 0 ()) k j μ L =
      MixedReadout.block k j 1 ((),μ) L (PassiveInduction.marginal V k j (1+L)) := by
  rw [branch,view_eq V hV]
  rfl

theorem at_frame : AtFrame V (network V 0 ()) k j := by
  refine ⟨corner_rank k j,piHistory_rank k j,
    (builds_iff V k j _).mpr (read_eq V hV k j),?_,?_,?_⟩
  · intro n
    rw [read_eq V hV,view_eq V hV,view_eq V hV,reduce_eq]
    have hr (hp : 0 < historyWeight V 0 () k j) :
        record n (network V k j n) = futureRecord V k j n := by
      rw [actual_record,CoherentRestriction.future_record V hV k j n hp]
    exact ⟨cut_iff V hV k j n,BranchNetwork.network_of_directions V k j hV n,
      ObserverInduction.addresses n,hr,
      PassiveRoot.self_recovery V hV k j n,PassiveRoot.consistent V hV k j n,
      (BoundaryEnsemble.ranks V hV k j n).2⟩
  · intro μ
    exact ⟨RadialShell.born_trace V k j μ,(RadialShell.born_from_polar V hV k j μ).2,(ObserverRecord.retained_step k j μ).2.2.2.2⟩
  · intro hp μ n hy
    rw [branch_eq V hV,view_eq V hV]
    have he := PassiveInduction.advance V hV k j n μ hp hy
    obtain ⟨hw,ht,hb,hc⟩ := he
    rw [PassiveInduction.recover_window V hV,← RadialShell.born_trace] at ht
    exact ⟨hw,ht,hb,hc⟩

omit hV in
/-- The exact proposition in the problem, using the solved OAQF base. -/
theorem passive_perspective : Claim := by
  constructor
  · intro W hw
    refine ⟨⟨network W 0 (),(builds_iff W 0 () _).mpr rfl,
      fun G hg => (builds_iff W 0 () G).mp hg⟩,?_⟩
    intro G hg
    rw [(builds_iff W 0 () G).mp hg]
    exact ⟨BranchNetwork.network_of_directions W 0 () hw,at_frame W hw⟩
  · intro n i l R
    rw [reduce_eq]
    exact SelfTrace.exact_iff n i l R

end
end PalomarChallenge.PerspectiveDraft
