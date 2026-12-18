module
public import CircuitSplit
public import PassiveConditioning
public import FrameStep
@[expose] public section

/-!
# The local continuation as a reducing block of the closed circuit

Cut S.V.0(ii) after k records. T changes only the prefix coordinates.
The relative operator is calculated from the two complete circuits,
with the inherited one extended by the identity on the later registers.
No list of local continuation gates is an input to this calculation.

The operator equation in 'identifies' holds on all columns, even when
the root state gives the current address zero weight. The later density
equations use precisely the D033 preparation, and conditioning requires
positive mass. The two kinds of access are distinguished throughout.
-/
namespace PalomarChallenge.PassiveCircuit
open Part8Draft Part9Draft Part9Draft.FutureMarginal PresentCircuit BranchNetwork
open PassiveConditioning (selected)
local notation "P₀" => PassiveConditioning.origin
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Space (k L : ℕ) := Coord k × (Word L × WindowIndex)
abbrev Raw (k L : ℕ) := Word k × (Word L × WindowIndex)
def corner (k L : ℕ) := P₀ k ⊗ₖ (1 : Circuit L)
def start (L : ℕ) := prepare L * pauliLine 0 * (prepare L)ᴴ

variable (V : ParentDirections) (hV : UnitaryDirections V)
  (k : ℕ) (j : Word k) (L : ℕ)

def shiftBasis := chart V k j ⊗ₖ (1 : Circuit L)
def view (R : Operator (Raw k L)) : Operator (Space k L) :=
  shiftBasis V k j L * R * (shiftBasis V k j L)ᴴ
def total := view V k j L (CircuitSplit.whole V k L)
def past := view V k j L (CircuitSplit.inherited V k L)
def relative := total V k j L * (past V k j L)ᴴ

/-- The inherited operator is exactly the present one, tensored with
the identity on the new registers. The permutation is bookkeeping. -/
def regroup (k L : ℕ) : Space k L ≃ ((Coord k × WindowIndex) × Word L) where
  toFun p := ((p.1,p.2.2),p.2.1)
  invFun p := (p.1.1,p.2,p.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

theorem past_is_present :
    past V k j L = (present V k j ⊗ₖ (1 : Operator (Word L))).submatrix
      (regroup k L) (regroup k L) := by
  have ht : shiftBasis V k j L =
      (coordinates V k j ⊗ₖ (1 : Operator (Word L))).submatrix
        (regroup k L) (CircuitSplit.order k L) := by
    ext ⟨a,η,x⟩ ⟨i,ξ,y⟩ : 1
    by_cases h : η = ξ <;> simp [h,shiftBasis,coordinates,regroup,CircuitSplit.order,Matrix.kroneckerMap_apply,
      Matrix.one_apply]
  rw [past,view,ht,CircuitSplit.inherited_tensor,Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
    Matrix.one_mul,Matrix.one_mul]
  rfl

theorem view_adjoint (A : Operator (Raw k L)) :
    (view V k j L A)ᴴ = view V k j L Aᴴ := by
  simp only [view,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

include hV

theorem view_mul (A B : Operator (Raw k L)) :
    view V k j L A * view V k j L B = view V k j L (A * B) := by
  have ht : (shiftBasis V k j L)ᴴ * shiftBasis V k j L = 1 := by
    rw [shiftBasis,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,(chart_laws V hV k j).1,Matrix.one_mul,
      Matrix.one_kronecker_one]
  simp only [view,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (shiftBasis V k j L)ᴴ,ht,Matrix.one_mul]

theorem view_one : view V k j L 1 = 1 := by
  rw [view,Matrix.mul_one,shiftBasis,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,(chart_laws V hV k j).2.1,Matrix.one_mul,Matrix.one_kronecker_one]

theorem view_unitary (A : Operator (Raw k L)) (h : IsMatrixUnitary A) :
    IsMatrixUnitary (view V k j L A) := by
  constructor <;> rw [view_adjoint,view_mul V hV]
  · rw [h.1,view_one V hV]
  · rw [h.2,view_one V hV]

/-- In the frame of j the j-th control is the common unit line. -/
theorem recenter (X : Circuit L) :
    view V k j L (Matrix.single j j (1:ℂ) ⊗ₖ X) = P₀ k ⊗ₖ X := by
  rw [view,shiftBasis,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one,
    (chart_laws V hV k j).2.2]
  rfl

theorem cancellation :
    relative V k j L = view V k j L (CircuitSplit.layer V k L) := by
  rw [relative,total,past,view_adjoint,view_mul V hV,CircuitSplit.factor,
    Matrix.mul_assoc,(CircuitSplit.inherited_unitary V hV k L).2,Matrix.mul_one]

theorem closed :
    IsMatrixUnitary (total V k j L) ∧ IsMatrixUnitary (past V k j L) ∧
    IsMatrixUnitary (relative V k j L) := by
  rw [cancellation V hV]
  exact ⟨view_unitary V hV k j L _ (CircuitSplit.whole_unitary V hV k L),
    view_unitary V hV k j L _ (CircuitSplit.inherited_unitary V hV k L),
    view_unitary V hV k j L _ (CircuitSplit.layer_unitary V hV k L)⟩

/-- The identity line reduces the whole relative operator. Both the
input and output restrictions give the same entire continuation. -/
theorem reducing :
    corner k L * relative V k j L = P₀ k ⊗ₖ network V k j L ∧
    relative V k j L * corner k L = P₀ k ⊗ₖ network V k j L := by
  rw [cancellation V hV,corner,← recenter V hV k j L 1,
    view_mul V hV,view_mul V hV,CircuitSplit.layer_left,CircuitSplit.layer_right,
    recenter V hV]
  exact ⟨rfl,rfl⟩

include j in
private theorem origin_trace : Matrix.trace (P₀ k) = 1 := by
  obtain ⟨ht,_,he⟩ := chart_laws V hV k j
  rw [PassiveConditioning.origin,← he,Matrix.trace_mul_cycle,ht,Matrix.one_mul,Matrix.trace_single_eq_same]

omit hV in
/-- Contract only the prefix indices. All suffix and window pairs remain. -/
def read (k L : ℕ) (M : Operator (Space k L)) : Circuit L :=
  fun x y => ∑ a : Coord k, M (a,x) (a,y)

include j in
theorem read_line (X : Circuit L) : read k L (P₀ k ⊗ₖ X) = X := by
  ext x y : 1
  change (∑ a, P₀ k a a * X x y) = X x y
  rw [← Finset.sum_mul]
  change Matrix.trace (P₀ k) * X x y = _
  rw [origin_trace V hV k j,one_mul]

/-- A formula using the total and inherited matrices in the present
frame. It has no conditioning denominator. -/
theorem extract :
    read k L (corner k L * relative V k j L) = network V k j L := by
  rw [(reducing V hV k j L).1,read_line V hV k j]

/-- The only Y compatible with the selected row of the total and
the given inherited circuit. Y is not assumed unitary or controlled. -/
theorem identifies (Y : Circuit L) :
    corner k L * total V k j L = (P₀ k ⊗ₖ Y) * past V k j L ↔
      Y = network V k j L := by
  have hu := (closed V hV k j L).2.1
  constructor
  · intro he
    have hh := extract V hV k j L
    rw [relative,← Matrix.mul_assoc,he,Matrix.mul_assoc,hu.2,Matrix.mul_one,
      read_line V hV k j] at hh
    exact hh
  · rintro rfl
    rw [← (reducing V hV k j L).1,relative,Matrix.mul_assoc,Matrix.mul_assoc,
      hu.1,Matrix.mul_one]

/-- On the chosen block it is the entire suffix operator that evolves.
X can have arbitrary off-diagonal entries. -/
theorem evolve (X : Circuit L) :
    relative V k j L * (P₀ k ⊗ₖ X) * (relative V k j L)ᴴ =
      P₀ k ⊗ₖ (network V k j L * X * (network V k j L)ᴴ) := by
  have hp : P₀ k * P₀ k = P₀ k := (normalizedCorner_projection _).2
  have hs : (P₀ k)ᴴ = P₀ k := (normalizedCorner_projection _).1
  have h := (reducing V hV k j L).2
  have he : corner k L * (P₀ k ⊗ₖ X) * corner k L = P₀ k ⊗ₖ X := by
    rw [corner,← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,
      hp,hp,Matrix.one_mul,Matrix.mul_one]
  have ht := congrArg Matrix.conjTranspose h
  rw [Matrix.conjTranspose_mul,show (corner k L)ᴴ = corner k L by
    rw [corner,Matrix.conjTranspose_kronecker,hs,Matrix.conjTranspose_one],
    Matrix.conjTranspose_kronecker,hs] at ht
  rw [← he,← Matrix.mul_assoc,← Matrix.mul_assoc,h,
    Matrix.mul_assoc _ (corner k L),ht,← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul,hp,hp]

/-- The relative operator acting on the prescribed temporal input produces
the very same joint state as conditioning the global D033 output. The
weight is kept outside the conjugation so this holds at zero mass too. -/
theorem actual_state :
    selected V k j L =
      (historyWeight V 0 () k j : ℂ) •
      (relative V k j L * (P₀ k ⊗ₖ start L) * (relative V k j L)ᴴ) := by
  have he : network V k j L * start L * (network V k j L)ᴴ = Omega V k j L := by
    rw [start,← joint_state]
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [evolve V hV,he]
  exact PassiveCut.passive_joint V hV k j L

/-- The normalizer belongs to the original cut. Both suffix indices
are retained before the record is traced. -/
theorem internal (hp : 0 < historyWeight V 0 () k j) :
    relative V k j L * (P₀ k ⊗ₖ start L) * (relative V k j L)ᴴ =
      PartVMeasurementPOVM.normalize (selected V k j L) := by
  rw [PartVMeasurementPOVM.normalize,PassiveConditioning.trace_selected V hV,
    actual_state V hV,inv_smul_smul₀ (by exact_mod_cast hp.ne' :
      (historyWeight V 0 () k j : ℂ) ≠ 0)]

/-- The induced operator sequence is read from the two closed circuits in
the prefix chart. Its definition uses neither a choice of probe nor a
lookup table of local continuations. -/
def induced := read k L (corner k L * relative V k j L)

/-- Each control in a continuation layer has the four C028 input
effects of this very window, including the receiving orientation. -/
def controls (η : Word L) := FrameStep.gate (V (k+L) (appendWord j L η))

theorem controls_eq : controls V k j L = gates V k j L := by
  funext η
  exact (WindowControl.effect_control _ (hV _ _)).symm

theorem initial : induced V k j 0 = 1 := by
  rw [induced,extract V hV,network]

/-- Iteration from the identity uses the full S.V.0 layer at every
depth, with all 4^L control positions at once. -/
theorem successor :
    induced V k j (L+1) =
      controlled L (controls V k j L) * padded L (induced V k j L) := by
  rw [induced,induced,extract V hV,extract V hV,controls_eq V hV,network]

/-- The base and the four-way controlled recursion characterize the
passive readout among arbitrary sequences of matrices. -/
theorem induction_iff (Z : (n : ℕ) → Circuit n) :
    (Z 0 = 1 ∧ ∀ n, Z (n+1) =
      controlled n (controls V k j n) * padded n (Z n)) ↔
    ∀ n, Z n = induced V k j n := by
  constructor
  · rintro ⟨h0,hs⟩ n
    induction n with
    | zero => rw [h0,initial V hV]
    | succ n ih => rw [hs,ih,successor V hV]
  · intro e
    exact ⟨(e 0).trans (initial V hV k j),fun n => by
      rw [e (n+1),e n,successor V hV]⟩

end
end PalomarChallenge.PassiveCircuit
