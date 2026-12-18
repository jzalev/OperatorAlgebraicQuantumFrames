module
public import StateMass
public import PartVMeasurementPOVM
@[expose] public section
/-!
# S.V.2(ii,iv). The actual state at a complete selected path

The state has all future indices and the original number of retained
carrier factors. A path consumes n of n+L labels. The incoming and
outgoing indices are related only by the D044 comparison and the
existing record restriction. No conditioning mass is discarded here.
-/
namespace PalomarChallenge.BranchPath
open Part8Draft Part9Draft StateMass
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev Space (L m : ℕ) := Word L × Copies SourceIndex m

def cut (n : ℕ) (ζ : Word n) (L m : ℕ) (R : Operator (Space (n+L) m)) :
    Operator (Space L m) :=
  let f := fun x : Space L m => (appendWord ζ L x.1,x.2)
  R.submatrix f f

def carry (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L m : ℕ) :=
  (1 : Operator (Word L)) ⊗ₖ copyMap (barred (pathComparison V k j n ζ)) m

def advance (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L m : ℕ)
    (R : Operator (Space (n+L) m)) : Operator (Space L m) :=
  adjointAction (carry V k j n ζ L m) (cut n ζ L m R)

theorem raw_path (V : ParentDirections) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L m : ℕ) :
    rawCarrierState V h ell (k+n) (appendWord j n ζ) L m =
    cut n ζ L m (rawCarrierState V h ell k j (n+L) m) := by
  unfold cut
  dsimp only
  rw [rawCarrierState,rawCarrierState, recordBlock_compression]
  congr 2
  ext ⟨η,a⟩ ⟨ξ,b⟩ : 1
  simp only [Matrix.submatrix_apply, jointRecord, prefixMatrix]
  apply historyMatrix_word_congr V (by omega)
  · simp only [wordList_append,List.append_assoc]
  · simp only [wordList_append,List.append_assoc]

theorem root_append (V : ParentDirections) (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) :
    rootPath V (k+n) (appendWord j n ζ) =
    pathComparison V k j n ζ * rootPath V k j := by
  induction n with
  | zero => cases ζ; simp [appendWord,pathComparison]
  | succ n ih =>
    obtain ⟨ζ,μ⟩ := ζ
    simp only [appendWord,rootPath,pathComparison,Matrix.mul_assoc]
    exact congrArg (childWindow V (k+n) (appendWord j n ζ) μ * ·) (ih ζ)

theorem carrier_append (V : ParentDirections) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (m : ℕ) :
    carrierFrame V h ell (k+n) (appendWord j n ζ) m =
      copyMap (barred (pathComparison V k j n ζ)) m * carrierFrame V h ell k j m := by
  rw [carrierFrame, carrierFrame,root_append, Matrix.mul_assoc,
    ← Part8Draft.barred_mul, copyMap_mul]

theorem selected_path (V : ParentDirections) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L m : ℕ) :
    advance V k j n ζ L m (jointState V h ell k j (n+L) m) =
    jointState V h ell (k+n) (appendWord j n ζ) L m := by
  unfold advance
  have hs : cut n ζ L m (jointState V h ell k j (n+L) m) =
      adjointAction ((1 : Operator (Word L)) ⊗ₖ carrierFrame V h ell k j m)
        (rawCarrierState V h ell (k+n) (appendWord j n ζ) L m) := by
    rw [raw_path]
    exact recordBlock_adjointAction (appendWord ζ L) _ _
  rw [hs, Part8Draft.adjointAction_mul, jointState, carrier_append,carry,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem path_unitary (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L m : ℕ) :
    IsMatrixUnitary (carry V k j n ζ L m) := by
  have hu : IsMatrixUnitary (pathComparison V k j n ζ) := by
    induction n with
    | zero => cases ζ; constructor <;> simp [pathComparison]
    | succ n ih =>
      obtain ⟨ζ,μ⟩ := ζ
      rw [pathComparison]
      exact matrixUnitary_mul (childWindow_unitary V hV (k+n) _ μ) (ih ζ)
  let B := barred (pathComparison V k j n ζ)
  have hB : IsMatrixUnitary B := barred_unitary hu
  have hc : ∀ u, IsMatrixUnitary (copyMap B u) := by
    intro u
    induction u with
    | zero => constructor <;> simp [copyMap]
    | succ u ih =>
      change IsMatrixUnitary (B ⊗ₖ copyMap B u)
      constructor <;> simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
        hB.1,hB.2,ih.1,ih.2, Matrix.one_kronecker_one]
  change IsMatrixUnitary ((1 : Operator (Word L)) ⊗ₖ copyMap B m)
  constructor <;> simp only [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,Matrix.one_mul,(hc m).1,(hc m).2,Matrix.one_kronecker_one]

theorem path_trace (V : ParentDirections) (hV : UnitaryDirections V)
    (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L m : ℕ)
    (R : Operator (Space (n+L) m)) :
    (advance V k j n ζ L m R).trace = (cut n ζ L m R).trace := by
  rw [advance, adjointAction, Matrix.trace_mul_cycle, (path_unitary V hV k j n ζ L m).1,
    Matrix.one_mul]

theorem passive_iff (V : ParentDirections) (h : ℕ) (ell : Word h)
    (k : ℕ) (j : Word k) (n : ℕ) (ζ : Word n) (L m : ℕ) (Y : Operator (Space L m)) :
    (∀ X, Matrix.trace (Y * X) =
      Matrix.trace (cut n ζ L m (jointState V h ell k j (n+L) m) *
        adjointAction (carry V k j n ζ L m)ᴴ X)) ↔
    Y = jointState V h ell (k+n) (appendWord j n ζ) L m := by
  rw [← selected_path]
  simpa only [advance,PartVRepresentedSource.restriction,adjointAction,
    Matrix.conjTranspose_conjTranspose] using
    PartVRepresentedSource.restriction_unique (carry V k j n ζ L m)ᴴ
      (cut n ζ L m (jointState V h ell k j (n+L) m)) Y

#print axioms passive_iff
#print axioms path_trace
end
end PalomarChallenge.BranchPath
