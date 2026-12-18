module
public import NetworkTail
public import PathPartition
@[expose] public section

/-!
# A cut of the S.V.0 circuit as an operator identity

Separate the first k addresses, the L later registers and the original
window by a permutation of the given indices. This cut is taken on the
full circuit, before restricting the inputs, selecting a particular
history or forming a density matrix.
-/
namespace PalomarChallenge.CircuitSplit
open BranchNetwork
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def split (k L : ℕ) : (Word k × (Word L × WindowIndex)) ≃ (Word (k+L) × WindowIndex) :=
  (Equiv.prodAssoc (Word k) (Word L) WindowIndex).symm.trans
    (Equiv.prodCongr (PathPartition.words k L) (Equiv.refl WindowIndex))

theorem split_apply (k L : ℕ) (i : Word k) (η : Word L) (a : WindowIndex) :
    split k L (i,η,a) = (appendWord i L η,a) :=
  congrArg (fun u => (u,a)) (PathPartition.words_apply k L i η)

def order (k L : ℕ) : (Word k × (Word L × WindowIndex)) ≃ ((Word k × WindowIndex) × Word L) where
  toFun p := ((p.1,p.2.2),p.2.1)
  invFun p := (p.1.1,p.2,p.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

variable (V : ParentDirections) (hV : UnitaryDirections V) (k L : ℕ)

/-- All entries of the original network in the displayed order. -/
def whole := (network V 0 () (k+L)).submatrix (split k L) (split k L)

/-- Each output prefix of the inherited circuit selects a whole continuation. -/
def layer := blocks (Equiv.prodComm (Word k) (Word L × WindowIndex)) (fun i => network V k i L)

/-- Before that selection, leave the later registers untouched. -/
def inherited := blocks (order k L) (fun _ => network V 0 () k)

theorem layer_entry (i j : Word k) (x y : Word L × WindowIndex) :
    layer V k L (i,x) (j,y) = if i = j then network V k i L x y else 0 := by
  rfl

theorem inherited_entry (i j : Word k) (η ξ : Word L) (a b : WindowIndex) :
    inherited V k L (i,η,a) (j,ξ,b) = if η = ξ then network V 0 () k (i,a) (j,b) else 0 := by
  rfl

theorem inherited_tensor :
    inherited V k L =
      (network V 0 () k ⊗ₖ (1 : Operator (Word L))).submatrix (order k L) (order k L) := by
  ext ⟨i,η,a⟩ ⟨j,ξ,b⟩ : 1
  rw [inherited_entry]
  simp [Matrix.kroneckerMap_apply,order,Matrix.one_apply]

include hV in
theorem layer_unitary : IsMatrixUnitary (layer V k L) :=
  blocks_unitary _ _ (fun i => network_of_directions V k i hV L)

include hV in
theorem inherited_unitary : IsMatrixUnitary (inherited V k L) :=
  blocks_unitary _ _ (fun _ => network_of_directions V 0 () hV k)

/-- The cut of the actual circuit includes arbitrary input suffixes and
off-diagonal record blocks. Its entrywise induction is NetworkTail.network_split. -/
theorem factor : whole V k L = layer V k L * inherited V k L := by
  ext ⟨i,η,a⟩ ⟨j,ξ,b⟩ : 1
  rw [whole, Matrix.submatrix_apply, split_apply, split_apply,
    NetworkTail.network_split, Matrix.mul_apply, Fintype.sum_prod_type]
  simp [Fintype.sum_prod_type, layer_entry, inherited_entry]

include hV in
theorem whole_unitary : IsMatrixUnitary (whole V k L) := by
  rw [factor]
  exact unitary_product _ _ (layer_unitary V hV k L) (inherited_unitary V hV k L)

/-- The leaf label selects the entire continuation on that input summand. -/
theorem layer_right (j : Word k) :
    layer V k L * (Matrix.single j j (1:ℂ) ⊗ₖ (1 : Circuit L)) =
      Matrix.single j j (1:ℂ) ⊗ₖ network V k j L := by
  ext ⟨i,x⟩ ⟨u,y⟩ : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases hi : i = j <;> by_cases hu : u = j <;>
    simp [Matrix.kroneckerMap_apply,layer_entry,Matrix.one_apply,hi,hu,Ne.symm]

/-- The same operator is obtained by selecting the output summand. -/
theorem layer_left (j : Word k) :
    (Matrix.single j j (1:ℂ) ⊗ₖ (1 : Circuit L)) * layer V k L =
      Matrix.single j j (1:ℂ) ⊗ₖ network V k j L := by
  ext ⟨i,x⟩ ⟨u,y⟩ : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  by_cases hi : i = j <;> by_cases hu : u = j <;>
    simp [Matrix.kroneckerMap_apply,layer_entry,Matrix.one_apply,hi,hu,Ne.symm]

end
end PalomarChallenge.CircuitSplit
