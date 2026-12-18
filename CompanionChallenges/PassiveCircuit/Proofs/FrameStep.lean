module
public import PresentCircuit
@[expose] public section

/-! Express S.V.0(ii) in the instantaneous child frame of S.I.2.
Only the original S.V.0 gates act. The two permutations distinguish
the new record factor from the boundary window. -/
namespace PalomarChallenge.FrameStep
open Part8Draft Part9Draft Part9Draft.FutureMarginal BranchNetwork PresentCircuit AlignedShell
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- In the new record factor, express the Pauli basis relative to μ. -/
def localBasis (μ : Fin 4) := (windowLeft μ)ᴴ * pauliCoordinatesᴴ

/-- Keep the old circuit indices together, putting the newly recorded factor last. -/
def order (k : ℕ) : (Coord (k+1) × WindowIndex) ≃ ((Coord k × WindowIndex) × WindowIndex) where
  toFun p := (((operatorStepIndex k p.1).1,p.2),(operatorStepIndex k p.1).2)
  invFun p := ((operatorStepIndex k).symm (p.1.1,p.2),p.1.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem basis_step (k : ℕ) :
    basis (k+1) = (basis k ⊗ₖ pauliCoordinatesᴴ).submatrix (operatorStepIndex k) id := by
  ext ⟨⟨a,r⟩,⟨b,s⟩⟩ ⟨i,ν⟩ : 1
  have hn : hsLength (Q (k+1) (i,ν)) = hsLength (Q k i) * Real.sqrt 2 := by
    rw [(PauliShell.lengths _ _).1,(PauliShell.lengths _ _).1,pow_succ,
      Real.sqrt_mul (by positivity)]
  simp only [basis,ray,vec,normalizedQ,Matrix.submatrix_apply,operatorStepIndex,
    Equiv.coe_fn_mk,id_eq,Matrix.kroneckerMap_apply,Matrix.conjTranspose_apply,
    pauliCoordinates,Matrix.smul_apply,smul_eq_mul,hn]
  simp [Q,Matrix.kroneckerMap_apply]
  ring

variable (V : ParentDirections) (hV : UnitaryDirections V) (k : ℕ) (j : Word k) (μ : Fin 4)
include hV
private theorem chart_step :
    chart V (k+1) (j,μ) =
      (chart V k j ⊗ₖ localBasis μ).submatrix (operatorStepIndex k) id := by
  have ha : aligned V (k+1) (j,μ) =
      (aligned V k j ⊗ₖ windowLeft μ).submatrix (operatorStepIndex k) (operatorStepIndex k) := by
    rw [aligned_step V hV, liftWindow,extendComparison,← map_mul,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
    rfl
  rw [chart,ha,basis_step,Matrix.conjTranspose_submatrix]
  erw [Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul]
  rfl

private theorem regroup :
    coordinates V (k+1) (j,μ) =
      (coordinates V k j ⊗ₖ localBasis μ).submatrix (order k) (freshOrder k) := by
  rw [coordinates,chart_step V hV,coordinates]
  ext ⟨u,a⟩ ⟨⟨i,r⟩,b⟩ : 1
  simp only [Matrix.kroneckerMap_apply,Matrix.submatrix_apply,order,freshOrder,
    Equiv.coe_fn_mk,id_eq]
  ring

/-- Express the same previous circuit with the new factor left untouched. -/
def inherited (k : ℕ) (M : Operator (Coord k × WindowIndex)) :=
  (M ⊗ₖ (1 : WindowOperator)).submatrix (order k) (order k)

private theorem previous :
    let W := coordinates V (k+1) (j,μ)
    W * padded k (network V 0 () k) * Wᴴ = inherited k (present V k j) := by
  have hR : localBasis μ * (localBasis μ)ᴴ = 1 := by
    rw [localBasis,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,
      ← Matrix.mul_assoc pauliCoordinatesᴴ,GaugeStatements.pauliCoordinates_gram,Matrix.one_mul]
    exact (BoundaryV2.windowBranch_unitary μ).1
  have he : padded k (network V 0 () k) =
      (network V 0 () k ⊗ₖ (1 : Operator (Fin 4))).submatrix (freshOrder k) (freshOrder k) := by
    ext ⟨⟨i,r⟩,a⟩ ⟨⟨l,s⟩,b⟩ : 1
    by_cases h : r = s <;> simp [padded,blocks,Matrix.blockDiagonal_apply,
      freshOrder,Matrix.kroneckerMap_apply,h]
  dsimp only
  rw [regroup V hV,he,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv,Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.mul_one,hR]
  rfl

/-- Input-side form of S.V.0(i). Each C028 effect controls its own shift. -/
def gate (X : WindowOperator) : Gate :=
  orient * (((1 : Operator (Fin 4)) ⊗ₖ X) *
    ∑ r : Fin 4, WindowControl.shift r ⊗ₖ measurementEffect X r)

/-- The full instantaneous parent and child circuits fix the intervening
layer uniquely. D may be any operator in the child's chart. There is no
assumption that D is controlled, or even that D is unitary. -/
theorem passive_step (D : Operator (Coord (k+1) × WindowIndex)) :
    let W := coordinates V (k+1) (j,μ)
    present V (k+1) (j,μ) = D * inherited k (present V k j) ↔
      D = W * controlled k (fun i => gate (V k i)) * Wᴴ := by
  let W := coordinates V (k+1) (j,μ)
  let P := inherited k (present V k j)
  let G := controlled k (fun i => gate (V k i))
  have cw : Wᴴ * W = 1 := (coordinates_unitary V hV _ _).1
  have hp : P * Pᴴ = 1 := by
    have hu := (full_circuit V hV k j).1.2
    unfold P inherited
    rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      hu, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.submatrix_one_equiv]
  have hg : gates V 0 () k = fun i => gate (V k i) := by
    funext i
    rw [gates, NetworkTail.empty_prefix V,WindowControl.effect_control _ (hV k i)]
    rfl
  have hs : present V (k+1) (j,μ) = W * G * Wᴴ * P := by
    have he : W * padded k (network V 0 () k) * Wᴴ = P := previous V hV k j μ
    rw [← he,present,network,hg]
    change W * (G * padded k (network V 0 () k)) * Wᴴ = _
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W,cw,Matrix.one_mul]
  change present V (k+1) (j,μ) = D * P ↔ D = W * G * Wᴴ
  rw [hs]
  constructor
  · intro e
    simpa only [Matrix.mul_assoc,hp,Matrix.mul_one] using
      congrArg (fun X => X * Pᴴ) e.symm
  · rintro rfl
    rfl

#print axioms passive_step
end
end PalomarChallenge.FrameStep
