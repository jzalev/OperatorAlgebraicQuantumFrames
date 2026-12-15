module
public import PartIIIRayUnitary
public import BoetteInterpolation
public import PartV6BuresFromTransitions
@[expose] public section

/-! III.3(vii): apply the Hermitian interpolation to the internally
derived ray shift. Its unit sample is the oriented history step. The
actual Bures arrow is checked on the nonzero dilation component, never
on the product of two orthogonal innovation projectors. -/
namespace PartIIIRayInterpolation
open BoundaryV2 ChallengeIV
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def rayUnitary (k : ℕ) (j : Word k) :
    Matrix.unitaryGroup (FrameIndex k × FrameIndex k) ℂ :=
  ⟨PartIIIRayUnitary.shift k j,
    Matrix.mem_unitaryGroup_iff'.mpr (PartIIIRayUnitary.shift_unitary k j).1⟩

def generator (k : ℕ) (j : Word k) : Superoperator (FrameIndex k) :=
  BoetteInterpolation.generator (rayUnitary k j)

theorem generator_hermitian (k : ℕ) (j : Word k) : (generator k j).IsHermitian :=
  BoetteInterpolation.generator_hermitian (rayUnitary k j)

def temporalStep (k : ℕ) (j : Word k) : Superoperator (FrameIndex k) :=
  NormedSpace.exp ((-Complex.I) • generator k j)

theorem temporal_step_is_ray_shift (k : ℕ) (j : Word k) :
    temporalStep k j=PartIIIRayUnitary.shift k j :=
  BoetteInterpolation.exp_generator (rayUnitary k j)

def corner (k : ℕ) (j : Word k) (t : ℝ) : Superoperator (FrameIndex k) :=
  adjointAction (BoetteInterpolation.interpolate (rayUnitary k j) t) (historyCorner k j 0)

theorem corner_integer (k : ℕ) (j : Word k) (r : ℕ) (hr : r≤k) :
    corner k j r=historyCorner k j ⟨r,by omega⟩ := by
  rw [corner,BoetteInterpolation.interpolate_integer]
  exact PartIIIRayUnitary.shift_ray k j r hr

theorem actual_bures_and_dilation (V : U4) (μ : Fin 4) :
    (windowBranch μ)ᴴ*PartV6BuresFromTransitions.cornerTransition V μ=
      PartVPropagation.branchStep V μ*pauliLine 0*(V:M)ᴴ :=
  PartV6BuresFromTransitions.receiving_transition_from_dilation V μ

theorem actual_bures_receiving_line (μ : Fin 4) :
    (windowBranch μ)ᴴ*pauliLine μ*windowBranch μ=pauliLine 0 :=
  PartV6BuresFromTransitions.receiving_temporal_line μ

theorem actual_bures_all_branches (W : WindowUnitaryFamily) (k : ℕ) (j : Word k)
    (μ : Fin 4) :
    let V := PartVPropagation.parent W k j
    let B := PartV6BuresFromTransitions.buresTransport V μ
    Bᴴ*B=(if (PartV6BuresFromTransitions.childWeight V μ).re=0 then 0
      else PartV6BuresFromTransitions.incomingCorner V) ∧
    B*Bᴴ=(if (PartV6BuresFromTransitions.childWeight V μ).re=0 then 0
      else pauliLine μ) :=
  PartV6BuresFromTransitions.actual_parent_bures_all W k j μ

end
end PartIIIRayInterpolation
