module
public import PartV6PropagatedMassForce
@[expose] public section

/-!
Resolve the one actual coherent dilation into its four output components.
The child maps are submatrices of the SAME spatial inclusion, not four
independently chosen windows. The full mode retains every off-diagonal
child block. Summing diagonal branch weights is justified only for the
identity/count pairing proved here, not for an arbitrary momentum operator.
-/
namespace PartV6FourChildMassResolution
open BoundaryV2 ChallengeIV PartV6PropagatedMassForce
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

def childSpatial (V : U4) (mu : Fin 4) : Matrix Index (Fin 3) ℂ :=
  (PartV6RecordedMomentum.spatial V).submatrix (fun i => (mu,i)) id

theorem child_gram_sum (V : U4) :
    (∑ mu : Fin 4,(childSpatial V mu)ᴴ*childSpatial V mu)=1 := by
  calc
    _ = (PartV6RecordedMomentum.spatial V)ᴴ*PartV6RecordedMomentum.spatial V := by
      ext i j
      simp only [childSpatial,Matrix.sum_apply,Matrix.mul_apply,
        Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,Fintype.sum_prod_type]
    _ = 1 := PartV6RecordedMomentum.spatial_gram V

/-- This is every child-to-child block of the same whole eigenspace. -/
theorem full_mode_child_block (V : U4) (P : EndM) (lam : ℝ) (mu nu : Fin 4) :
    (fullExchangeMode V P lam).submatrix (fun i => (mu,i)) (fun i => (nu,i)) =
      childSpatial V mu*
        hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam*
          (childSpatial V nu)ᴴ := by
  ext i j
  simp only [fullExchangeMode,childSpatial,Matrix.mul_apply,
    Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq]

theorem child_trace_sum (V : U4) (B : Operator (Fin 3)) :
    (∑ mu : Fin 4,(childSpatial V mu*B*(childSpatial V mu)ᴴ).trace)=B.trace := by
  have ht (mu : Fin 4) :
      (childSpatial V mu*B*(childSpatial V mu)ᴴ).trace=
        (B*((childSpatial V mu)ᴴ*childSpatial V mu)).trace := by
    simpa only [Matrix.mul_assoc] using
      Matrix.trace_mul_comm (childSpatial V mu) (B*(childSpatial V mu)ᴴ)
  simp_rw [ht]
  rw [← Matrix.trace_sum,← Matrix.mul_sum,child_gram_sum,Matrix.mul_one]

def childModeWeight (V : U4) (P : EndM) (lam : ℝ)
    (R : Operator (Fin 3)) (mu : Fin 4) : ℂ :=
  let E := hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam
  (childSpatial V mu*(E*R*E)*(childSpatial V mu)ᴴ).trace

/-- Whole-level weight is partitioned among the four children. R may be
the actual event-restricted spatial density derived in the prior modules. -/
theorem mass_level_weight_sum (V : U4) (P : EndM) (lam : ℝ)
    (R : Operator (Fin 3)) :
    (∑ mu : Fin 4,childModeWeight V P lam R mu)=
      (R*hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam).trace := by
  let E := hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam
  have he : E*E=E := hermitianSpectralProjector_idempotent _ _
  change (∑ mu : Fin 4,(childSpatial V mu*(E*R*E)*(childSpatial V mu)ᴴ).trace)=_
  rw [child_trace_sum]
  calc
    _ = (R*(E*E)).trace := by
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm E (R*E)
    _ = _ := by rw [he]

theorem mass_weighted_child_sum (V : U4) (P : EndM) (lam : ℝ)
    (R : Operator (Fin 3)) :
    (∑ mu : Fin 4,(Real.sqrt lam:ℂ)*childModeWeight V P lam R mu)=
      (Real.sqrt lam:ℂ)*
        (R*hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam).trace := by
  rw [← Finset.mul_sum,mass_level_weight_sum]






end
end PartV6FourChildMassResolution
