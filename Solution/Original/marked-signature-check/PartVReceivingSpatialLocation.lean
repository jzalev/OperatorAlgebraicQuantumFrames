module
public import PartVClosedQuadraticTransport
@[expose] public section

/-! The receiving local corner remains on its temporal line. The
three-dimensional carrier transported by the whole closed column lives
in the growing record coordinates; it must not be identified with the
fixed three-dimensional complement of the final internal window line.
This is a location/representation theorem, not a momentum balance law.
-/
namespace PartVReceivingSpatialLocation
open BoundaryV2 ChallengeIV PartVPropagation PartVSourceInclusion
open PartVClosedQuadraticTransport
open scoped Matrix BigOperators Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem Kstar (mu : Fin 4) : (windowBranch mu)ᴴ=windowBranch mu := by
  simp only [windowBranch,leftAction,twoSided_adjoint,pauli_selfadjoint,
    Matrix.conjTranspose_one]

theorem branch_temporal_support (V : U4) (mu : Fin 4) :
    pauliLine 0*branchStep V mu=branchStep V mu := by
  have ht : windowBranch mu*pauliLine mu*(windowBranch mu)ᴴ=pauliLine 0 := by
    exact (line_receiving mu mu).trans (congrArg pauliLine (receiving_label_self mu))
  have hk : windowBranch mu*windowBranch mu=1 := by
    simpa only [Kstar] using (windowBranch_unitary mu).1
  have hp : pauliLine mu*pauliLine mu=pauliLine mu := by
    simpa only [ite_true] using pauliLine_product mu mu
  unfold branchStep WindowPauliDilation.effect
  rw [← ht]
  simp only [Kstar,Matrix.mul_assoc,← Matrix.mul_assoc (windowBranch mu) (windowBranch mu),
    hk,Matrix.one_mul,← Matrix.mul_assoc (pauliLine mu) (pauliLine mu),hp]

def receivingTemporal : Operator (Fin 4 × Index) :=
  (1:Operator (Fin 4)) ⊗ₖ pauliLine 0

theorem closed_column_temporal (V : U4) :
    receivingTemporal*closedColumn V=closedColumn V := by
  ext ⟨mu,i⟩ j
  have h := congrArg (fun A : M => A i j) (branch_temporal_support V mu)
  change (∑ p : Fin 4 × Index,receivingTemporal (mu,i) p*closedColumn V p j)=_
  rw [Fintype.sum_prod_type]
  have he (nu : Fin 4) :
      (∑ b : Index,receivingTemporal (mu,i) (nu,b)*closedColumn V (nu,b) j)=
      if mu=nu then (pauliLine 0*branchStep V mu) i j else 0 := by
    by_cases hh : mu=nu
    · subst nu
      simp only [receivingTemporal,closedColumn,Matrix.kroneckerMap_apply,
        Matrix.one_apply_eq,one_mul,ite_true,Matrix.mul_apply]
    · simp [receivingTemporal,Matrix.kroneckerMap_apply,hh]
  simp_rw [he]
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true,closedColumn] using h

def receivingSpatial (V : U4) : Matrix (Fin 4 × Index) (Fin 3) ℂ :=
  closedColumn V*spatialPauliEmbedding

theorem receiving_spatial_isometry (V : U4) :
    (receivingSpatial V)ᴴ*receivingSpatial V=1 := by
  simp only [receivingSpatial,Matrix.conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (closedColumn V)ᴴ (closedColumn V),closedColumn_gram,
    Matrix.one_mul,spatialPauliEmbedding_isometry]

theorem receiving_spatial_temporal_internal (V : U4) :
    receivingTemporal*receivingSpatial V=receivingSpatial V := by
  rw [receivingSpatial,← Matrix.mul_assoc,closed_column_temporal]

theorem fixed_internal_spatial_annihilates (V : U4) :
    ((1:Operator (Fin 4 × Index))-receivingTemporal)*receivingSpatial V=0 := by
  rw [Matrix.sub_mul,Matrix.one_mul,receiving_spatial_temporal_internal,sub_self]

/-- The correct spatial compression still recovers the actual sector
quadratic, using this same column in both samples and spatial carrier. -/
theorem actual_receiving_quadratic (V : U4) (P : EndM) :
    (receivingSpatial V)ᴴ*
      quadraticDefectMatrix (fun s => closedColumn V*selectedSamples V P s*(closedColumn V)ᴴ)*
      receivingSpatial V=spatialQuadratic V P := by
  rw [quadratic_transport _ (closedColumn_gram V)]
  exact transported_compression _ (closedColumn_gram V) _ _







end
end PartVReceivingSpatialLocation
