module
public import PartVVariableOccurrenceApplication
public import ChallengeIV.IV3Quadratic
public import ChallengeIV.IV3Spectral
@[expose] public section

/-! The incident spectrum is evaluated from the SAME completed occurrence
on its incoming and receiving descriptions. A freely selected NEXT parent
is not substituted for either endpoint. The quadratic and square root are
the actual general sector construction, not a marked example or mass list. -/
namespace PartVMomentumSourceMatch
open BoundaryV2 ChallengeIV PartVPropagation
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem value_cast (W : WindowUnitaryFamily) {a b : ℕ}
    (hab : a=b) (ell : Word a) :
    W.value a ell=W.value b (cast (congrArg Word hab) ell) := by
  subst b
  rfl

theorem completed_parent_eq (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (eta : Word L) :
    parent W (k+(1+L)) (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta))=
      parent W ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta) := by
  apply Subtype.ext
  change W.value (k+(1+L)) (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta))=
    W.value ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta)
  rw [← futureLeaf_first_step k L j mu eta]
  exact value_cast W (Nat.add_assoc k 1 L).symm _

theorem completed_algebra_eq (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (eta : Word L) :
    actualSectorAlgebra
      (parent W (k+(1+L)) (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta)))=
      actualSectorAlgebra (parent W ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta)) := by
  rw [completed_parent_eq]

theorem completed_samples_eq (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (eta : Word L) (P : EndM) :
    selectedSamples
      (parent W (k+(1+L)) (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta))) P=
      selectedSamples (parent W ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta)) P := by
  rw [completed_parent_eq]

theorem completed_quadratic_eq (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (eta : Word L) (P : EndM) :
    spatialQuadratic
      (parent W (k+(1+L)) (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta))) P=
      spatialQuadratic (parent W ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta)) P := by
  rw [completed_parent_eq]

def actualRest (V : U4) (P : EndM) : Operator (Fin 3) :=
  spectralRestMomentum (spatialQuadratic V P) (spatialQuadratic_pos V P)

theorem actualRest_spectral (V : U4) (P : EndM) :
    actualRest V P=∑ lambda∈Finset.univ.image (spatialQuadratic_pos V P).isHermitian.eigenvalues,
      (Real.sqrt lambda:ℂ) • hermitianSpectralProjector
        (spatialQuadratic_pos V P).isHermitian lambda := spectralRestMomentum_eq_sum _ _

theorem actualRest_square (V : U4) (P : EndM) :
    actualRest V P*actualRest V P=spatialQuadratic V P := spectralRestMomentum_sq _ _

theorem completed_rest_eq (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (eta : Word L) (P : EndM) :
    actualRest (parent W (k+(1+L))
      (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta))) P=
      actualRest (parent W ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta)) P := by
  rw [completed_parent_eq]

def rootedComponent (V : U4) (P : EndM) (alpha : Fin 4) : Operator (Fin 3) :=
  (if alpha=0 then (1:ℂ) else 0) • actualRest V P

/-- The rooted one-hop chart in IV.3(vii) gives the temporal component of
the actual positive square root. No additional scale is inserted. -/
theorem completed_rooted_momentum_eq (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (eta : Word L) (P : EndM) (alpha : Fin 4) :
    rootedComponent (parent W (k+(1+L))
      (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta))) P alpha=
      rootedComponent (parent W ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta)) P alpha := by
  rw [completed_parent_eq]

/-- The same f0 selects the same receiving occurrence in both sums.
No statement about the older frame's separate origin is used. -/
theorem completed_incident_momentum_sums (W : WindowUnitaryFamily) (k L : ℕ)
    (j : Word k) (mu : Fin 4) (sector : (n : ℕ) → Word n → EndM)
    (x : Word L → EventPoint) (alpha : Fin 4) :
    (Matrix.blockDiagonal (fun eta : Word L => eventIndicator {0} (x eta) •
      rootedComponent
        (parent W (k+(1+L)) (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta)))
        (sector (k+(1+L)) (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta))) alpha):
          Operator (Fin 3 × Word L))=
      Matrix.blockDiagonal (fun eta : Word L => eventIndicator {0} (x eta) •
        rootedComponent (parent W ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta))
          (sector ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta)) alpha) := by
  apply congrArg (fun A : Word L → Operator (Fin 3) => Matrix.blockDiagonal A)
  funext eta
  rw [completed_parent_eq]
  have he : sector (k+(1+L)) (futureLeaf k (1+L) j (futureLeaf 1 L ((),mu) eta))=
      sector ((k+1)+L) (futureLeaf (k+1) L (j,mu) eta) := by
    rw [← futureLeaf_first_step k L j mu eta]
    have hc : ∀ {a b : ℕ} (hab : a=b) (ell : Word a),
        sector a ell=sector b (cast (congrArg Word hab) ell) := by
      intro a b hab ell
      subst b
      rfl
    exact hc (Nat.add_assoc k 1 L).symm _
  rw [he]

def sourceSpatialMomentum (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s : ℕ) (ell : Word s) (P : EndM) (alpha : Fin 4) : M :=
  spatialPauliEmbedding*rootedComponent
    (parent W (k+s) (futureLeaf k s r ell)) P alpha*spatialPauliEmbeddingᴴ

/-- This represents the same source spectral observable in the target
frame. Its source quadratic and spatial inclusion are fixed above; the
comparison is the pre-existing shared-root action of Parts II--III. -/
def representedMomentum (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (P : EndM) (alpha : Fin 4) : M :=
  adjointAction (PartVCarrierAdvance.relative W k r s d ell j)
    (sourceSpatialMomentum W k r s ell P alpha)

theorem representedMomentum_step (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (mu : Fin 4) (P : EndM) (alpha : Fin 4) :
    representedMomentum W k r s (d+1) ell (j,mu) P alpha=
      adjointAction (derivedChildWindow W (k+d) (futureLeaf k d r j) mu)
        (representedMomentum W k r s d ell j P alpha) := by
  unfold representedMomentum
  rw [PartVCarrierAdvance.relative_succ,adjointAction_comp]

/-- Passive comparison of one fixed source observable is conserved.
This is not the separate local-plus-incident interaction balance. -/
theorem representedMomentum_pullback (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (mu : Fin 4) (P : EndM) (alpha : Fin 4) :
    adjointAction (derivedChildWindow W (k+d) (futureLeaf k d r j) mu)ᴴ
      (representedMomentum W k r s (d+1) ell (j,mu) P alpha)=
        representedMomentum W k r s d ell j P alpha := by
  rw [representedMomentum_step]
  exact congrFun (adjointAction_adjoint_inverse
    (derivedChildWindow_unitary W (k+d) (futureLeaf k d r j) mu)).1 _









end
end PartVMomentumSourceMatch
