module
public import PartVMomentumSourceMatch
public import PartV6SpectralEventCurrent
public import PartV6RecordedMomentum
@[expose] public section

/-!
Preserve the intrinsic mass eigenspace of the SAME propagating defect
through the ACTUAL shared-root comparison. A local-frame advance need not
preserve the four event components of its temporal direction. They are
kept as distinct conditional observable data, not fixed absolute coordinates.

The theorem does not prescribe an eigenvalue exchange between particles,
assert that an interacting defect cannot change type, or establish the
full local-plus-incident momentum closure. This is the canonical spatial
carrier; it is not an assumed multiplicative compression to a type sector.
-/
namespace PartV6PropagatedMassForce
open BoundaryV2 ChallengeIV PartVPropagation PartVCarrierAdvance
open PartVMomentumSourceMatch PartV6SpectralEventCurrent
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem isometry_level {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] (J : Matrix β α ℂ) (hJ : Jᴴ*J=1)
    (A E : Operator α) (lam : ℝ) (he : E*A*E=(lam:ℂ) • E) :
    (J*E*Jᴴ)*(J*A*Jᴴ)*(J*E*Jᴴ)=(lam:ℂ) • (J*E*Jᴴ) := by
  calc
    _ = J*(E*A*E)*Jᴴ := by
      simp only [Matrix.mul_assoc,← Matrix.mul_assoc Jᴴ J,hJ,Matrix.one_mul]
    _ = _ := by rw [he]; simp only [Matrix.mul_smul,Matrix.smul_mul]

theorem unitary_component_change {α : Type*} [Fintype α] [DecidableEq α]
    (U : Operator α) (hU : IsMatrixUnitary U) (E : Operator α) (m vm vp : ℝ) :
    adjointAction Uᴴ (((m*vp:ℝ):ℂ) • adjointAction U E) -
      ((m*vm:ℝ):ℂ) • E = ((m*(vp-vm):ℝ):ℂ) • E := by
  have hi := (adjointAction_adjoint_inverse hU).1
  have he : adjointAction Uᴴ (adjointAction U E)=E := congrFun hi E
  have hs (z : ℂ) (X : Operator α) :
      adjointAction Uᴴ (z • X)=z • adjointAction Uᴴ X := by
    simp only [adjointAction,Matrix.mul_smul,Matrix.smul_mul]
  rw [hs,he,← sub_smul]
  congr 1
  push_cast
  ring

def intrinsicMode (V : U4) (P : EndM) (lam : ℝ) : M :=
  spatialPauliEmbedding *
    hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam *
      spatialPauliEmbeddingᴴ

theorem intrinsicMode_projector (V : U4) (P : EndM) (lam : ℝ) :
    intrinsicMode V P lam*intrinsicMode V P lam=intrinsicMode V P lam := by
  let E := hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam
  have he : E*E=E := hermitianSpectralProjector_idempotent _ _
  change (spatialPauliEmbedding*E*spatialPauliEmbeddingᴴ)*
    (spatialPauliEmbedding*E*spatialPauliEmbeddingᴴ)=_
  simp only [Matrix.mul_assoc,
    ← Matrix.mul_assoc spatialPauliEmbeddingᴴ spatialPauliEmbedding,
    spatialPauliEmbedding_isometry,Matrix.one_mul]
  rw [← Matrix.mul_assoc E,he]
  simp only [intrinsicMode,E,Matrix.mul_assoc]

def intrinsicQuadratic (V : U4) (P : EndM) : M :=
  spatialPauliEmbedding*spatialQuadratic V P*spatialPauliEmbeddingᴴ

theorem intrinsicMode_level (V : U4) (P : EndM) (lam : ℝ) :
    intrinsicMode V P lam*intrinsicQuadratic V P*intrinsicMode V P lam =
      (lam:ℂ) • intrinsicMode V P lam := by
  let E := hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam
  have he : E*spatialQuadratic V P*E=(lam:ℂ) • E :=
    hermitianSpectralProjector_sandwich _ _
  exact isometry_level spatialPauliEmbedding spatialPauliEmbedding_isometry
    (spatialQuadratic V P) E lam he

def sourceParent (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s : ℕ) (ell : Word s) : U4 := parent W (k+s) (futureLeaf k s r ell)

def modeAt (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (P : EndM) (lam : ℝ) : M :=
  adjointAction (relative W k r s d ell j)
    (intrinsicMode (sourceParent W k r s ell) P lam)

def quadraticAt (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (P : EndM) : M :=
  adjointAction (relative W k r s d ell j)
    (intrinsicQuadratic (sourceParent W k r s ell) P)

theorem mode_preserves_level (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (P : EndM) (lam : ℝ) :
    modeAt W k r s d ell j P lam*quadraticAt W k r s d ell j P*
      modeAt W k r s d ell j P lam =
        (lam:ℂ) • modeAt W k r s d ell j P lam := by
  let U := relative W k r s d ell j
  have hu : Uᴴ*U=1 := (relative_unitary W k r s d ell j).1
  exact isometry_level U hu (intrinsicQuadratic (sourceParent W k r s ell) P)
    (intrinsicMode (sourceParent W k r s ell) P lam) lam
    (intrinsicMode_level _ _ _)

theorem mode_step (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (mu : Fin 4) (P : EndM) (lam : ℝ) :
    modeAt W k r s (d+1) ell (j,mu) P lam =
      adjointAction (derivedChildWindow W (k+d) (futureLeaf k d r j) mu)
        (modeAt W k r s d ell j P lam) := by
  unfold modeAt
  rw [relative_succ,adjointAction_comp]

def momentumAt (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (P : EndM) (lam v : ℝ) : M :=
  ((Real.sqrt lam*v:ℝ):ℂ) • modeAt W k r s d ell j P lam

/-- The mass level is fixed by the propagated eigenspace; the event
component can change. No absolute-coordinate equality is assumed. -/
theorem momentum_direction_change (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (mu : Fin 4) (P : EndM)
    (lam vm vp : ℝ) :
    let U := derivedChildWindow W (k+d) (futureLeaf k d r j) mu
    adjointAction Uᴴ (momentumAt W k r s (d+1) ell (j,mu) P lam vp) -
      momentumAt W k r s d ell j P lam vm =
        ((Real.sqrt lam*(vp-vm):ℝ):ℂ) • modeAt W k r s d ell j P lam := by
  intro U
  change adjointAction Uᴴ (((Real.sqrt lam*vp:ℝ):ℂ) •
    modeAt W k r s (d+1) ell (j,mu) P lam) -
      ((Real.sqrt lam*vm:ℝ):ℂ) • modeAt W k r s d ell j P lam = _
  rw [mode_step]
  exact unitary_component_change U
    (derivedChildWindow_unitary W (k+d) (futureLeaf k d r j) mu)
    (modeAt W k r s d ell j P lam) (Real.sqrt lam) vm vp

theorem momentum_direction_pairing (W : WindowUnitaryFamily) (k : ℕ) (r : Word k)
    (s d : ℕ) (ell : Word s) (j : Word d) (mu : Fin 4) (P : EndM)
    (lam vm vp : ℝ) (R : M) :
    let U := derivedChildWindow W (k+d) (futureLeaf k d r j) mu
    (R*(adjointAction Uᴴ (momentumAt W k r s (d+1) ell (j,mu) P lam vp)-
      momentumAt W k r s d ell j P lam vm)).trace =
        ((Real.sqrt lam*(vp-vm):ℝ):ℂ)*(R*modeAt W k r s d ell j P lam).trace := by
  dsimp only
  rw [momentum_direction_change,Matrix.mul_smul,Matrix.trace_smul]
  rfl

/-- The same whole mass eigenspace inside ALL FOUR coherent output
components. The padding complement is not another particle mode. -/
def fullExchangeMode (V : U4) (P : EndM) (lam : ℝ) : Operator (Fin 4 × Index) :=
  PartV6RecordedMomentum.spatial V *
    hermitianSpectralProjector (spatialQuadratic_pos V P).isHermitian lam *
      (PartV6RecordedMomentum.spatial V)ᴴ

def fullExchangeQuadratic (V : U4) (P : EndM) : Operator (Fin 4 × Index) :=
  PartV6RecordedMomentum.spatial V*spatialQuadratic V P*
    (PartV6RecordedMomentum.spatial V)ᴴ

theorem full_exchange_preserves_level (V : U4) (P : EndM) (lam : ℝ) :
    fullExchangeMode V P lam*fullExchangeQuadratic V P*fullExchangeMode V P lam =
      (lam:ℂ) • fullExchangeMode V P lam :=
  isometry_level _ (PartV6RecordedMomentum.spatial_gram V) _ _ lam
    (hermitianSpectralProjector_sandwich _ _)

theorem full_exchange_from_actual_samples (V : U4) (P : EndM) :
    let S := PartV6RecordedMomentum.spatial V*(PartV6RecordedMomentum.spatial V)ᴴ
    S*quadraticDefectMatrix (PartV6RecordedMomentum.samples V P)*S =
      fullExchangeQuadratic V P := by
  intro S
  calc
    _ = PartV6RecordedMomentum.spatial V *
        ((PartV6RecordedMomentum.spatial V)ᴴ *
          quadraticDefectMatrix (PartV6RecordedMomentum.samples V P)*
            PartV6RecordedMomentum.spatial V) *
              (PartV6RecordedMomentum.spatial V)ᴴ := by
      simp only [S,Matrix.mul_assoc]
    _ = _ := by rw [PartV6RecordedMomentum.actual_recorded_quadratic]; rfl

theorem full_exchange_rest_spectral (V : U4) (P : EndM) :
    PartV6RecordedMomentum.rest V P =
      ∑ lam ∈ Finset.univ.image (spatialQuadratic_pos V P).isHermitian.eigenvalues,
        (Real.sqrt lam:ℂ) • fullExchangeMode V P lam := by
  rw [PartV6RecordedMomentum.rest,actualRest_spectral]
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    fullExchangeMode]










end
end PartV6PropagatedMassForce
