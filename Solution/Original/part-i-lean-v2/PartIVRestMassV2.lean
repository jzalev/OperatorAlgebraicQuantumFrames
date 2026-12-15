module
public import PartIIIFieldV2
public import PartIVStationaryMassV2
@[expose] public section

/-!
# IV.3(vii) · Event momentum and the spectral quadratic

The event projector acts on the future labels and the spectral projector acts
on the spatial carrier at each label. The two traces below use the same event
region, density and spectral projector.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder

variable {ι : Type*} [Fintype ι]

/-- Trace against the Part III event projector, with one operator block on the
spatial carrier for each future label. -/
def spectralEventTrace (depth : ℕ) (a : PauliFourierAmplitude depth)
    (M : Set EventPoint) (rho X : Word depth → Operator ι) : ℂ :=
  Matrix.trace (Matrix.blockDiagonal rho * Matrix.blockDiagonal (fun eta =>
    pauliFourierEventProjector depth a M eta eta • X eta))

theorem spectralEventTrace_eq_sum (depth : ℕ) (a : PauliFourierAmplitude depth)
    (M : Set EventPoint) (rho X : Word depth → Operator ι) :
    spectralEventTrace depth a M rho X =
      ∑ eta, eventIndicator M (pauliFourierEventPosition depth a eta) *
        spectralWeight (rho eta) (X eta) := by
  unfold spectralEventTrace
  rw [← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    pauliFourierEventProjector, eventProjector, Matrix.diagonal_apply_eq, spectralWeight]

/-- Event restriction carries the leafwise sandwich identity to the event traces. -/
theorem spectralEventQuadratic_eq_of_sandwich (depth : ℕ) (a : PauliFourierAmplitude depth)
    (M : Set EventPoint) (rho A P : Word depth → Operator ι) (lambda : ℝ)
    (h : ∀ eta, P eta * A eta * P eta = (lambda : ℂ) • P eta) :
    spectralEventTrace depth a M rho (fun eta => P eta * A eta * P eta) =
      (lambda : ℂ) * spectralEventTrace depth a M rho P := by
  simp only [spectralEventTrace_eq_sum, h, spectralWeight, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun eta _ => by ring

/-- The stationary operator and its spectral projector may vary across the future labels. -/
theorem spectralEventQuadratic_eq (depth : ℕ) (a : PauliFourierAmplitude depth)
    (M : Set EventPoint) (rho A : Word depth → Operator ι) [DecidableEq ι]
    (hA : ∀ eta, (A eta).IsHermitian) (lambda : ℝ) :
    spectralEventTrace depth a M rho (fun eta =>
        hermitianSpectralProjector (hA eta) lambda * A eta *
          hermitianSpectralProjector (hA eta) lambda) =
      (lambda : ℂ) * spectralEventTrace depth a M rho
        (fun eta => hermitianSpectralProjector (hA eta) lambda) :=
  spectralEventQuadratic_eq_of_sandwich depth a M rho A
    (fun eta => hermitianSpectralProjector (hA eta) lambda) lambda
    (fun eta => hermitianSpectralProjector_sandwich (hA eta) lambda)

theorem spectralEventQuadratic_div_eq (depth : ℕ) (a : PauliFourierAmplitude depth)
    (M : Set EventPoint) (rho A : Word depth → Operator ι) [DecidableEq ι]
    (hA : ∀ eta, (A eta).IsHermitian) (lambda : ℝ)
    (hweight : spectralEventTrace depth a M rho
      (fun eta => hermitianSpectralProjector (hA eta) lambda) ≠ 0) :
    spectralEventTrace depth a M rho (fun eta =>
        hermitianSpectralProjector (hA eta) lambda * A eta *
          hermitianSpectralProjector (hA eta) lambda) /
      spectralEventTrace depth a M rho
        (fun eta => hermitianSpectralProjector (hA eta) lambda) = (lambda : ℂ) := by
  rw [spectralEventQuadratic_eq depth a M rho A hA lambda]
  exact mul_div_cancel_right₀ _ hweight

/-- The type-conditioned trace of a Pauli–Fourier event observable. Each
coefficient acts as a scalar on the spatial carrier at its future label. -/
def typeProjectedPauliFourierExpectation (depth : ℕ)
    (a b : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho P : Word depth → Operator ι) (alpha : Fin 4) : ℂ :=
  spectralEventTrace depth a M rho (fun eta =>
    pauliFourierCoordinateObservable depth b alpha eta eta • P eta) /
      spectralEventTrace depth a M rho P

theorem typeProjectedPauliFourierExpectation_eq_of_constant_component
    (depth : ℕ) (a b : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho P : Word depth → Operator ι) (alpha : Fin 4) (value : ℝ)
    (h : ∀ eta, pauliFourierEventPosition depth a eta ∈ M →
      pauliFourierEventPosition depth b eta alpha = value)
    (hweight : spectralEventTrace depth a M rho P ≠ 0) :
    typeProjectedPauliFourierExpectation depth a b M rho P alpha = value := by
  rw [typeProjectedPauliFourierExpectation, div_eq_iff hweight]
  simp only [spectralEventTrace_eq_sum, Finset.mul_sum, pauliFourierCoordinateObservable,
    coordinateObservable, Matrix.diagonal_apply_eq, spectralWeight,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun eta _ => ?_
  by_cases heta : pauliFourierEventPosition depth a eta ∈ M
  · simp [eventIndicator_mem heta, h eta heta]
  · simp [eventIndicator_not_mem heta]

/-- On a single future label, a scalar observable gives the same value for
every positive-weight spectral sector. -/
theorem typeProjectedPauliFourierExpectation_eq_of_singleton_fiber
    (depth : ℕ) (a b : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho P : Word depth → Operator ι) (alpha : Fin 4) (eta : Word depth)
    (hfiber : ∀ xi, pauliFourierEventPosition depth a xi ∈ M → xi = eta)
    (hweight : spectralEventTrace depth a M rho P ≠ 0) :
    typeProjectedPauliFourierExpectation depth a b M rho P alpha =
      pauliFourierEventPosition depth b eta alpha :=
  typeProjectedPauliFourierExpectation_eq_of_constant_component
    depth a b M rho P alpha _ (fun xi hxi => by rw [hfiber xi hxi]) hweight

/-- Fourier amplitudes of the transported temporal basis column in the
canonical one-hop chart of Part III. -/
def oneHopTemporalAmplitude (depth : ℕ) : PauliFourierAmplitude depth :=
  pauliFourierCoefficient depth fun eta alpha => oneHopBasis depth eta alpha 0

theorem typeProjectedOneHopTimeDirection
    (depth : ℕ) (a : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho P : Word depth → Operator ι) (alpha : Fin 4)
    (hweight : spectralEventTrace depth a M rho P ≠ 0) :
    typeProjectedPauliFourierExpectation depth a (oneHopTemporalAmplitude depth)
        M rho P alpha =
      ((if alpha = 0 then 1 else 0 : ℝ) : ℂ) := by
  refine typeProjectedPauliFourierExpectation_eq_of_constant_component
    depth a _ M rho P alpha _ (fun eta _ => ?_) hweight
  simp [oneHopTemporalAmplitude, pauliFourier_inversion, oneHopBasis_eq_one,
    Matrix.one_apply]

/-- The determinant tested in the rest-mass comparison is the contraction
with the metric from Part III's canonical one-hop basis. -/
theorem pauliEventCarrier_det_eq_oneHopMetric
    (depth : ℕ) (eta : Word depth) (v : EventPoint) :
    Matrix.det (pauliEventCarrier v) =
      ((∑ alpha : Fin 4, ∑ beta : Fin 4,
        oneHopLeafMetric depth eta alpha beta * v alpha * v beta : ℝ) : ℂ) := by
  rw [oneHopLeafMetric_eq_pauliMinkowskiForm, pauliEventCarrier_det]
  congr 1
  norm_num [pauliMinkowskiForm, Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

theorem typeProjectedOneHopTimeCarrier_det
    (depth : ℕ) (a : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho P : Word depth → Operator ι)
    (hweight : spectralEventTrace depth a M rho P ≠ 0) :
    Matrix.det (∑ alpha : Fin 4,
      typeProjectedPauliFourierExpectation depth a (oneHopTemporalAmplitude depth)
        M rho P alpha • pauli alpha) = 1 := by
  simp only [typeProjectedOneHopTimeDirection depth a M rho P _ hweight]
  change Matrix.det (pauliEventCarrier (fun alpha => if alpha = 0 then 1 else 0)) = 1
  rw [pauliEventCarrier_det]
  norm_num

theorem hermitianSpectralProjector_trace_pos [DecidableEq ι]
    {A : Operator ι} (hA : A.IsHermitian) (g : ι) :
    0 < (Matrix.trace (hermitianSpectralProjector hA (hA.eigenvalues g))).re := by
  classical
  have hU : (hA.eigenvectorUnitary : Operator ι)ᴴ * hA.eigenvectorUnitary = 1 :=
    Unitary.coe_star_mul_self hA.eigenvectorUnitary
  rw [hermitianSpectralProjector, Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul,
    diagonalSpectralProjector, Matrix.trace_diagonal]
  have hcast : (∑ i, if hA.eigenvalues i = hA.eigenvalues g then (1 : ℂ) else 0) =
      ((∑ i, if hA.eigenvalues i = hA.eigenvalues g then 1 else 0 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => by split_ifs <;> norm_num
  rw [hcast, Complex.ofReal_re]
  exact Finset.sum_pos' (fun i _ => by split_ifs <;> norm_num)
    ⟨g, Finset.mem_univ _, by simp⟩

/-- The spatial quadratic of the realized stationary parent has at least two
different eigenvalues. Its exact off-diagonal entry rules out a scalar matrix. -/
theorem stationaryFullSpatialQuadratic_exists_distinct_eigenvalues :
    let hA := (stationarySpatialQuadratic_posSemidef stationaryFullParent 1).isHermitian
    ∃ g h, hA.eigenvalues g ≠ hA.eigenvalues h := by
  classical
  let A := stationarySpatialQuadratic stationaryFullParent 1
  let hA : A.IsHermitian :=
    (stationarySpatialQuadratic_posSemidef stationaryFullParent 1).isHermitian
  change ∃ g h, hA.eigenvalues g ≠ hA.eigenvalues h
  by_contra! h
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
      (hA.eigenvalues 0 : ℂ) • (1 : Operator (Fin 3)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.smul_apply, h i 0]
    · simp [Matrix.smul_apply, hij]
  have hscalar : A = (hA.eigenvalues 0 : ℂ) • (1 : Operator (Fin 3)) := by
    calc
      A = Unitary.conjStarAlgAut ℂ (Operator (Fin 3)) hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) := hA.spectral_theorem
      _ = _ := by rw [hdiag, map_smul, map_one]
  have hentry : A 0 1 = 0 := by
    simpa [Matrix.smul_apply, Matrix.one_apply] using
      congrArg (fun X : Operator (Fin 3) => X 0 1) hscalar
  change stationarySpatialQuadratic stationaryFullParent 1 0 1 = 0 at hentry
  rw [stationaryFullSpatialQuadratic_exact 1 (by decide)] at hentry
  have hre := congrArg Complex.re hentry
  norm_num [stationarySpatialRestriction, stationaryFullProjectedLeftExpected,
    stationaryFullProjectedRightExpected, Matrix.add_apply, Matrix.smul_apply,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre

theorem stationaryFullSpatialQuadratic_eigenvalues_pos (g : Fin 3) :
    0 < (stationarySpatialQuadratic_posSemidef stationaryFullParent 1).isHermitian.eigenvalues g := by
  let hA := stationarySpatialQuadratic_posSemidef stationaryFullParent 1
  change 0 < hA.isHermitian.eigenvalues g
  have hdet : (stationarySpatialQuadratic stationaryFullParent 1).det ≠ 0 := by
    rw [stationaryFullSpatialQuadratic_exact 1 (by decide)]
    intro hzero
    have hre := congrArg Complex.re hzero
    norm_num [Matrix.det_fin_three, stationarySpatialRestriction,
      stationaryFullProjectedLeftExpected, stationaryFullProjectedRightExpected,
      Matrix.add_apply, Matrix.smul_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.div_re,
      Complex.div_im, Complex.normSq_apply] at hre
  by_contra! hnonpos
  have hzero : hA.isHermitian.eigenvalues g = 0 :=
    le_antisymm hnonpos (hA.eigenvalues_nonneg g)
  apply hdet
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_eq_zero (Finset.mem_univ g) (by simp [hzero])

/-- The type-conditioned Pauli carrier for a scalar Fourier observable at the
depth-zero event, using the actual stationary spectral projector and the
trace-one scalar density on the three-dimensional carrier. -/
def stationaryFullPointPauliCarrier (b : PauliFourierAmplitude 0)
    (g : Fin 3) : Operator (Fin 2) :=
  let hA := (stationarySpatialQuadratic_posSemidef stationaryFullParent 1).isHermitian
  let a := pauliFourierCoefficient 0 (historyEventPosition 0)
  let rho : Word 0 → Operator (Fin 3) := fun _ => (1 / 3 : ℂ) • 1
  let P : Word 0 → Operator (Fin 3) := fun _ =>
    hermitianSpectralProjector hA (hA.eigenvalues g)
  ∑ alpha : Fin 4,
    typeProjectedPauliFourierExpectation 0 a b {0} rho P alpha • pauli alpha

set_option maxHeartbeats 800000 in
theorem stationaryFullPointPauliCarrier_eq (b : PauliFourierAmplitude 0) (g : Fin 3) :
    stationaryFullPointPauliCarrier b g =
      pauliEventCarrier (pauliFourierEventPosition 0 b ()) := by
  let hA := (stationarySpatialQuadratic_posSemidef stationaryFullParent 1).isHermitian
  let P := hermitianSpectralProjector hA (hA.eigenvalues g)
  let a := pauliFourierCoefficient 0 (historyEventPosition 0)
  let rho : Word 0 → Operator (Fin 3) := fun _ => (1 / 3 : ℂ) • 1
  have hmem : pauliFourierEventPosition 0 a () ∈ ({0} : Set EventPoint) := by
    dsimp only [a]
    rw [pauliFourier_reconstructs_eventMap]
    exact Set.mem_singleton_iff.mpr rfl
  have hpositive : 0 < (spectralEventTrace 0 a {0} rho (fun _ => P)).re := by
    rw [spectralEventTrace_eq_sum]
    change 0 < (∑ eta : Unit, eventIndicator {0} (pauliFourierEventPosition 0 a eta) *
      spectralWeight (rho eta) P).re
    rw [show (Finset.univ : Finset Unit) = {()} by decide, Finset.sum_singleton,
      eventIndicator_mem hmem, one_mul]
    simp only [rho, spectralWeight, Matrix.smul_mul, Matrix.trace_smul, one_mul, smul_eq_mul]
    have htrace : 0 < (Matrix.trace P).re := hermitianSpectralProjector_trace_pos hA g
    simpa [Complex.mul_re, Complex.div_re, Complex.div_im, Complex.normSq_apply] using
      mul_pos (by norm_num : (0 : ℝ) < 1 / 3) htrace
  have hweight : spectralEventTrace 0 a {0} rho (fun _ => P) ≠ 0 := by
    intro hzero
    simp [hzero] at hpositive
  change (∑ alpha : Fin 4, typeProjectedPauliFourierExpectation 0 a b {0}
      rho (fun _ => P) alpha • pauli alpha) = _
  unfold pauliEventCarrier
  refine Finset.sum_congr rfl fun alpha _ => ?_
  rw [typeProjectedPauliFourierExpectation_eq_of_singleton_fiber
    0 a b {0} rho (fun _ => P) alpha () (fun eta _ => @Subsingleton.elim Unit _ eta ()) hweight]

/-- At this event a scalar Fourier observable on the future label gives the
same Pauli carrier for every root, even though the actual roots differ. -/
theorem stationaryFullPointPauliFourier_cannot_match_levels (b : PauliFourierAmplitude 0) :
    let hA := (stationarySpatialQuadratic_posSemidef stationaryFullParent 1).isHermitian
    ¬ ∀ g : Fin 3,
      (stationaryFullPointPauliCarrier b g).det = (hA.eigenvalues g : ℂ) := by
  intro hA hmatch
  obtain ⟨g, h, hdistinct⟩ := stationaryFullSpatialQuadratic_exists_distinct_eigenvalues
  have hdet : (stationaryFullPointPauliCarrier b g).det =
      (stationaryFullPointPauliCarrier b h).det := by
    rw [stationaryFullPointPauliCarrier_eq, stationaryFullPointPauliCarrier_eq]
  have hmatch' := (hmatch g).symm.trans (hdet.trans (hmatch h))
  apply hdistinct
  exact_mod_cast hmatch'

/-! ## Spectral sectors and the rooted temporal corner -/

/-- Two different spectral levels give orthogonal sectors, with one projector
for the whole eigenspace of a repeated level. -/
theorem hermitianSpectralProjector_orthogonal [DecidableEq ι]
    {A : Operator ι} (hA : A.IsHermitian) {lambda lambda' : ℝ}
    (hne : lambda ≠ lambda') :
    hermitianSpectralProjector hA lambda * hermitianSpectralProjector hA lambda' = 0 := by
  let U : Operator ι := hA.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : diagonalSpectralProjector hA.eigenvalues lambda *
      diagonalSpectralProjector hA.eigenvalues lambda' = 0 := by
    rw [diagonalSpectralProjector, diagonalSpectralProjector,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : hA.eigenvalues i = lambda
      · simp [hi, hne]
      · simp [hi]
    · simp [Matrix.diagonal_apply_ne _ hij]
  change (U * diagonalSpectralProjector hA.eigenvalues lambda * Uᴴ) *
    (U * diagonalSpectralProjector hA.eigenvalues lambda' * Uᴴ) = 0
  calc
    _ = U * (diagonalSpectralProjector hA.eigenvalues lambda * (Uᴴ * U) *
        diagonalSpectralProjector hA.eigenvalues lambda') * Uᴴ := by
      simp only [mul_assoc]
    _ = 0 := by rw [hU, mul_one, hdiag, mul_zero, zero_mul]

/-- The off-diagonal self-adjoint representative already used in IV.3(ii)
has sign symmetry under the involution of the linking algebra. -/
theorem rectangularLinkingSample_sign_symmetry {r s : ℕ} (X : RectangularDefect r s) :
    let J : Operator (Fin r ⊕ Fin s) := Matrix.fromBlocks 1 0 0 (-1)
    let Xhat := rectangularLinkingGenerator X + (rectangularLinkingGenerator X)ᴴ
    J * Xhat = -(Xhat * J) := by
  dsimp only
  have hX : rectangularLinkingGenerator X + (rectangularLinkingGenerator X)ᴴ =
      Matrix.fromBlocks (0 : Operator (Fin r)) X Xᴴ (0 : Operator (Fin s)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [rectangularLinkingGenerator, Matrix.conjTranspose_apply]
  rw [hX, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp

/-- In the rooted Pauli basis the parent swaps `x` and `y`, with a unit
phase on the image of the `x` column. The temporal line is fixed. -/
def spatialSwapInPauli (z : unitary ℂ) : BoundaryMatrix :=
  !![1, 0, 0, 0;
     0, 0, 1, 0;
     0, (z : ℂ), 0, 0;
     0, 0, 0, 1]

private theorem spatialSwapInPauli_unitary (z : unitary ℂ) :
    IsMatrixUnitary (spatialSwapInPauli z) := by
  have hleft : star (z : ℂ) * (z : ℂ) = 1 := Unitary.coe_star_mul_self z
  have hright : (z : ℂ) * star (z : ℂ) = 1 := Unitary.coe_mul_star_self z
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [spatialSwapInPauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Matrix.one_apply]
  all_goals first | exact hleft | exact hright

def spatialSwapParent (z : unitary ℂ) : BoundaryMatrix :=
  adjointAction windowPauliFrame (spatialSwapInPauli z)

theorem spatialSwapParent_unitary (z : unitary ℂ) :
    IsMatrixUnitary (spatialSwapParent z) := by
  unfold spatialSwapParent adjointAction
  exact isMatrixUnitary_mul
    (isMatrixUnitary_mul windowPauliFrame_unitary (spatialSwapInPauli_unitary z))
    (isMatrixUnitary_adjoint windowPauliFrame_unitary)

def leftPauliInPauliBasis : Fin 4 → BoundaryMatrix :=
  ![1,
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -Complex.I; 0, 0, Complex.I, 0],
    !![0, 0, 1, 0; 0, 0, 0, Complex.I; 1, 0, 0, 0; 0, -Complex.I, 0, 0],
    !![0, 0, 0, 1; 0, 0, -Complex.I, 0; 0, Complex.I, 0, 0; 1, 0, 0, 0]]

set_option maxHeartbeats 1200000 in
theorem boundaryWindowBranch_inPauliBasis (mu : Fin 4) :
    boundaryInPauliCoordinates (boundaryWindowBranch mu) = leftPauliInPauliBasis mu := by
  rw [boundaryInPauliCoordinates_eq_half, boundaryWindowBranch_eq_explicit,
    windowPauliColumns_eq_explicit]
  ext i j
  fin_cases mu <;> fin_cases i <;> fin_cases j <;>
    norm_num [leftPauliInPauliBasis, boundaryWindowBranchExplicit, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_four, Matrix.one_apply, Matrix.smul_apply] <;>
    ring_nf

private def spatialSwapChildInPauli (z : unitary ℂ) : Fin 4 → BoundaryMatrix :=
  ![spatialSwapInPauli z,
    !![0, 0, 0, -Complex.I; 0, 1, 0, 0; 0, 0, 1, 0;
       Complex.I * (z : ℂ), 0, 0, 0],
    !![0, 0, 0, Complex.I * (z : ℂ); 0, 1, 0, 0; 0, 0, 1, 0;
       -Complex.I, 0, 0, 0],
    !![1, 0, 0, 0; 0, 0, -(z : ℂ), 0; 0, -1, 0, 0; 0, 0, 0, 1]]

set_option maxHeartbeats 1200000 in
private theorem spatialSwapParent_child (z : unitary ℂ) (mu : Fin 4) :
    stationaryPauliFourWindow (spatialSwapParent z) mu = spatialSwapChildInPauli z mu := by
  have hrep : stationaryPauliFourWindow (spatialSwapParent z) mu =
      adjointAction (boundaryInPauliCoordinates (boundaryWindowBranch mu))
        (spatialSwapInPauli z) := by
    change adjointAction windowPauliFrameᴴ
      (adjointAction (boundaryWindowBranch mu)
        (adjointAction windowPauliFrame (spatialSwapInPauli z))) = _
    rw [adjointAction_comp, adjointAction_comp]
    simp only [boundaryInPauliCoordinates, adjointAction, Matrix.conjTranspose_conjTranspose]
  rw [hrep, boundaryWindowBranch_inPauliBasis]
  ext i j
  fin_cases mu <;> fin_cases i <;> fin_cases j <;>
    norm_num [adjointAction, leftPauliInPauliBasis, spatialSwapInPauli,
      spatialSwapChildInPauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Matrix.one_apply] <;>
    ring_nf
  simp [Complex.I_sq]

set_option maxHeartbeats 1200000 in
/-- Every child has the same transported temporal corner for every phase in
the stationary family, including phases that change the plaquettes. -/
theorem spatialSwapParent_temporalCorner (z : unitary ℂ) (mu : Fin 4) :
    adjointAction (stationaryPauliFourWindow (spatialSwapParent z) mu)
      rootedTemporalProjector =
      if mu = 0 ∨ mu = 3 then rootedTemporalProjector else boundaryMatrixUnit 3 3 := by
  rw [spatialSwapParent_child]
  have hz : (z : ℂ) * star (z : ℂ) = 1 := Unitary.coe_mul_star_self z
  have htemporal : rootedTemporalProjector =
      (!![1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] : BoundaryMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rootedTemporalProjector, Matrix.diagonal]
  rw [htemporal]
  ext i j
  fin_cases mu <;> fin_cases i <;> fin_cases j <;>
    norm_num [adjointAction, spatialSwapChildInPauli, spatialSwapInPauli,
      boundaryMatrixUnit, Matrix.single_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four]
  calc
    _ = (z : ℂ) * star (z : ℂ) := by
      simp only [starRingEnd_apply]
      ring_nf
      norm_num [pow_two, Complex.I_mul_I]
    _ = 1 := hz

set_option maxHeartbeats 3500000 in
/-- The complete set of diagonal branch transitions is independent of the
phase of the stationary spatial-swap parent. This holds for every child and
every incoming branch projector. -/
theorem spatialSwapParent_branchProjection (z : unitary ℂ) (mu a : Fin 4) :
    adjointAction (stationaryPauliFourWindow (spatialSwapParent z) mu)
      (boundaryMatrixUnit a a) =
    adjointAction (stationaryPauliFourWindow (spatialSwapParent 1) mu)
      (boundaryMatrixUnit a a) := by
  have entry (W : BoundaryMatrix) (i j : Fin 4) :
      adjointAction W (boundaryMatrixUnit a a) i j = W i a * star (W j a) := by
    rw [adjointAction, boundaryMatrixUnit, Matrix.mul_apply, Finset.sum_eq_single a]
    · simp
    · intro b _ h
      rw [Matrix.mul_single_apply_of_ne 1 a a i b h W, zero_mul]
    · simp
  have hphase : (z : ℂ) * star (z : ℂ) = 1 := Unitary.coe_mul_star_self z
  rw [spatialSwapParent_child, spatialSwapParent_child]
  ext i j
  rw [entry, entry]
  fin_cases mu <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [spatialSwapChildInPauli, spatialSwapInPauli, hphase]
  all_goals simp only [starRingEnd_apply]
  all_goals
    first
    | exact hphase
    | calc
        _ = -(Complex.I ^ 2) * ((z : ℂ) * star (z : ℂ)) := by ring
        _ = 1 := by rw [Complex.I_sq, neg_neg, one_mul, hphase]

def spatialSwapPlaquetteInPauli (z : unitary ℂ) (n : Fin 6) : BoundaryMatrix :=
  if n = 2 then Matrix.diagonal ![1, star (z : ℂ) ^ 2, (z : ℂ) ^ 2, 1]
  else if n = 3 then Matrix.diagonal ![star (z : ℂ) ^ 2, 1, 1, (z : ℂ) ^ 2]
  else 1

set_option maxHeartbeats 2500000 in
theorem spatialSwapParent_plaquette (z : unitary ℂ) (n : Fin 6) :
    stationaryPauliParentPlaquette (spatialSwapParent z) n = spatialSwapPlaquetteInPauli z n := by
  let A := stationaryPauliFourWindow (spatialSwapParent z) (orientedPlaquetteEquiv n).1.1
  let B := stationaryPauliFourWindow (spatialSwapParent z) (orientedPlaquetteEquiv n).1.2
  have hchildren (mu : Fin 4) :
      IsMatrixUnitary (stationaryPauliFourWindow (spatialSwapParent z) mu) := by
    simp only [stationaryPauliFourWindow, simultaneousFrameGauge, adjointAction,
      Matrix.conjTranspose_conjTranspose]
    exact isMatrixUnitary_mul
      (isMatrixUnitary_mul (isMatrixUnitary_adjoint windowPauliFrame_unitary)
        (stationaryBoundaryFourWindow_unitary _ (spatialSwapParent_unitary z) mu))
      windowPauliFrame_unitary
  have hcancel : (B * A) * (B * A)ᴴ = 1 :=
    (isMatrixUnitary_mul (hchildren _) (hchildren _)).2
  have hz : (z : ℂ)^2 * star (z : ℂ)^2 = 1 := by
    rw [← mul_pow, show (z : ℂ) * star (z : ℂ) = 1 from Unitary.coe_mul_star_self z, one_pow]
  have hz' : star (z : ℂ)^2 * (z : ℂ)^2 = 1 := (mul_comm _ _).trans hz
  have hmul : A * B = spatialSwapPlaquetteInPauli z n * (B * A) := by
    simp only [A, B, spatialSwapParent_child]
    ext i j
    fin_cases n <;> fin_cases i <;> fin_cases j <;>
      norm_num [orientedPlaquetteEquiv, orientedPlaquetteOfFin, spatialSwapPlaquetteInPauli,
        spatialSwapChildInPauli, spatialSwapInPauli, Matrix.mul_apply, Matrix.diagonal_apply,
        Fin.sum_univ_four, Matrix.one_apply, Complex.I_mul_I, hz, hz']
    all_goals try simp only [starRingEnd_apply]
    all_goals ring_nf
    all_goals norm_num [Complex.I_sq, hz']
    all_goals exact hz'.symm
  change A * B * Aᴴ * Bᴴ = _
  calc
    _ = (A * B) * (B * A)ᴴ := by simp only [Matrix.conjTranspose_mul, mul_assoc]
    _ = _ := by rw [hmul, mul_assoc, hcancel, mul_one]

private theorem projectedOnePlaquetteLeftGram_identity (P Q : BoundaryMatrix) :
    projectedOnePlaquetteLeftGram P Q 1 = 0 := by
  simp [projectedOnePlaquetteLeftGram, onePlaquetteDifference, adjointAction]

private theorem projectedOnePlaquetteRightGram_identity (P Q : BoundaryMatrix) :
    projectedOnePlaquetteRightGram P Q 1 = 0 := by
  simp [projectedOnePlaquetteRightGram, onePlaquetteDifference, adjointAction]

set_option maxHeartbeats 3500000 in
/-- The spatial quadratic is computed from both Gram sums of all six actual
ordered plaquettes. The first level and the repeated level vary with the
relative phase even though the four temporal corners do not vary. -/
theorem spatialSwapParent_spatialQuadratic (z : unitary ℂ) :
    let q : ℂ := 2 - (z : ℂ)^2 - star (z : ℂ)^2
    let r : ℂ := 2 - (z : ℂ)^4 - star (z : ℂ)^4
    stationarySpatialQuadratic (spatialSwapParent z) 1 =
      Matrix.diagonal ![4 * q + r, 2 * q + r, 2 * q + r] := by
  dsimp only
  have hP : rootedSpatialProjector = Matrix.diagonal ![(0 : ℂ), 1, 1, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [rootedSpatialProjector, Matrix.diagonal_apply]
  have hQ : pauliCharacterPlusProjector 1 = Matrix.diagonal ![(1 : ℂ), 1, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pauliCharacterPlusProjector, pauliFourierCharacter, Matrix.diagonal_apply]
  have hz : (z : ℂ)^2 * star (z : ℂ)^2 = 1 := by
    rw [← mul_pow, show (z : ℂ) * star (z : ℂ) = 1 from Unitary.coe_mul_star_self z, one_pow]
  have hz' : star (z : ℂ)^2 * (z : ℂ)^2 = 1 := (mul_comm _ _).trans hz
  have hz4 : (z : ℂ)^4 * star (z : ℂ)^4 = 1 := by
    rw [← mul_pow, show (z : ℂ) * star (z : ℂ) = 1 from Unitary.coe_mul_star_self z, one_pow]
  rw [stationarySpatialQuadratic_eq_grams, stationaryProjectedLeftGram_eq_plaquetteSum,
    stationaryProjectedRightGram_eq_plaquetteSum]
  simp only [spatialSwapParent_plaquette, Fin.sum_univ_six, spatialSwapPlaquetteInPauli]
  norm_num [projectedOnePlaquetteLeftGram_identity, projectedOnePlaquetteRightGram_identity]
  simp_rw [projectedOnePlaquetteLeftGram_formula rootedSpatialProjector (pauliCharacterPlusProjector 1)
      _ rootedSpatialProjector_selfadjoint (pauliCharacterPlusProjector_selfadjoint 1),
    projectedOnePlaquetteRightGram_formula rootedSpatialProjector (pauliCharacterPlusProjector 1)
      _ rootedSpatialProjector_selfadjoint (pauliCharacterPlusProjector_selfadjoint 1)]
  simp only [hP, hQ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, ← Matrix.diagonal_smul, Matrix.diagonal_add, Matrix.diagonal_sub]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [stationarySpatialRestriction, Matrix.diagonal_apply, Fin.sum_univ_four,
      Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, Pi.star_apply,
      star_pow, hz, hz']
  all_goals
    simp only [starRingEnd_apply]
    first
    | linear_combination (3 : ℂ) * hz4
    | linear_combination (2 : ℂ) * hz + hz4

set_option maxHeartbeats 1200000 in
theorem spatialSwapParent_spatialRoots (z : unitary ℂ) :
    let q : ℂ := 2 - (z : ℂ)^2 - star (z : ℂ)^2
    let r : ℂ := 2 - (z : ℂ)^4 - star (z : ℂ)^4
    (stationarySpatialQuadratic (spatialSwapParent z) 1).charpoly.roots =
      {4 * q + r, 2 * q + r, 2 * q + r} := by
  intro q r
  have hquad : stationarySpatialQuadratic (spatialSwapParent z) 1 =
      Matrix.diagonal ![4 * q + r, 2 * q + r, 2 * q + r] := spatialSwapParent_spatialQuadratic z
  rw [hquad, Matrix.charpoly_diagonal, Fin.prod_univ_three]
  change ((Polynomial.X - Polynomial.C (4 * q + r)) *
    (Polynomial.X - Polynomial.C (2 * q + r)) *
    (Polynomial.X - Polynomial.C (2 * q + r))).roots = _
  have ha := Polynomial.X_sub_C_ne_zero (4 * q + r)
  have hb := Polynomial.X_sub_C_ne_zero (2 * q + r)
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero ha hb) hb),
    Polynomial.roots_mul (mul_ne_zero ha hb)]
  simp only [Polynomial.roots_X_sub_C, Multiset.singleton_add, Multiset.cons_add,
    Multiset.insert_eq_cons]

/-- In the same rooted coordinates, the temporal window can exchange Pauli
lines belonging to different eigenspaces of the spatial quadratic. -/
theorem spatialSwapParent_temporalCommutator (z : unitary ℂ) :
    matrixCommutator
      (stationarySpatialRestriction (stationaryPauliFourWindow (spatialSwapParent z) 0))
      (stationarySpatialQuadratic (spatialSwapParent z) 1) 1 0 =
        2 * (2 - (z : ℂ)^2 - star (z : ℂ)^2) * (z : ℂ) := by
  rw [spatialSwapParent_child, spatialSwapParent_spatialQuadratic]
  simp only [matrixCommutator, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.sub_apply]
  norm_num [stationarySpatialRestriction, spatialSwapChildInPauli, spatialSwapInPauli]
  ring

def imaginaryUnitPhase : unitary ℂ := by
  refine ⟨Complex.I, ?_, ?_⟩ <;>
    rw [show star Complex.I = -Complex.I by simp] <;> simp [Complex.I_mul_I]

theorem spatialSwapParent_spatialRoots_one :
    (stationarySpatialQuadratic (spatialSwapParent 1) 1).charpoly.roots = {0, 0, 0} := by
  rw [spatialSwapParent_spatialRoots]
  norm_num

theorem spatialSwapParent_spatialRoots_I :
    (stationarySpatialQuadratic (spatialSwapParent imaginaryUnitPhase) 1).charpoly.roots =
      {16, 8, 8} := by
  rw [spatialSwapParent_spatialRoots]
  have hI4 : Complex.I ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  have hnegI4 : (-Complex.I) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, neg_sq, Complex.I_sq]
    norm_num
  norm_num [imaginaryUnitPhase, show star Complex.I = -Complex.I by simp,
    Complex.I_sq, hI4, hnegI4]

/-- Four transported temporal corners, even taken together, cannot recover
the spatial defect spectrum on the stationary one-parent domain. -/
theorem no_spatialSpectrum_from_temporalCorners :
    ¬ ∃ spectrum : (Fin 4 → BoundaryMatrix) → Multiset ℂ,
      ∀ V : BoundaryMatrix, IsMatrixUnitary V →
        spectrum (fun mu => adjointAction (stationaryPauliFourWindow V mu)
          rootedTemporalProjector) = (stationarySpatialQuadratic V 1).charpoly.roots := by
  rintro ⟨spectrum, hspectrum⟩
  have hzero := hspectrum (spatialSwapParent 1) (spatialSwapParent_unitary 1)
  have hnonzero := hspectrum (spatialSwapParent imaginaryUnitPhase)
    (spatialSwapParent_unitary imaginaryUnitPhase)
  simp_rw [spatialSwapParent_temporalCorner, spatialSwapParent_spatialRoots_one] at hzero
  simp_rw [spatialSwapParent_temporalCorner, spatialSwapParent_spatialRoots_I] at hnonzero
  have hsum := congrArg Multiset.sum (hzero.symm.trans hnonzero)
  norm_num at hsum

/-- Even all four input branch projections at each of the four child windows
leave the stationary spatial spectrum undetermined. -/
theorem no_spatialSpectrum_from_branchProjections :
    ¬ ∃ spectrum : (Fin 4 → Fin 4 → BoundaryMatrix) → Multiset ℂ,
      ∀ V : BoundaryMatrix, IsMatrixUnitary V →
        spectrum (fun mu a => adjointAction (stationaryPauliFourWindow V mu)
          (boundaryMatrixUnit a a)) = (stationarySpatialQuadratic V 1).charpoly.roots := by
  rintro ⟨spectrum, hspectrum⟩
  have hzero := hspectrum (spatialSwapParent 1) (spatialSwapParent_unitary 1)
  have hnonzero := hspectrum (spatialSwapParent imaginaryUnitPhase)
    (spatialSwapParent_unitary imaginaryUnitPhase)
  simp_rw [spatialSwapParent_branchProjection imaginaryUnitPhase,
    spatialSwapParent_spatialRoots_I] at hnonzero
  rw [spatialSwapParent_spatialRoots_one] at hzero
  have hsum := congrArg Multiset.sum (hzero.symm.trans hnonzero)
  norm_num at hsum

end
end BoundaryV2















