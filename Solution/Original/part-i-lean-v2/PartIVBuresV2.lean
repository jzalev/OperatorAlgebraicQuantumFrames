module
public import PartIVRestMassV2
@[expose] public section

/-!
# IV.3(vii) · Bures comparison of the ordered boundary frames

The comparison uses the two orders of the actual Pauli child windows of one
stationary parent. The complete frame overlap gives the full Bures angle.
Sector restriction uses the two-sided pairing of the ordered frame amplitudes.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder Kronecker

theorem plaquette_eq_orderedFrameRelative (U V : BoundaryMatrix) :
    matrixPlaquette U V = (U * V) * (V * U)ᴴ := by
  simp only [matrixPlaquette, Matrix.conjTranspose_mul, mul_assoc]

private theorem trace_rawOuter_pair (A B : BoundaryMatrix) :
    Matrix.trace (rawOuter A B) = Matrix.trace (Bᴴ * A) := by
  rw [← trace_pair B A]
  simp only [Matrix.trace, Matrix.diag, rawOuter, Matrix.vecMulVec_apply,
    dotProduct, Pi.star_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The squared Bures cosine of the two complete unitary frame lines. The
factor is the product of the two trace norms dictated by their supports. -/
theorem unitaryFrame_buresOverlap
    (A B : BoundaryMatrix) (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    Matrix.trace (operatorLineSupport A * operatorLineSupport B) =
      ((Complex.normSq (Matrix.trace (A * Bᴴ)) / 16 : ℝ) : ℂ) := by
  have hconj : Matrix.trace (Aᴴ * B) = star (Matrix.trace (Bᴴ * A)) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  simp only [operatorLineSupport, hA.1, hB.1, Matrix.trace_one, Fintype.card_fin,
    Matrix.smul_mul, Matrix.mul_smul, outer_mul, Matrix.trace_smul, trace_rawOuter_pair,
    smul_eq_mul, hconj, Matrix.trace_mul_comm Bᴴ A, Complex.ofReal_div,
    Complex.normSq_eq_conj_mul_self, Complex.ofReal_ofNat]
  push_cast
  simp only [starRingEnd_apply]
  ring

private theorem trace_unitaryFrameCorner
    (A : BoundaryMatrix) (hA : IsMatrixUnitary A) : Matrix.trace (operatorLineSupport A) = 1 := by
  have htrace : Matrix.trace (Aᴴ * A) = (4 : ℂ) := by
    rw [hA.1, Matrix.trace_one]
    norm_num
  rw [operatorLineSupport, Matrix.trace_smul, trace_rawOuter_pair, htrace]
  norm_num

/-- The Bures defect of two full frame lines, written as an operator overlap
and as half the squared Hilbert–Schmidt distance of the corners. -/
theorem unitaryFrame_buresDefect_eq_cornerDifference
    (A B : BoundaryMatrix) (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    let C := operatorLineSupport A
    let D := operatorLineSupport B
    1 - Matrix.trace (C * D) = (1 / 2 : ℂ) * Matrix.trace ((C - D) * (C - D)) := by
  intro C D
  have hC : C * C = C := operatorLineProjection_idempotent A
  have hD : D * D = D := operatorLineProjection_idempotent B
  have hCtr : Matrix.trace C = 1 := trace_unitaryFrameCorner A hA
  have hDtr : Matrix.trace D = 1 := trace_unitaryFrameCorner B hB
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
    hC, hD, hCtr, hDtr, Matrix.trace_mul_comm D C]
  ring

/-- The determinant of the finite plaquette is fixed by unitarity, even if
the two ordered boundary frames give different adjoint actions. -/
theorem unitaryPlaquette_det_eq_one
    (U V : BoundaryMatrix) (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) :
    (matrixPlaquette U V).det = 1 := by
  have hu : U.det * Uᴴ.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hU.2
  have hv : V.det * Vᴴ.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hV.2
  simp only [matrixPlaquette, Matrix.det_mul]
  calc
    _ = (U.det * Uᴴ.det) * (V.det * Vᴴ.det) := by ring
    _ = 1 := by rw [hu, hv, mul_one]

/-- One half of the full quadratic trace is 32 times the squared sine of
the Bures angle between the two ordered frames of the one-hop window. -/
theorem onePlaquetteQuadratic_trace_eq_buresAngle
    (U V : BoundaryMatrix) (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) :
    (1 / 2 : ℂ) * Matrix.trace (onePlaquetteQuadratic (matrixPlaquette U V)) =
      32 * (1 - Matrix.trace
        (operatorLineSupport (U * V) * operatorLineSupport (V * U))) := by
  rw [onePlaquetteQuadratic_formula _ (matrixPlaquette_unitary hU hV),
    unitaryFrame_buresOverlap _ _ (isMatrixUnitary_mul hU hV) (isMatrixUnitary_mul hV hU),
    ← plaquette_eq_orderedFrameRelative]
  simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
    Matrix.trace_one, Fintype.card_fin, Matrix.trace_conjTranspose, smul_eq_mul,
    Complex.ofReal_div, Complex.normSq_eq_conj_mul_self, Complex.ofReal_ofNat]
  push_cast
  simp only [starRingEnd_apply]
  ring

/-- Trace overlap of two ordered frames with the same restriction. -/
def frameTraceOverlap (R A B : BoundaryMatrix) : ℂ :=
  Matrix.trace (R * (A * Bᴴ))

theorem frameTraceOverlap_eq_pairing (S A B : BoundaryMatrix) :
    frameTraceOverlap (Sᴴ * S) A B = Matrix.trace ((S * B)ᴴ * (S * A)) := by
  rw [frameTraceOverlap, Matrix.conjTranspose_mul]
  calc
    _ = Matrix.trace ((Sᴴ * S * A) * Bᴴ) := by simp only [mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [mul_assoc]

/-- The squared difference of the two-sided frame amplitudes, written in
terms of their unscaled traces. The two overlap factors retain their relative
phase, with a common central phase cancelling out. -/
def twoSidedFrameDifferenceSq (R Q A B : BoundaryMatrix) : ℂ :=
  2 * (Matrix.trace R * Matrix.trace Q) -
    star (frameTraceOverlap Q A B) * frameTraceOverlap R A B -
    frameTraceOverlap Q A B * star (frameTraceOverlap R A B)

/-- The two frame amplitudes act on the two factors of the operator space. -/ def twoSidedFrameAmplitude (S T A : BoundaryMatrix) :
    Operator (Fin 4 × Fin 4) :=
  (S * A) ⊗ₖ ((T * A).map (starRingEnd ℂ))

private theorem trace_map_star (A : BoundaryMatrix) :
    Matrix.trace (A.map (starRingEnd ℂ)) = star (Matrix.trace A) := by
  exact (map_sum (starRingEnd ℂ) (fun i : Fin 4 => A i i) Finset.univ).symm

private theorem twoSidedFrameAmplitude_pairing (S T A B : BoundaryMatrix) :
    Matrix.trace ((twoSidedFrameAmplitude S T B)ᴴ * twoSidedFrameAmplitude S T A) =
      frameTraceOverlap (Sᴴ * S) A B * star (frameTraceOverlap (Tᴴ * T) A B) := by
  have h : ((T * B).map (starRingEnd ℂ))ᴴ = ((T * B)ᴴ).map (starRingEnd ℂ) := by
    ext i j
    rfl
  rw [twoSidedFrameAmplitude, twoSidedFrameAmplitude, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, h, ← Matrix.map_mul,
    trace_map_star, ← frameTraceOverlap_eq_pairing, ← frameTraceOverlap_eq_pairing]

private theorem frameTraceOverlap_reverse (R A B : BoundaryMatrix) (hR : Rᴴ = R) :
    frameTraceOverlap R B A = star (frameTraceOverlap R A B) := by
  rw [frameTraceOverlap, frameTraceOverlap, ← Matrix.trace_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hR, Matrix.trace_mul_comm]

/-- The trace expression is the actual squared Hilbert–Schmidt chord between
the two ordered frame amplitudes after the two indicated restrictions. -/
theorem twoSidedFrameDifferenceSq_eq_trace
    (S T A B : BoundaryMatrix) (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    twoSidedFrameDifferenceSq (Sᴴ * S) (Tᴴ * T) A B =
      Matrix.trace ((twoSidedFrameAmplitude S T A - twoSidedFrameAmplitude S T B)ᴴ *
        (twoSidedFrameAmplitude S T A - twoSidedFrameAmplitude S T B)) := by
  have hS : (Sᴴ * S)ᴴ = Sᴴ * S := by simp
  have hT : (Tᴴ * T)ᴴ = Tᴴ * T := by simp
  have htrace : star (Matrix.trace (Tᴴ * T)) = Matrix.trace (Tᴴ * T) := by
    rw [← Matrix.trace_conjTranspose, hT]
  simp only [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub,
    twoSidedFrameAmplitude_pairing, twoSidedFrameDifferenceSq]
  rw [frameTraceOverlap_reverse _ A B hS, frameTraceOverlap_reverse _ A B hT]
  simp only [star_star, frameTraceOverlap, hA.2, hB.2, mul_one, htrace]
  ring

private theorem trace_mul_adjoint_right (R W : BoundaryMatrix) (hR : Rᴴ = R) :
    Matrix.trace (R * Wᴴ) = star (Matrix.trace (R * W)) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hR, Matrix.trace_mul_comm]

private theorem trace_mul_sandwich (R P X : BoundaryMatrix) :
    Matrix.trace (R * (P * X * P)) = Matrix.trace ((P * R * P) * X) := by
  calc
    _ = Matrix.trace ((R * P * X) * P) := by simp only [mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [mul_assoc]

/-- The left quadratic is exactly the difference of the two ordered frames
measured on the left with weight `P R P` and on the right with support `Q`. -/
theorem trace_projectedLeftGram_eq_frameDifference
    (P Q R U V : BoundaryMatrix)
    (hP : Pᴴ = P) (hPP : P * P = P) (hQ : Qᴴ = Q) (hQQ : Q * Q = Q)
    (hR : Rᴴ = R) (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) :
    Matrix.trace (R * projectedOnePlaquetteLeftGram P Q (matrixPlaquette U V)) =
      twoSidedFrameDifferenceSq (P * R * P) Q (U * V) (V * U) := by
  let W := matrixPlaquette U V
  change Matrix.trace (R * projectedOnePlaquetteLeftGram P Q W) = _
  have hW : IsMatrixUnitary W := matrixPlaquette_unitary hU hV
  have hQtrace : Matrix.trace (Wᴴ * Q * Q * W) = Matrix.trace Q := by
    rw [mul_assoc Wᴴ Q Q, hQQ, Matrix.trace_mul_comm (Wᴴ * Q) W,
      ← mul_assoc, hW.2, one_mul]
  have hWp : P * W * Wᴴ * P = P := by
    rw [mul_assoc P W Wᴴ, hW.2, mul_one, hPP]
  have hbase : Matrix.trace (R * P) = Matrix.trace (P * R * P) := by
    calc
      _ = Matrix.trace (R * (P * P)) := by rw [hPP]
      _ = _ := by rw [← mul_assoc, Matrix.trace_mul_comm (R * P) P, ← mul_assoc]
  have hPRP : (P * R * P)ᴴ = P * R * P := by
    simp only [Matrix.conjTranspose_mul, hP, hR, mul_assoc]
  rw [projectedOnePlaquetteLeftGram_formula P Q W hP hQ, hQtrace, hWp,
    mul_assoc Wᴴ Q Q, hQQ, hPP, Matrix.trace_mul_comm Wᴴ Q]
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_sub, smul_eq_mul, hbase, trace_mul_sandwich,
    trace_mul_adjoint_right Q W hQ, trace_mul_adjoint_right _ W hPRP,
    twoSidedFrameDifferenceSq, frameTraceOverlap, ← plaquette_eq_orderedFrameRelative]
  ring

private theorem stationaryPauliChild_unitary (V : BoundaryMatrix)
    (hV : IsMatrixUnitary V) (mu : Fin 4) :
    IsMatrixUnitary (stationaryPauliFourWindow V mu) := by
  simp only [stationaryPauliFourWindow, simultaneousFrameGauge, adjointAction,
    Matrix.conjTranspose_conjTranspose]
  exact isMatrixUnitary_mul
    (isMatrixUnitary_mul (isMatrixUnitary_adjoint windowPauliFrame_unitary)
      (stationaryBoundaryFourWindow_unitary V hV mu)) windowPauliFrame_unitary

/-- The windows in the curvature comparison are the windows recovered from
the actual stationary frame change from grade `k` to grade `k+1`. -/
theorem recoveredPauliWindow_next
    (W : WindowUnitaryFamily) (k : ℕ) (j : Word k) (mu : Fin 4) :
    boundaryInPauliCoordinates (windowToBoundary
      (frameWindowAlignment (stationaryRefinementFrames W) (k+1) (j, mu))) =
        stationaryPauliFourWindow (windowToBoundary (W.value k j)) mu := by
  change boundaryInPauliCoordinates (windowToBoundary
    (frameWindowAlignment (stationaryRefinementFrames W) (k+1) (j, mu))) =
      boundaryInPauliCoordinates (stationaryBoundaryFourWindow (windowToBoundary (W.value k j)) mu)
  rw [stationaryRefinement_windowAlignment_succ, stationaryFourWindowDirections_value,
    stationaryBoundaryFourWindow_reindex]

/-- Extend the spatial density to the boundary by zero on the temporal line. -/
def extendSpatialDensity (rho : Operator (Fin 3)) : BoundaryMatrix :=
  fun i j => Fin.cases 0 (fun i' => Fin.cases 0 (rho i') j) i

private theorem trace_extendSpatialDensity_mul
    (rho : Operator (Fin 3)) (X : BoundaryMatrix) :
    Matrix.trace (extendSpatialDensity rho * X) =
      Matrix.trace (rho * stationarySpatialRestriction X) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Fin.sum_univ_succ]
  simp only [extendSpatialDensity, Fin.cases_zero, Fin.cases_succ,
    zero_mul, Finset.sum_const_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_succ]
  simp [stationarySpatialRestriction]

private theorem extendSpatialDensity_selfadjoint {rho : Operator (Fin 3)}
    (hrho : rho.IsHermitian) : (extendSpatialDensity rho)ᴴ = extendSpatialDensity rho := by
  ext i j
  refine Fin.cases ?_ (fun i' => ?_) i
  · refine Fin.cases ?_ (fun j' => ?_) j <;>
      simp [extendSpatialDensity, Matrix.conjTranspose_apply]
  · refine Fin.cases ?_ (fun j' => ?_) j
    · simp [extendSpatialDensity, Matrix.conjTranspose_apply]
    · have h := congrArg (fun A : Operator (Fin 3) => A i' j') hrho.eq
      simpa [extendSpatialDensity, Matrix.conjTranspose_apply] using h

/-- The weighted curvature computed only from the two orders of the four
stationary child windows. Each term uses the same left and right supports as
the sector projection of the defect samples. -/
def stationaryFrameCurvatureWeight (V : BoundaryMatrix) (s : Fin 4)
    (rho : Operator (Fin 3)) : ℂ :=
  let R := extendSpatialDensity rho
  let P := rootedSpatialProjector
  let Q := pauliCharacterPlusProjector s
  ∑ n : Fin 6,
    let U := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.1
    let W := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.2
    twoSidedFrameDifferenceSq (P * R * P) Q (U * W) (W * U) +
      twoSidedFrameDifferenceSq (Q * R * Q) P (U * W) (W * U)

theorem stationaryFrameCurvatureWeight_eq
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (s : Fin 4)
    (rho : Operator (Fin 3)) (hrho : rho.IsHermitian) :
    stationaryFrameCurvatureWeight V s rho =
      Matrix.trace (rho * stationarySpatialQuadratic V s) := by
  rw [stationarySpatialQuadratic_eq_grams, ← trace_extendSpatialDensity_mul,
    stationaryProjectedLeftGram_eq_plaquetteSum, stationaryProjectedRightGram_eq_plaquetteSum]
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum,
    ← Finset.sum_add_distrib, stationaryFrameCurvatureWeight]
  apply Finset.sum_congr rfl
  intro n _
  let U := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.1
  let W := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.2
  let P := rootedSpatialProjector
  let Q := pauliCharacterPlusProjector s
  let R := extendSpatialDensity rho
  have hP : Pᴴ = P := rootedSpatialProjector_selfadjoint
  have hPP : P * P = P := rootedSpatialProjector_idempotent
  have hQ : Qᴴ = Q := pauliCharacterPlusProjector_selfadjoint s
  have hQQ : Q * Q = Q := pauliCharacterPlusProjector_idempotent s
  have hR : Rᴴ = R := extendSpatialDensity_selfadjoint hrho
  have hU : IsMatrixUnitary U := stationaryPauliChild_unitary V hV _
  have hW : IsMatrixUnitary W := stationaryPauliChild_unitary V hV _
  change _ = Matrix.trace (R * projectedOnePlaquetteLeftGram P Q (matrixPlaquette U W)) +
    Matrix.trace (R * projectedOnePlaquetteRightGram P Q (matrixPlaquette U W))
  rw [projectedOnePlaquetteRightGram_eq_leftGram P Q _ hP hQ,
    trace_projectedLeftGram_eq_frameDifference P Q R U W hP hPP hQ hQQ hR hU hW,
    trace_projectedLeftGram_eq_frameDifference Q P R U W hQ hQQ hP hPP hR hU hW]

/-- The ordered-frame calculation gives the corresponding spectral level,
weighted by the full eigenspace, with algebraic multiplicities retained. -/
theorem stationaryFrameCurvatureWeight_spectral
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (s : Fin 4) (lambda : ℝ) :
    let hA := (stationarySpatialQuadratic_posSemidef V s).isHermitian
    let P := hermitianSpectralProjector hA lambda
    stationaryFrameCurvatureWeight V s P = (lambda : ℂ) * Matrix.trace P := by
  intro hA P
  rw [stationaryFrameCurvatureWeight_eq V hV s P (hermitianSpectralProjector_selfadjoint hA lambda)]
  have hSandwich := congrArg Matrix.trace (hermitianSpectralProjector_sandwich hA lambda)
  change Matrix.trace (P * stationarySpatialQuadratic V s * P) = _ at hSandwich
  rw [Matrix.trace_mul_comm (P * stationarySpatialQuadratic V s) P,
    ← mul_assoc, hermitianSpectralProjector_idempotent hA lambda,
    Matrix.trace_smul, smul_eq_mul] at hSandwich
  exact hSandwich

/-- The nonnegative size of the measured order difference per unit sector
weight, expressed as the coefficient of the Bures temporal Pauli line. -/
def stationaryBuresRestCoefficient (V : BoundaryMatrix) (s : Fin 4)
    (rho : Operator (Fin 3)) : ℝ :=
  Real.sqrt ((stationaryFrameCurvatureWeight V s rho / Matrix.trace rho).re)

private theorem stationaryBuresRestCoefficient_eq_sqrt
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (s : Fin 4) (lambda : ℝ)
    (hweight : Matrix.trace
      (hermitianSpectralProjector (stationarySpatialQuadratic_posSemidef V s).isHermitian lambda) ≠ 0) :
    stationaryBuresRestCoefficient V s
      (hermitianSpectralProjector (stationarySpatialQuadratic_posSemidef V s).isHermitian lambda) =
        Real.sqrt lambda := by
  have hratio := (div_eq_iff hweight).2 (stationaryFrameCurvatureWeight_spectral V hV s lambda)
  rw [stationaryBuresRestCoefficient, hratio, Complex.ofReal_re]

/-- In the rooted rest chart, the independently computed frame curvature has
Pauli determinant equal to the quadratic eigenvalue in unit-hop coordinates. -/
theorem stationaryBuresRestCarrier_det
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (s : Fin 4) (g : Fin 3) :
    let hA := (stationarySpatialQuadratic_posSemidef V s).isHermitian
    let lambda := hA.eigenvalues g
    let P := hermitianSpectralProjector hA lambda
    Matrix.det (pauliEventCarrier (fun alpha =>
        if alpha = 0 then stationaryBuresRestCoefficient V s P else 0)) = (lambda : ℂ) := by
  intro hA lambda P
  have hpos : 0 < (Matrix.trace P).re := hermitianSpectralProjector_trace_pos hA g
  have hweight : Matrix.trace P ≠ 0 := by
    intro hzero
    simp [hzero] at hpos
  have hcoeff : stationaryBuresRestCoefficient V s P = Real.sqrt lambda :=
    stationaryBuresRestCoefficient_eq_sqrt V hV s lambda hweight
  have hnonneg : 0 ≤ lambda := (stationarySpatialQuadratic_posSemidef V s).eigenvalues_nonneg g
  rw [pauliEventCarrier_det]
  norm_num [hcoeff, Real.sq_sqrt hnonneg]

/-! ## The unit-hop coefficient and its event restriction -/

/-- In the local history chart, a single event coordinate identifies the
realized branch of the fixed parent. -/
theorem oneHopEvent_injective (k : ℕ) (j : Word k) :
    Function.Injective (fun mu : Fin 4 => historyEventPosition (k+1) (j, mu)) := by
  intro mu nu h
  by_contra hne
  have hcoord := congrFun h mu
  simp [historyEventPosition_succ, Ne.symm hne] at hcoord

theorem oneHopSingletonEventProjector (k : ℕ) (j : Word k) (mu : Fin 4) :
    eventProjector (fun nu : Fin 4 => historyEventPosition (k+1) (j, nu))
      {historyEventPosition (k+1) (j, mu)} = E mu mu := by
  have hval (nu : Fin 4) : eventIndicator {historyEventPosition (k+1) (j, mu)}
      (historyEventPosition (k+1) (j, nu)) = if nu = mu then 1 else 0 := by
    by_cases h : nu = mu
    · subst nu
      simp [eventIndicator_mem (Set.mem_singleton _)]
    · have hn : historyEventPosition (k+1) (j, nu) ∉ {historyEventPosition (k+1) (j, mu)} :=
        fun hn => h (oneHopEvent_injective k j (Set.mem_singleton_iff.mp hn))
      simp [h, eventIndicator_not_mem hn]
  ext i l
  rw [eventProjector_apply, hval]
  by_cases hil : i = l
  · subst l
    by_cases hi : i = mu
    · subst i
      simp [E]
    · simp [E, hi, Ne.symm hi]
  · have hn : mu = i → mu ≠ l := fun hi hl => hil (hi.symm.trans hl)
    simpa [E, Matrix.single_apply, hil] using hn

private theorem trace_fullDensity_mul_blockDiagonal {i o : Type*}
    [Fintype i] [Fintype o] [DecidableEq o]
    (rho : Operator (i × o)) (X : o → Operator i) :
    Matrix.trace (rho * Matrix.blockDiagonal X) =
      ∑ eta, Matrix.trace (Matrix.of (fun a b => rho (a, eta) (b, eta)) * X eta) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.blockDiagonal_apply, Matrix.of_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  exact Finset.sum_comm

/-- The event trace can be evaluated in a full density with coherences across
history labels. The event effect is block diagonal in those labels. -/
theorem spectralEventTrace_eq_fullDensity {i : Type*} [Fintype i]
    (depth : ℕ) (a : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho : Operator (i × Word depth)) (X : Word depth → Operator i) :
    spectralEventTrace depth a M (fun eta => Matrix.of (fun u v => rho (u, eta) (v, eta))) X =
      Matrix.trace (rho * Matrix.blockDiagonal (fun eta =>
        pauliFourierEventProjector depth a M eta eta • X eta)) := by
  unfold spectralEventTrace
  rw [← Matrix.blockDiagonal_mul, Matrix.trace_blockDiagonal,
    trace_fullDensity_mul_blockDiagonal]

/-- The Fourier amplitudes of the Bures curvature magnitude along the temporal
column of the constructed one-hop basis. The sector selects the restriction
before the ordered frame overlap is evaluated. -/
def stationaryBuresMomentumAmplitude (depth : ℕ) (V : Word depth → BoundaryMatrix)
    (s : Fin 4) (lambda : ℝ) : PauliFourierAmplitude depth :=
  pauliFourierCoefficient depth fun eta alpha =>
    stationaryBuresRestCoefficient (V eta) s
      (hermitianSpectralProjector
        (stationarySpatialQuadratic_posSemidef (V eta) s).isHermitian lambda) *
      oneHopBasis depth eta alpha 0

theorem typeProjectedStationaryBuresMomentum_eq
    (depth : ℕ) (V : Word depth → BoundaryMatrix) (hV : ∀ eta, IsMatrixUnitary (V eta))
    (s : Fin 4) (lambda : ℝ) (a : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho : Word depth → Operator (Fin 3)) (alpha : Fin 4) :
    let P := fun eta => hermitianSpectralProjector
      (stationarySpatialQuadratic_posSemidef (V eta) s).isHermitian lambda
    spectralEventTrace depth a M rho P ≠ 0 →
    typeProjectedPauliFourierExpectation depth a
      (stationaryBuresMomentumAmplitude depth V s lambda) M rho P alpha =
        ((if alpha = 0 then Real.sqrt lambda else 0 : ℝ) : ℂ) := by
  intro P hweight
  rw [typeProjectedPauliFourierExpectation, div_eq_iff hweight]
  simp only [spectralEventTrace_eq_sum, Finset.mul_sum, pauliFourierCoordinateObservable,
    coordinateObservable, Matrix.diagonal_apply_eq, spectralWeight,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro eta _
  by_cases hleaf : Matrix.trace (rho eta * P eta) = 0
  · simp [hleaf]
  have htrace : Matrix.trace (P eta) ≠ 0 := by
    intro hzero
    have hA := (stationarySpatialQuadratic_posSemidef (V eta) s).isHermitian
    have hself : (P eta)ᴴ = P eta := hermitianSpectralProjector_selfadjoint hA lambda
    have hid : P eta * P eta = P eta := hermitianSpectralProjector_idempotent hA lambda
    have hGram : Matrix.trace ((P eta)ᴴ * P eta) = 0 := by rw [hself, hid, hzero]
    have hvanish := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hGram
    exact hleaf (by simp [hvanish])
  have hcoeff : stationaryBuresRestCoefficient (V eta) s (P eta) = Real.sqrt lambda :=
    stationaryBuresRestCoefficient_eq_sqrt (V eta) (hV eta) s lambda htrace
  simp only [stationaryBuresMomentumAmplitude, pauliFourier_inversion]
  change _ * (((stationaryBuresRestCoefficient (V eta) s (P eta) *
    oneHopBasis depth eta alpha 0 : ℝ) : ℂ) * Matrix.trace (rho eta * P eta)) = _
  rw [hcoeff, oneHopBasis_eq_one, Matrix.one_apply]
  split_ifs <;> push_cast <;> ring

private theorem spectralProjector_vanishes_below_zero
    {A : Operator (Fin 3)} (hA : A.PosSemidef) (lambda : ℝ) (hneg : lambda < 0) :
    hermitianSpectralProjector hA.isHermitian lambda = 0 := by
  have hne (g : Fin 3) : hA.isHermitian.eigenvalues g ≠ lambda := by
    exact ne_of_gt (lt_of_lt_of_le hneg (hA.eigenvalues_nonneg g))
  simp [hermitianSpectralProjector, diagonalSpectralProjector, hne]

/-- The determinant comparison after event restriction. Each leaf contributes
from the actual ordered frame change, and its weight vanishes when the sector
is absent. The chart is the canonical one-hop chart from Part III. -/
theorem stationaryBuresEventMomentum_det
    (depth : ℕ) (V : Word depth → BoundaryMatrix) (hV : ∀ eta, IsMatrixUnitary (V eta))
    (s : Fin 4) (lambda : ℝ) (a : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho : Word depth → Operator (Fin 3)) :
    let P := fun eta => hermitianSpectralProjector
      (stationarySpatialQuadratic_posSemidef (V eta) s).isHermitian lambda
    spectralEventTrace depth a M rho P ≠ 0 →
    Matrix.det (∑ alpha : Fin 4,
      typeProjectedPauliFourierExpectation depth a
        (stationaryBuresMomentumAmplitude depth V s lambda) M rho P alpha • pauli alpha) =
      (lambda : ℂ) := by
  intro P hweight
  have hnonneg : 0 ≤ lambda := by
    by_contra! hneg
    apply hweight
    have hzero (eta : Word depth) : P eta = 0 :=
      spectralProjector_vanishes_below_zero (stationarySpatialQuadratic_posSemidef (V eta) s)
        lambda hneg
    simp [spectralEventTrace_eq_sum, hzero, spectralWeight]
  have hmomentum (alpha : Fin 4) :
      typeProjectedPauliFourierExpectation depth a
        (stationaryBuresMomentumAmplitude depth V s lambda) M rho P alpha =
          ((if alpha = 0 then Real.sqrt lambda else 0 : ℝ) : ℂ) :=
    typeProjectedStationaryBuresMomentum_eq depth V hV s lambda a M rho alpha hweight
  simp only [hmomentum]
  change Matrix.det (pauliEventCarrier
    (fun alpha => if alpha = 0 then Real.sqrt lambda else 0)) = _
  rw [pauliEventCarrier_det]
  norm_num [Real.sq_sqrt hnonneg]

/-! ## A sector selected by its left and right supports -/

/-- The non-closure sample in a selected corner of the stationary boundary window. -/
def stationarySectorDefectSample (V P Q : BoundaryMatrix)
    (a : StationaryProjectedSampleIndex) : BoundaryMatrix :=
  P * onePlaquetteDifference (stationaryPauliParentPlaquette V a.1)
    (standardBoundaryMatrixUnit a.2) * Q

theorem stationarySectorDefectSample_eq_cornerProjection {L R : Type*}
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (i : L) (n : R) (V : BoundaryMatrix) (a : StationaryProjectedSampleIndex) :
    stationarySectorDefectSample V (PL.proj i) (PR.proj n) a =
      act (cornerProjection PL PR i n)
        (onePlaquetteDifference (stationaryPauliParentPlaquette V a.1)
          (standardBoundaryMatrixUnit a.2)) :=
  (cornerProjection_apply PL PR i n _).symm

theorem stationarySectorDefectSample_adjoint (V P Q : BoundaryMatrix)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (n : Fin 6) (a b : Fin 4) :
    (stationarySectorDefectSample V P Q (n, a, b))ᴴ =
      stationarySectorDefectSample V Q P (n, b, a) := by
  simp only [stationarySectorDefectSample, onePlaquetteDifference, adjointAction,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_conjTranspose, hP, hQ, standardBoundaryMatrixUnit_adjoint, mul_assoc]

/-- The positive two-sided quadratic of the selected samples on the spatial carrier. -/
def stationarySectorSpatialQuadratic (V P Q : BoundaryMatrix) : Operator (Fin 3) :=
  stationarySpatialRestriction (quadraticDefectMatrix (stationarySectorDefectSample V P Q))

theorem stationarySectorSpatialQuadratic_posSemidef (V P Q : BoundaryMatrix) :
    (stationarySectorSpatialQuadratic V P Q).PosSemidef :=
  (quadraticDefectMatrix_posSemidef (stationarySectorDefectSample V P Q)).submatrix Fin.succ

theorem stationarySectorSpatialQuadratic_marked (V : BoundaryMatrix) (s : Fin 4) :
    stationarySectorSpatialQuadratic V rootedSpatialProjector (pauliCharacterPlusProjector s) =
      stationarySpatialQuadratic V s := rfl

private theorem stationarySectorQuadratic_eq_plaquetteSum (V P Q : BoundaryMatrix) :
    quadraticDefectMatrix (stationarySectorDefectSample V P Q) =
      ∑ n : Fin 6,
        (projectedOnePlaquetteRightGram P Q (stationaryPauliParentPlaquette V n) +
          projectedOnePlaquetteLeftGram P Q (stationaryPauliParentPlaquette V n)) := by
  classical
  simp only [quadraticDefectMatrix, Fintype.sum_prod_type, Finset.sum_add_distrib,
    projectedOnePlaquetteLeftGram, projectedOnePlaquetteRightGram, stationarySectorDefectSample]

set_option maxHeartbeats 1500000 in
/-- The adjoint reverses the two sector supports and exchanges the two products
in the full quadratic. The common spatial compression therefore agrees. -/
theorem stationarySectorSpatialQuadratic_adjoint (V P Q : BoundaryMatrix)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    stationarySectorSpatialQuadratic V Q P = stationarySectorSpatialQuadratic V P Q := by
  apply congrArg stationarySpatialRestriction
  rw [stationarySectorQuadratic_eq_plaquetteSum, stationarySectorQuadratic_eq_plaquetteSum]
  apply Finset.sum_congr rfl
  intro n _
  rw [projectedOnePlaquetteRightGram_eq_leftGram Q P _ hQ hP,
    projectedOnePlaquetteRightGram_eq_leftGram P Q _ hP hQ]
  exact add_comm _ _

theorem stationarySectorSpatialQuadratic_adjoint_spectra (V P Q : BoundaryMatrix)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    (stationarySectorSpatialQuadratic V Q P).charpoly =
        (stationarySectorSpatialQuadratic V P Q).charpoly ∧
      (stationarySectorSpatialQuadratic V Q P).charpoly.roots =
        (stationarySectorSpatialQuadratic V P Q).charpoly.roots := by
  rw [stationarySectorSpatialQuadratic_adjoint V P Q hP hQ]
  exact ⟨rfl, rfl⟩

def projectedFrameDifference (P Q A B E : BoundaryMatrix) : BoundaryMatrix :=
  P * (adjointAction A E - adjointAction B E) * Q

/-- The two ordered actions on one matrix unit, followed by sector selection.
Both child windows here are obtained from the same parent direction. -/
def stationarySectorOrderedSample (V P Q : BoundaryMatrix)
    (a : StationaryProjectedSampleIndex) : BoundaryMatrix :=
  let U := stationaryPauliFourWindow V (orientedPlaquetteEquiv a.1).1.1
  let W := stationaryPauliFourWindow V (orientedPlaquetteEquiv a.1).1.2
  projectedFrameDifference P Q (U * W) (W * U) (standardBoundaryMatrixUnit a.2)

theorem stationarySectorOrderedSample_from_refinement (F : WindowUnitaryFamily)
    (k : ℕ) (j : Word k) (P Q : BoundaryMatrix) (a : StationaryProjectedSampleIndex) :
    let U := boundaryInPauliCoordinates (windowToBoundary
      (frameWindowAlignment (stationaryRefinementFrames F) (k+1)
        (j, (orientedPlaquetteEquiv a.1).1.1)))
    let W := boundaryInPauliCoordinates (windowToBoundary
      (frameWindowAlignment (stationaryRefinementFrames F) (k+1)
        (j, (orientedPlaquetteEquiv a.1).1.2)))
    stationarySectorOrderedSample (windowToBoundary (F.value k j)) P Q a =
      P * (adjointAction (U * W) (standardBoundaryMatrixUnit a.2) -
        adjointAction (W * U) (standardBoundaryMatrixUnit a.2)) * Q := by
  dsimp only
  simp only [recoveredPauliWindow_next, stationarySectorOrderedSample, projectedFrameDifference]

private def projectedFrameCrossGram (P Q A B : BoundaryMatrix) : BoundaryMatrix :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    (P * adjointAction A (standardBoundaryMatrixUnit (a, b)) * Q) *
      (P * adjointAction B (standardBoundaryMatrixUnit (a, b)) * Q)ᴴ

private theorem projectedFrameCrossGram_eq (P Q A B : BoundaryMatrix)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    projectedFrameCrossGram P Q A B =
      Matrix.trace (Aᴴ * Q * Q * B) • (P * A * Bᴴ * P) := by
  classical
  calc
    _ = P * A *
        (∑ a : Fin 4, ∑ b : Fin 4, standardBoundaryMatrixUnit (a, b) *
          (Aᴴ * Q * Q * B) * standardBoundaryMatrixUnit (b, a)) * Bᴴ * P := by
      simp only [projectedFrameCrossGram, adjointAction, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hP, hQ, standardBoundaryMatrixUnit_adjoint,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = _ := by
      rw [matrixUnit_sandwich_sum_swapped]
      change P * A * Matrix.diagonal (fun _ : Fin 4 => Matrix.trace (Aᴴ * Q * Q * B)) *
        Bᴴ * P = _
      rw [← Matrix.smul_eq_mul_diagonal]
      simp only [Matrix.smul_mul]

private theorem projectedFrameCrossGram_mul_right (P Q A B S : BoundaryMatrix)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hS : IsMatrixUnitary S) :
    projectedFrameCrossGram P Q (A * S) (B * S) = projectedFrameCrossGram P Q A B := by
  rw [projectedFrameCrossGram_eq _ _ _ _ hP hQ, projectedFrameCrossGram_eq _ _ _ _ hP hQ]
  have htrace : Matrix.trace ((A * S)ᴴ * Q * Q * (B * S)) =
      Matrix.trace (Aᴴ * Q * Q * B) := by
    calc
      _ = Matrix.trace (Sᴴ * ((Aᴴ * Q * Q * B) * S)) := by
        simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = Matrix.trace (((Aᴴ * Q * Q * B) * S) * Sᴴ) := Matrix.trace_mul_comm _ _
      _ = _ := by rw [mul_assoc _ S Sᴴ, hS.2, mul_one]
  have hprod : P * (A * S) * (B * S)ᴴ * P = P * A * Bᴴ * P := by
    calc
      _ = P * A * ((S * Sᴴ) * Bᴴ) * P := by
        simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = _ := by rw [hS.2, one_mul]
  rw [htrace, hprod]

private def projectedFrameLeftGram (P Q A B : BoundaryMatrix) : BoundaryMatrix :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    let Y := projectedFrameDifference P Q A B (standardBoundaryMatrixUnit (a, b))
    Y * Yᴴ

private def projectedFrameRightGram (P Q A B : BoundaryMatrix) : BoundaryMatrix :=
  ∑ a : Fin 4, ∑ b : Fin 4,
    let Y := projectedFrameDifference P Q A B (standardBoundaryMatrixUnit (a, b))
    Yᴴ * Y

private theorem projectedFrameLeftGram_eq_cross (P Q A B : BoundaryMatrix) :
    projectedFrameLeftGram P Q A B =
      projectedFrameCrossGram P Q A A - projectedFrameCrossGram P Q A B -
        projectedFrameCrossGram P Q B A + projectedFrameCrossGram P Q B B := by
  simp only [projectedFrameLeftGram, projectedFrameDifference, projectedFrameCrossGram,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.conjTranspose_sub,
    Finset.sum_sub_distrib]
  abel

private theorem projectedFrameLeftGram_eq_plaquette (P Q A B : BoundaryMatrix)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) (hB : IsMatrixUnitary B) :
    projectedFrameLeftGram P Q A B = projectedOnePlaquetteLeftGram P Q (A * Bᴴ) := by
  let W := A * Bᴴ
  have hWB : W * B = A := by
    dsimp only [W]
    rw [mul_assoc, hB.1, mul_one]
  have hcomp : projectedFrameLeftGram P Q (W * B) (1 * B) =
      projectedFrameLeftGram P Q W 1 := by
    simp only [projectedFrameLeftGram_eq_cross, projectedFrameCrossGram_mul_right _ _ _ _ _ hP hQ hB]
  rw [one_mul, hWB] at hcomp
  rw [hcomp]
  simp only [projectedFrameLeftGram, projectedFrameDifference, projectedOnePlaquetteLeftGram,
    onePlaquetteDifference, adjointAction, Matrix.conjTranspose_one, one_mul, mul_one, W]

private theorem projectedFrameRightGram_eq_leftGram (P Q A B : BoundaryMatrix)
    (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    projectedFrameRightGram P Q A B = projectedFrameLeftGram Q P A B := by
  classical
  rw [projectedFrameRightGram, projectedFrameLeftGram, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  simp only [projectedFrameDifference, adjointAction, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose, hP, hQ,
    standardBoundaryMatrixUnit_adjoint, mul_assoc]

set_option maxHeartbeats 2000000 in
/-- The ordered-frame samples and the plaquette samples give the same quadratic.
The two matrix-unit sums compare the same actions after a unitary change of inputs. -/
theorem stationarySectorOrderedQuadratic_eq_defect (V P Q : BoundaryMatrix)
    (hV : IsMatrixUnitary V) (hP : Pᴴ = P) (hQ : Qᴴ = Q) :
    quadraticDefectMatrix (stationarySectorOrderedSample V P Q) =
      quadraticDefectMatrix (stationarySectorDefectSample V P Q) := by
  rw [stationarySectorQuadratic_eq_plaquetteSum]
  simp only [quadraticDefectMatrix, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro n _
  let U := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.1
  let W := stationaryPauliFourWindow V (orientedPlaquetteEquiv n).1.2
  have hWU : IsMatrixUnitary (W * U) :=
    isMatrixUnitary_mul (stationaryPauliChild_unitary V hV _) (stationaryPauliChild_unitary V hV _)
  simp only [Finset.sum_add_distrib]
  change projectedFrameRightGram P Q (U * W) (W * U) +
      projectedFrameLeftGram P Q (U * W) (W * U) =
    projectedOnePlaquetteRightGram P Q (matrixPlaquette U W) +
      projectedOnePlaquetteLeftGram P Q (matrixPlaquette U W)
  rw [projectedFrameRightGram_eq_leftGram P Q _ _ hP hQ,
    projectedOnePlaquetteRightGram_eq_leftGram P Q _ hP hQ,
    projectedFrameLeftGram_eq_plaquette Q P _ _ hQ hP hWU,
    projectedFrameLeftGram_eq_plaquette P Q _ _ hP hQ hWU,
    ← plaquette_eq_orderedFrameRelative]

private theorem extendSpatialDensity_mul (A B : Operator (Fin 3)) :
    extendSpatialDensity A * extendSpatialDensity B = extendSpatialDensity (A * B) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [extendSpatialDensity, Matrix.mul_apply]
  · refine Fin.cases ?_ (fun j => ?_) j
    · rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp [extendSpatialDensity]
    · change (extendSpatialDensity A * extendSpatialDensity B) i.succ j.succ = (A * B) i j
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_apply]
      simp [extendSpatialDensity]

private theorem hilbertSchmidtNormSq_eq_trace {ι : Type*} [Fintype ι] (X : Operator ι) :
    (hilbertSchmidtNormSq X : ℂ) = Matrix.trace (Xᴴ * X) := by
  simp only [hilbertSchmidtNormSq, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

private theorem twoSidedSampleNormSq_eq_trace (R X : BoundaryMatrix) (hR : Rᴴ = R) :
    ((hilbertSchmidtNormSq (R * X) + hilbertSchmidtNormSq (X * R) : ℝ) : ℂ) =
      Matrix.trace (R * (Xᴴ * X + X * Xᴴ) * R) := by
  rw [Complex.ofReal_add, hilbertSchmidtNormSq_eq_trace, hilbertSchmidtNormSq_eq_trace,
    Matrix.trace_mul_comm (R * X)ᴴ (R * X)]
  simp only [Matrix.conjTranspose_mul, hR, Matrix.mul_add, Matrix.add_mul,
    Matrix.trace_add, mul_assoc, add_comm]

/-- The numerator of the rest momentum, computed from the ordered actions.
The spatial projector is extended by zero on the temporal line. -/
def stationarySectorOrderedNormSq (V P Q : BoundaryMatrix) (R : Operator (Fin 3)) : ℝ :=
  ∑ a,
    let Y := stationarySectorOrderedSample V P Q a
    let S := extendSpatialDensity R
    hilbertSchmidtNormSq (S * Y) + hilbertSchmidtNormSq (Y * S)

theorem stationarySectorOrderedNormSq_eq_trace (V P Q : BoundaryMatrix)
    (hV : IsMatrixUnitary V) (hP : Pᴴ = P) (hQ : Qᴴ = Q)
    (R : Operator (Fin 3)) (hR : R.IsHermitian) (hRR : R * R = R) :
    (stationarySectorOrderedNormSq V P Q R : ℂ) =
      Matrix.trace (R * stationarySectorSpatialQuadratic V P Q * R) := by
  let S := extendSpatialDensity R
  have hS : Sᴴ = S := extendSpatialDensity_selfadjoint hR
  have hSS : S * S = S := by
    dsimp only [S]
    rw [extendSpatialDensity_mul, hRR]
  let A := quadraticDefectMatrix (stationarySectorDefectSample V P Q)
  calc
    _ = Matrix.trace (S * quadraticDefectMatrix (stationarySectorOrderedSample V P Q) * S) := by
      simp only [stationarySectorOrderedNormSq, Complex.ofReal_sum, quadraticDefectMatrix,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum]
      exact Finset.sum_congr rfl fun a _ =>
        twoSidedSampleNormSq_eq_trace S (stationarySectorOrderedSample V P Q a) hS
    _ = Matrix.trace (S * A * S) := by
      rw [stationarySectorOrderedQuadratic_eq_defect V P Q hV hP hQ]
    _ = Matrix.trace (R * stationarySpatialRestriction A) := by
      rw [Matrix.trace_mul_comm (S * A) S, ← mul_assoc S S A, hSS]
      exact trace_extendSpatialDensity_mul R A
    _ = _ := by
      rw [stationarySectorSpatialQuadratic, Matrix.trace_mul_comm (R * _) R,
        ← mul_assoc R R _, hRR]

/-- A sector is present when the selected corner of the actual defect bimodule is nonzero. -/
def StationarySectorPresent (V P Q : BoundaryMatrix) : Prop :=
  ∃ X ∈ completeDefectBimodule (stationaryPauliDefect V), P * X * Q ≠ 0

/-- The full eigenspace projector of a present sector. An absent sector projects to zero. -/
def stationarySectorSpectralProjector (V P Q : BoundaryMatrix) (lambda : ℝ) : Operator (Fin 3) := by
  classical
  exact if StationarySectorPresent V P Q then
    hermitianSpectralProjector
      (stationarySectorSpatialQuadratic_posSemidef V P Q).isHermitian lambda
  else 0

theorem stationarySectorSpectralProjector_absent (V P Q : BoundaryMatrix) (lambda : ℝ)
    (h : ¬ StationarySectorPresent V P Q) :
    stationarySectorSpectralProjector V P Q lambda = 0 := by
  simp [stationarySectorSpectralProjector, h]

theorem stationarySectorSpectralProjector_trace_pos (V P Q : BoundaryMatrix) (g : Fin 3)
    (h : StationarySectorPresent V P Q) :
    let hA := (stationarySectorSpatialQuadratic_posSemidef V P Q).isHermitian
    0 < (Matrix.trace (stationarySectorSpectralProjector V P Q (hA.eigenvalues g))).re := by
  intro hA
  rw [stationarySectorSpectralProjector, ite_eq_left h]
  exact hermitianSpectralProjector_trace_pos hA g

private theorem stationarySectorSpectralProjector_properties (V P Q : BoundaryMatrix)
    (lambda : ℝ) :
    let R := stationarySectorSpectralProjector V P Q lambda
    R.IsHermitian ∧ R * R = R ∧
      R * stationarySectorSpatialQuadratic V P Q * R = (lambda : ℂ) • R := by
  classical
  dsimp only
  by_cases h : StationarySectorPresent V P Q
  · rw [stationarySectorSpectralProjector, ite_eq_left h]
    let hA := (stationarySectorSpatialQuadratic_posSemidef V P Q).isHermitian
    exact ⟨hermitianSpectralProjector_selfadjoint hA lambda,
      hermitianSpectralProjector_idempotent hA lambda, hermitianSpectralProjector_sandwich hA lambda⟩
  · simp [stationarySectorSpectralProjector_absent V P Q lambda h, Matrix.IsHermitian]

private theorem stationarySectorSpectralProjector_vanishes_below_zero
    (V P Q : BoundaryMatrix) (lambda : ℝ) (hneg : lambda < 0) :
    stationarySectorSpectralProjector V P Q lambda = 0 := by
  simp [stationarySectorSpectralProjector,
    spectralProjector_vanishes_below_zero (stationarySectorSpatialQuadratic_posSemidef V P Q)
      lambda hneg]

theorem stationarySectorOrderedNormSq_spectral (V P Q : BoundaryMatrix)
    (hV : IsMatrixUnitary V) (hP : Pᴴ = P) (hQ : Qᴴ = Q) (lambda : ℝ) :
    let R := stationarySectorSpectralProjector V P Q lambda
    (stationarySectorOrderedNormSq V P Q R : ℂ) = (lambda : ℂ) * Matrix.trace R := by
  intro R
  obtain ⟨hR, hRR, hA⟩ := stationarySectorSpectralProjector_properties V P Q lambda
  rw [stationarySectorOrderedNormSq_eq_trace V P Q hV hP hQ R hR hRR]
  have hsandwich : R * stationarySectorSpatialQuadratic V P Q * R = (lambda : ℂ) • R := hA
  rw [hsandwich, Matrix.trace_smul, smul_eq_mul]

private theorem sectorSpectralTrace_re_pos (V P Q : BoundaryMatrix) (lambda : ℝ)
    (hR : stationarySectorSpectralProjector V P Q lambda ≠ 0) :
    0 < (Matrix.trace (stationarySectorSpectralProjector V P Q lambda)).re := by
  let R := stationarySectorSpectralProjector V P Q lambda
  obtain ⟨hself, hRR, _⟩ := stationarySectorSpectralProjector_properties V P Q lambda
  have htrace : (hilbertSchmidtNormSq R : ℂ) = Matrix.trace R := by
    calc
      _ = Matrix.trace (Rᴴ * R) := hilbertSchmidtNormSq_eq_trace R
      _ = _ := congrArg Matrix.trace ((congrArg (· * R) hself.eq).trans hRR)
  change 0 < (Matrix.trace R).re
  rw [← htrace, Complex.ofReal_re]
  exact lt_of_le_of_ne (hilbertSchmidtNormSq_nonneg R)
    (Ne.symm (fun h => hR ((hilbertSchmidtNormSq_eq_zero_iff R).1 h)))

def stationarySectorRestCoefficient (V P Q : BoundaryMatrix) (lambda : ℝ) : ℝ :=
  let R := stationarySectorSpectralProjector V P Q lambda
  Real.sqrt (stationarySectorOrderedNormSq V P Q R / (Matrix.trace R).re)

theorem stationarySectorRestCoefficient_eq_sqrt (V P Q : BoundaryMatrix)
    (hV : IsMatrixUnitary V) (hP : Pᴴ = P) (hQ : Qᴴ = Q) (lambda : ℝ)
    (hR : stationarySectorSpectralProjector V P Q lambda ≠ 0) :
    stationarySectorRestCoefficient V P Q lambda = Real.sqrt lambda := by
  let R := stationarySectorSpectralProjector V P Q lambda
  have htrace : 0 < (Matrix.trace R).re := sectorSpectralTrace_re_pos V P Q lambda hR
  have hnorm := congrArg Complex.re (stationarySectorOrderedNormSq_spectral V P Q hV hP hQ lambda)
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hnorm
  change Real.sqrt (stationarySectorOrderedNormSq V P Q R / (Matrix.trace R).re) = _
  rw [hnorm, mul_div_cancel_right₀ _ htrace.ne']

/-- The ordered-frame coefficient multiplies the temporal column of the rooted
one-hop basis. Its Fourier coefficients are used by the Part III event projector. -/
def stationarySectorMomentumAmplitude (depth : ℕ) (V P Q : Word depth → BoundaryMatrix)
    (lambda : ℝ) : PauliFourierAmplitude depth :=
  pauliFourierCoefficient depth fun eta alpha =>
    stationarySectorRestCoefficient (V eta) (P eta) (Q eta) lambda *
      oneHopBasis depth eta alpha 0

set_option maxHeartbeats 1000000 in
theorem typeProjectedStationarySectorMomentum_eq
    (depth : ℕ) (V P Q : Word depth → BoundaryMatrix) (hV : ∀ eta, IsMatrixUnitary (V eta))
    (hP : ∀ eta, (P eta)ᴴ = P eta) (hQ : ∀ eta, (Q eta)ᴴ = Q eta)
    (lambda : ℝ) (a : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho : Word depth → Operator (Fin 3)) (alpha : Fin 4) :
    let R := fun eta => stationarySectorSpectralProjector (V eta) (P eta) (Q eta) lambda
    spectralEventTrace depth a M rho R ≠ 0 →
    typeProjectedPauliFourierExpectation depth a
      (stationarySectorMomentumAmplitude depth V P Q lambda) M rho R alpha =
        ((if alpha = 0 then Real.sqrt lambda else 0 : ℝ) : ℂ) := by
  intro R hweight
  rw [typeProjectedPauliFourierExpectation, div_eq_iff hweight]
  simp only [spectralEventTrace_eq_sum, Finset.mul_sum, pauliFourierCoordinateObservable,
    coordinateObservable, Matrix.diagonal_apply_eq, spectralWeight,
    Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro eta _
  by_cases hleaf : Matrix.trace (rho eta * R eta) = 0
  · simp [hleaf]
  have hR : R eta ≠ 0 := fun hz => hleaf (by simp [hz])
  have hcoeff := stationarySectorRestCoefficient_eq_sqrt (V eta) (P eta) (Q eta)
    (hV eta) (hP eta) (hQ eta) lambda hR
  simp only [stationarySectorMomentumAmplitude, pauliFourier_inversion]
  change _ * (((stationarySectorRestCoefficient (V eta) (P eta) (Q eta) lambda *
    oneHopBasis depth eta alpha 0 : ℝ) : ℂ) * Matrix.trace (rho eta * R eta)) = _
  rw [hcoeff, oneHopBasis_eq_one, Matrix.one_apply]
  split_ifs <;> push_cast <;> ring

theorem stationarySectorEventQuadratic_eq (depth : ℕ) (V P Q : Word depth → BoundaryMatrix)
    (lambda : ℝ) (a : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho : Word depth → Operator (Fin 3)) :
    let A := fun eta => stationarySectorSpatialQuadratic (V eta) (P eta) (Q eta)
    let R := fun eta => stationarySectorSpectralProjector (V eta) (P eta) (Q eta) lambda
    spectralEventTrace depth a M rho (fun eta => R eta * A eta * R eta) =
      (lambda : ℂ) * spectralEventTrace depth a M rho R := by
  intro A R
  exact spectralEventQuadratic_eq_of_sandwich depth a M rho A R lambda
    (fun eta => (stationarySectorSpectralProjector_properties (V eta) (P eta) (Q eta) lambda).2.2)

set_option maxHeartbeats 2000000 in
/-- In the rooted chart the event momentum, its Pauli determinant, and the
ratio of the two event traces come from the same selected defect sector. -/
theorem stationarySectorBuresEventComparison
    (depth : ℕ) (V P Q : Word depth → BoundaryMatrix) (hV : ∀ eta, IsMatrixUnitary (V eta))
    (hP : ∀ eta, (P eta)ᴴ = P eta) (hQ : ∀ eta, (Q eta)ᴴ = Q eta)
    (lambda : ℝ) (a : PauliFourierAmplitude depth) (M : Set EventPoint)
    (rho : Word depth → Operator (Fin 3)) :
    let A := fun eta => stationarySectorSpatialQuadratic (V eta) (P eta) (Q eta)
    let R := fun eta => stationarySectorSpectralProjector (V eta) (P eta) (Q eta) lambda
    let momentum : EventPoint := fun alpha =>
      (typeProjectedPauliFourierExpectation depth a
        (stationarySectorMomentumAmplitude depth V P Q lambda) M rho R alpha).re
    let N := spectralEventTrace depth a M rho R
    let K := spectralEventTrace depth a M rho (fun eta => R eta * A eta * R eta)
    0 < N.re →
      (∀ alpha, momentum alpha = if alpha = 0 then Real.sqrt lambda else 0) ∧
      (∀ eta, ((∑ alpha : Fin 4, ∑ beta : Fin 4,
        oneHopLeafMetric depth eta alpha beta * momentum alpha * momentum beta : ℝ) : ℂ) =
          (pauliEventCarrier momentum).det) ∧
      (pauliEventCarrier momentum).det = K / N ∧ K / N = (lambda : ℂ) := by
  intro A R momentum N K hpositive
  have hweight : N ≠ 0 := by
    intro hzero
    rw [hzero, Complex.zero_re] at hpositive
    exact (lt_irrefl _ hpositive)
  have hnonneg : 0 ≤ lambda := by
    by_contra! hneg
    apply hweight
    have hzero (eta : Word depth) : R eta = 0 :=
      stationarySectorSpectralProjector_vanishes_below_zero (V eta) (P eta) (Q eta) lambda hneg
    simp [N, spectralEventTrace_eq_sum, hzero, spectralWeight]
  have hmomentum (alpha : Fin 4) :
      momentum alpha = if alpha = 0 then Real.sqrt lambda else 0 := by
    dsimp only [momentum]
    rw [typeProjectedStationarySectorMomentum_eq depth V P Q hV hP hQ lambda a M rho alpha hweight,
      Complex.ofReal_re]
  have hdet : (pauliEventCarrier momentum).det = (lambda : ℂ) := by
    have hform : momentum = fun alpha => if alpha = 0 then Real.sqrt lambda else 0 :=
      funext hmomentum
    rw [hform, pauliEventCarrier_det]
    norm_num [Real.sq_sqrt hnonneg]
  have hK : K = (lambda : ℂ) * N := stationarySectorEventQuadratic_eq depth V P Q lambda a M rho
  have hratio : K / N = (lambda : ℂ) := by
    rw [hK, mul_div_cancel_right₀ _ hweight]
  exact ⟨hmomentum, fun eta => (pauliEventCarrier_det_eq_oneHopMetric depth eta momentum).symm,
    hdet.trans hratio.symm, hratio⟩

end
end BoundaryV2






















