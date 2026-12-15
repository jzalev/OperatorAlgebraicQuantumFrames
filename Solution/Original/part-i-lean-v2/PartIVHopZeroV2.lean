module
public import EnsemblePartI
public import PartIVBuresV2
public import PartIVRevisedV2
@[expose] public section

/-!
# IV.5(i)–(iii) · Hop-zero momentum and ordered comparison

The event projector is built on the record indices of the joint density
matrix. The comparison identities distinguish the reindexing of a selected
record, the action of the existing stationary window, and the additional
identification of the two independently constructed total momenta.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

theorem hopZeroIndicator_fourier_inversion
    (depth : ℕ) (a : PauliFourierAmplitude depth) (eta : Word depth) :
    (∑ s : Word depth,
      ((4 ^ depth : ℝ)⁻¹ * ∑ ξ : Word depth,
        eventIndicatorReal {0} (pauliFourierEventPosition depth a ξ) *
          pauliFourierKernel depth s ξ) * pauliFourierKernel depth s eta) =
      eventIndicatorReal {0} (pauliFourierEventPosition depth a eta) := by
  simpa only [pauliFourierEventPosition, pauliFourierCoefficient] using
    (pauliFourier_inversion depth
      (fun ξ _ => eventIndicatorReal {0} (pauliFourierEventPosition depth a ξ)) eta 0)

theorem hopZeroProjector_fourier_apply
    (depth : ℕ) (a : PauliFourierAmplitude depth) (eta ξ : Word depth) :
    pauliFourierEventProjector depth a {0} eta ξ =
      if eta = ξ then
        (((∑ s : Word depth, ((4 ^ depth : ℝ)⁻¹ * ∑ ζ : Word depth,
          eventIndicatorReal {0} (pauliFourierEventPosition depth a ζ) *
            pauliFourierKernel depth s ζ) * pauliFourierKernel depth s eta) : ℝ) : ℂ)
      else 0 := by
  rw [hopZeroIndicator_fourier_inversion, pauliFourierEventProjector, eventProjector_apply]
  simp only [eventIndicator_eq_ofReal]

section JointTrace

variable {ι : Type*} [Fintype ι]
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The full density matrix can retain off-diagonal record blocks. Evaluating
a diagonal record observable uses just its diagonal density blocks. -/
theorem trace_mul_recordBlocks (rho : Operator (ι × κ)) (X : κ → Operator ι) :
    Matrix.trace (rho * Matrix.blockDiagonal X) =
      ∑ eta, Matrix.trace
        ((Matrix.of fun i j => rho (i, eta) (j, eta)) * X eta) := by
  have hdiag (i : ι) (eta : κ) :
      (rho * Matrix.blockDiagonal X) (i, eta) (i, eta) =
        ((Matrix.of fun i j => rho (i, eta) (j, eta)) * X eta) i i := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal_apply]
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, hdiag]
  rw [Finset.sum_comm]

omit [DecidableEq κ] in
/-- The unnormalized momentum sum for all spectral blocks at the origin,
evaluated in the entire joint density matrix. -/
theorem hopZeroMomentumTrace_eq_sum
    (depth : ℕ) (a : PauliFourierAmplitude depth)
    (rho : Operator (ι × Word depth))
    (p : Word depth → κ → ℝ) (P : Word depth → κ → Operator ι) :
    Matrix.trace (rho * Matrix.blockDiagonal (fun eta =>
      pauliFourierEventProjector depth a {0} eta eta •
        ∑ c, (p eta c : ℂ) • P eta c)) =
      ∑ eta, eventIndicator {0} (pauliFourierEventPosition depth a eta) *
        ∑ c, (p eta c : ℂ) * spectralWeight
          (Matrix.of fun i j => rho (i, eta) (j, eta)) (P eta c) := by
  rw [trace_mul_recordBlocks]
  apply Finset.sum_congr rfl
  intro eta _
  simp only [pauliFourierEventProjector, eventProjector, Matrix.diagonal_apply_eq,
    Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
    smul_eq_mul, spectralWeight]

end JointTrace

/-- In the stationary sector model the block weights come from the actual
ordered-frame spectral projector. The coefficient reduces to the rest root
on each nonzero block. -/
theorem stationaryHopZeroMomentumTrace_eq_sum
    {κ : Type*} [Fintype κ] (depth : ℕ) (a : PauliFourierAmplitude depth)
    (rho : Operator (Fin 3 × Word depth))
    (V P Q : Word depth → κ → BoundaryMatrix) (level : Word depth → κ → ℝ)
    (hV : ∀ eta c, IsMatrixUnitary (V eta c))
    (hP : ∀ eta c, (P eta c)ᴴ = P eta c) (hQ : ∀ eta c, (Q eta c)ᴴ = Q eta c)
    (alpha : Fin 4) :
    let R := fun eta c => stationarySectorSpectralProjector
      (V eta c) (P eta c) (Q eta c) (level eta c)
    Matrix.trace (rho * Matrix.blockDiagonal (fun eta =>
      pauliFourierEventProjector depth a {0} eta eta • ∑ c,
        ((stationarySectorRestCoefficient (V eta c) (P eta c) (Q eta c) (level eta c) *
          oneHopBasis depth eta alpha 0 : ℝ) : ℂ) • R eta c)) =
      ∑ eta, eventIndicator {0} (pauliFourierEventPosition depth a eta) * ∑ c,
        ((Real.sqrt (level eta c) * oneHopBasis depth eta alpha 0 : ℝ) : ℂ) *
          spectralWeight (Matrix.of fun i j => rho (i, eta) (j, eta)) (R eta c) := by
  intro R
  rw [hopZeroMomentumTrace_eq_sum]
  apply Finset.sum_congr rfl
  intro eta _
  apply congrArg (fun x : ℂ => eventIndicator {0} (pauliFourierEventPosition depth a eta) * x)
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : R eta c = 0
  · simp [h, spectralWeight]
  · rw [stationarySectorRestCoefficient_eq_sqrt _ _ _ (hV eta c) (hP eta c) (hQ eta c) _ h]

section RecordComparison

/-- Pulling back a diagonal observable through the existing closed dilation
uses its blank input block. The uncompressed dilation retains all record
blocks, as in measurementDilation_block. -/
theorem measurementDilation_blank_pullback
    (f : Fin 4 → ℂ) (A : Superoperator (Fin 2)) :
    (measurementDilationᴴ * Matrix.diagonal (fun μ => f μ • A) *
        measurementDilation) 0 0 =
      ∑ μ, f μ • (pauliLine μ * A * pauliLine μ) := by
  rw [Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro μ _
  rw [Matrix.mul_diagonal]
  change ((measurementDilation μ 0)ᴴ * (f μ • A)) * measurementDilation μ 0 = _
  rw [measurementDilation_at_zero, pauliLine_selfadjoint, Matrix.mul_smul, Matrix.smul_mul]

theorem measurementDilation_blank_label
    (f : Fin 4 → ℂ) :
    (measurementDilationᴴ *
        Matrix.diagonal (fun μ => f μ • (1 : Superoperator (Fin 2))) *
        measurementDilation) 0 0 =
      ∑ μ, f μ • pauliLine μ := by
  rw [measurementDilation_blank_pullback]
  simp [pauliLine_product]

/-- A fixed observable survives resolving the Pauli labels exactly when it
commutes with the line projectors. -/
theorem pauliLineExpectation_preserves_iff (A : Superoperator (Fin 2)) :
    (∑ μ : Fin 4, pauliLine μ * A * pauliLine μ) = A ↔
      ∀ μ : Fin 4, pauliLine μ * A = A * pauliLine μ := by
  constructor
  · intro h μ
    have hl : pauliLine μ * (∑ ν : Fin 4, pauliLine ν * A * pauliLine ν) =
        pauliLine μ * A * pauliLine μ := by
      rw [Finset.mul_sum, Finset.sum_eq_single μ]
      · rw [← mul_assoc, ← mul_assoc, pauliLine_product, ite_eq_left rfl]
      · intro ν _ hν
        rw [← mul_assoc, ← mul_assoc, pauliLine_product, ite_eq_right hν.symm,
          zero_mul, zero_mul]
      · simp
    have hr : (∑ ν : Fin 4, pauliLine ν * A * pauliLine ν) * pauliLine μ =
        pauliLine μ * A * pauliLine μ := by
      rw [Finset.sum_mul, Finset.sum_eq_single μ]
      · rw [mul_assoc, pauliLine_product, ite_eq_left rfl]
      · intro ν _ hν
        rw [mul_assoc, pauliLine_product, ite_eq_right hν, mul_zero]
      · simp
    rw [h] at hl hr
    exact hl.trans hr.symm
  · intro h
    calc
      (∑ μ : Fin 4, pauliLine μ * A * pauliLine μ) =
          ∑ μ : Fin 4, A * pauliLine μ := by
        apply Finset.sum_congr rfl
        intro μ _
        rw [h μ, mul_assoc, pauliLine_product, ite_eq_left rfl]
      _ = A := by rw [← Finset.mul_sum, pauliLine_sum, mul_one]

/-- Reindexing the same compatible records intertwines their event projectors.
The incoming coordinates are the pullback of the receiving chart along f. -/
theorem eventProjector_intertwines_recordReindex
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (f : I → J) (x : J → EventPoint) (M : Set EventPoint) :
    let S : Matrix J I ℂ := Matrix.of fun j i => if j = f i then 1 else 0
    eventProjector x M * S = S * eventProjector (x ∘ f) M := by
  intro S
  ext j i
  simp only [eventProjector, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Function.comp_apply, S, Matrix.of_apply]
  by_cases h : j = f i
  · simp [h]
  · simp [h]

end RecordComparison

section MatchedComparison

variable {ι a b : Type*} [Fintype ι] [Fintype a] [Fintype b]

/-- Compression gives the two unitary identities for occupation spaces
whose images the full comparison carries onto one another. -/
theorem matchedCompression_unitary [DecidableEq ι] [DecidableEq a] [DecidableEq b]
    (R : Operator ι) (incoming : Matrix ι a ℂ) (outgoing : Matrix ι b ℂ)
    (hR : IsMatrixUnitary R) (hin : incomingᴴ * incoming = 1)
    (hout : outgoingᴴ * outgoing = 1)
    (himage : R * (incoming * incomingᴴ) * Rᴴ = outgoing * outgoingᴴ) :
    let U := outgoingᴴ * R * incoming
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 := by
  have hinverse : Rᴴ * (outgoing * outgoingᴴ) * R = incoming * incomingᴴ := by
    calc
      _ = (Rᴴ * R) * (incoming * incomingᴴ) * (Rᴴ * R) := by
        rw [← himage]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR.1, Matrix.one_mul, Matrix.mul_one]
  intro U
  dsimp only [U]
  constructor
  · calc
      _ = incomingᴴ * (Rᴴ * (outgoing * outgoingᴴ) * R) * incoming := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = (incomingᴴ * incoming) * (incomingᴴ * incoming) := by
        rw [hinverse]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hin, Matrix.one_mul]
  · calc
      _ = outgoingᴴ * (R * (incoming * incomingᴴ) * Rᴴ) * outgoing := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      _ = (outgoingᴴ * outgoing) * (outgoingᴴ * outgoing) := by
        rw [himage]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hout, Matrix.one_mul]

theorem matchedCompression_intertwines_event
    (R Q : Operator ι) (incoming : Matrix ι a ℂ) (outgoing : Matrix ι b ℂ)
    (Pminus : Operator a) (Pplus : Operator b)
    (hR : R * Q = Q * R) (hin : Q * incoming = incoming * Pminus)
    (hout : outgoingᴴ * Q = Pplus * outgoingᴴ) :
    Pplus * (outgoingᴴ * R * incoming) =
      (outgoingᴴ * R * incoming) * Pminus := by
  calc
    _ = (outgoingᴴ * Q) * R * incoming := by rw [hout]; simp only [Matrix.mul_assoc]
    _ = outgoingᴴ * (R * Q) * incoming := by rw [hR]; simp only [Matrix.mul_assoc]
    _ = outgoingᴴ * (R * (Q * incoming)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hin]; simp only [Matrix.mul_assoc]

/-- An inherited observable pulls back unchanged through the comparison
after compressing it to the same event on the two sides. -/
theorem matchedCompression_pulls_back_inherited [DecidableEq ι] [DecidableEq a]
    (R A : Operator ι) (incoming : Matrix ι a ℂ) (outgoing : Matrix ι b ℂ)
    (Pminus : Operator a) (Pplus : Operator b)
    (hR : IsMatrixUnitary R) (hin : incomingᴴ * incoming = 1)
    (himage : R * (incoming * incomingᴴ) * Rᴴ = outgoing * outgoingᴴ)
    (hA : Rᴴ * A * R = A) (hminus : Pminusᴴ = Pminus) (hplus : Pplusᴴ = Pplus)
    (hevent : Pplus * (outgoingᴴ * R * incoming) =
      (outgoingᴴ * R * incoming) * Pminus) :
    let U := outgoingᴴ * R * incoming
    Uᴴ * (Pplus * (outgoingᴴ * A * outgoing) * Pplus) * U =
      Pminus * (incomingᴴ * A * incoming) * Pminus := by
  intro U
  have hmaps : outgoing * U = R * incoming := by
    calc
      _ = (outgoing * outgoingᴴ) * R * incoming := by
        dsimp only [U]
        simp only [Matrix.mul_assoc]
      _ = R * (incoming * incomingᴴ) * (Rᴴ * R) * incoming := by
        rw [← himage]
        simp only [Matrix.mul_assoc]
      _ = R * incoming * (incomingᴴ * incoming) := by
        rw [hR.1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hin, Matrix.mul_one]
  have hmapsAdjoint : Uᴴ * outgoingᴴ = incomingᴴ * Rᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hmaps
  have heventAdjoint : Uᴴ * Pplus = Pminus * Uᴴ := by
    simpa only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hminus, hplus] using
      congrArg Matrix.conjTranspose hevent
  calc
    _ = (Uᴴ * Pplus) * outgoingᴴ * A * outgoing * (Pplus * U) := by
      simp only [Matrix.mul_assoc]
    _ = Pminus * ((Uᴴ * outgoingᴴ) * A * (outgoing * U)) * Pminus := by
      rw [heventAdjoint, (show Pplus * U = U * Pminus from hevent)]
      simp only [Matrix.mul_assoc]
    _ = Pminus * (incomingᴴ * (Rᴴ * A * R) * incoming) * Pminus := by
      rw [hmapsAdjoint, hmaps]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hA]

theorem adjointAction_occupation_product [DecidableEq ι]
    (R : Operator ι) (hR : IsMatrixUnitary R) (X : List (Operator ι)) :
    adjointAction R X.prod = (X.map (adjointAction R)).prod := by
  induction X with
  | nil => simpa [adjointAction] using hR.2
  | cons A X ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih]
    change R * (A * X.prod) * Rᴴ = (R * A * Rᴴ) * (R * X.prod * Rᴴ)
    calc
      _ = R * A * (Rᴴ * R) * X.prod * Rᴴ := by rw [hR.1, mul_one, mul_assoc R A]
      _ = _ := by simp only [mul_assoc]

end MatchedComparison

section MomentumBalance

variable {ι : Type*} [Fintype ι]

/-- The input-side difference of the independently specified observables. -/
def transportedMomentumChange (U Pminus Pplus : Operator ι) : Operator ι :=
  adjointAction Uᴴ Pplus - Pminus

theorem transportedMomentumChange_add
    (U localMinus localPlus incidentMinus incidentPlus : Operator ι) :
    transportedMomentumChange U (localMinus + incidentMinus) (localPlus + incidentPlus) =
      transportedMomentumChange U localMinus localPlus +
        transportedMomentumChange U incidentMinus incidentPlus := by
  simp only [transportedMomentumChange, adjointAction, Matrix.mul_add, Matrix.add_mul]
  abel

theorem transportedMomentumChange_triangle
    (U V A B C : Operator ι) :
    transportedMomentumChange (V * U) A C =
      transportedMomentumChange U A B +
        adjointAction Uᴴ (transportedMomentumChange V B C) := by
  simp only [transportedMomentumChange, Matrix.conjTranspose_mul, ← adjointAction_comp]
  simp only [adjointAction, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.conjTranspose_conjTranspose]
  abel

variable [DecidableEq ι]

theorem equalMomentumPullbacks_iff_relativeFixes
    (U V P : Operator ι) (hU : IsMatrixUnitary U) :
    adjointAction Uᴴ P = adjointAction Vᴴ P ↔
      adjointAction (U * Vᴴ) P = P := by
  constructor
  · intro h
    have hh := congrArg (adjointAction U) h
    rw [adjointAction_comp, adjointAction_comp, hU.2] at hh
    simpa [adjointAction] using hh.symm
  · intro h
    have hh := congrArg (adjointAction Uᴴ) h
    rw [adjointAction_comp, ← mul_assoc, hU.1, one_mul] at hh
    exact hh.symm

theorem boundaryPrefix_fixes_inheritedOperator
    {ω : Type*} [Fintype ω] [DecidableEq ω]
    (U : Operator ω) (hU : IsMatrixUnitary U) (A : Operator ι) :
    adjointAction (boundaryPrefix (ι := ι) U) (inheritedOperator A) =
      inheritedOperator (ω := ω) A := by
  rw [adjointAction, boundaryPrefix_adjoint]
  simp [boundaryPrefix, inheritedOperator, ← Matrix.mul_kronecker_mul, hU.2]

/-- The actual stationary relative fixes every observable in the inherited
algebra. Identifying total momentum with such an observable is a separate
construction. -/
theorem stationaryRelative_fixes_inheritedOperator
    (V : StationaryParentDirectionFamily) (k : ℕ) (w : Word k) (μ : Fin 4)
    (A : Operator (FrameIndex k × FrameIndex k)) :
    adjointAction (actualBoundaryRelative (stationaryRefinementFrames V) k w μ)
      (inheritedOperator A) = inheritedOperator A := by
  rw [stationaryFourWindow_actualRelative]
  exact boundaryPrefix_fixes_inheritedOperator _ (isMatrixUnitary_mul
    (isMatrixUnitary_mul (windowBranch_unitary μ) (V.unitary k w))
    (isMatrixUnitary_adjoint (windowBranch_unitary μ))) _

theorem stationaryRelative_balance_of_inherited
    (V : StationaryParentDirectionFamily) (k : ℕ) (w : Word k) (μ : Fin 4)
    (A : Operator (FrameIndex k × FrameIndex k))
    (localMinus localPlus incidentMinus incidentPlus :
      Operator ((FrameIndex k × FrameIndex k) × WindowIndex))
    (hminus : localMinus + incidentMinus = inheritedOperator A)
    (hplus : localPlus + incidentPlus = inheritedOperator A) :
    let R := actualBoundaryRelative (stationaryRefinementFrames V) k w μ
    transportedMomentumChange R localMinus localPlus +
      transportedMomentumChange R incidentMinus incidentPlus = 0 := by
  intro R
  dsimp only [R]
  rw [← transportedMomentumChange_add, hminus, hplus, transportedMomentumChange,
    stationaryFourWindow_actualRelative, boundaryPrefix_adjoint]
  have hU := isMatrixUnitary_mul
    (isMatrixUnitary_mul (windowBranch_unitary μ) (V.unitary k w))
    (isMatrixUnitary_adjoint (windowBranch_unitary μ))
  rw [boundaryPrefix_fixes_inheritedOperator _ (isMatrixUnitary_adjoint hU), sub_self]

theorem boundaryOrders_agree_on_inheritedOperator
    {ω : Type*} [Fintype ω] [DecidableEq ω] (U V : Operator ω)
    (hU : IsMatrixUnitary U) (hV : IsMatrixUnitary V) (A : Operator ι) :
    adjointAction (boundaryPrefix (ι := ι) U)ᴴ (inheritedOperator A) =
      adjointAction (boundaryPrefix (ι := ι) V)ᴴ (inheritedOperator A) := by
  rw [boundaryPrefix_adjoint, boundaryPrefix_adjoint,
    boundaryPrefix_fixes_inheritedOperator _ (isMatrixUnitary_adjoint hU),
    boundaryPrefix_fixes_inheritedOperator _ (isMatrixUnitary_adjoint hV)]

end MomentumBalance

















end
end BoundaryV2
