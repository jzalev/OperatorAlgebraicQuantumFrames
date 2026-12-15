module
public import PartIVSignatureMultiplicityV2
public import PartIVReceivingBimoduleV2
@[expose] public section

/-!
# Part IV.1(vi): observables of the two stationary orders

The forward distance of Part III and the unitary comparison of Part IV.0
give different identities. Distance gives two commuting sign observables.
The unitary comparison gives a product of two reflections via the branch
exchange. Both calculations use the same ordered records.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open scoped Matrix BigOperators Kronecker

section OrderedTransport

theorem matrixPlaquette_mul_reverseOrder (A B : BoundaryMatrix)
    (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    matrixPlaquette A B * (B * A) = A * B := by
  change (A * B * Aᴴ * Bᴴ) * (B * A) = A * B
  rw [mul_assoc, ← mul_assoc Bᴴ B, hB.1, one_mul, mul_assoc, hA.1, mul_one]

/-- The exact comparison of the two routes on the same source. -/
theorem matrixPlaquette_comp_reverseOrder
    (A B : BoundaryMatrix) (hA : IsMatrixUnitary A) (hB : IsMatrixUnitary B) :
    adjointAction A ∘ adjointAction B =
      adjointAction (matrixPlaquette A B) ∘ (adjointAction B ∘ adjointAction A) := by
  rw [adjointAction_comp_function A B, adjointAction_comp_function B A,
    adjointAction_comp_function, matrixPlaquette_mul_reverseOrder A B hA hB]

private theorem stationaryPauliWindow_unitary (V : BoundaryMatrix)
    (hV : IsMatrixUnitary V) (μ : Fin 4) : IsMatrixUnitary (stationaryPauliFourWindow V μ) := by
  change IsMatrixUnitary (adjointAction windowPauliFrameᴴ (stationaryBoundaryFourWindow V μ))
  rw [adjointAction, Matrix.conjTranspose_conjTranspose]
  exact isMatrixUnitary_mul
    (isMatrixUnitary_mul (isMatrixUnitary_adjoint windowPauliFrame_unitary)
      (stationaryBoundaryFourWindow_unitary V hV μ)) windowPauliFrame_unitary

/-- Starting from the common source whose reversed-order output is X,
the two orders agree exactly when the plaquette fixes X. -/
theorem stationaryOrderedTransport_agree_iff
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (p : Fin 6) (X : BoundaryMatrix) :
    let A := stationaryPauliFourWindow V (orientedPlaquetteEquiv p).1.1
    let B := stationaryPauliFourWindow V (orientedPlaquetteEquiv p).1.2
    let Y := adjointAction (B * A)ᴴ X
    (adjointAction A ∘ adjointAction B) Y = (adjointAction B ∘ adjointAction A) Y ↔
      Commute (stationaryPauliParentPlaquette V p) X := by
  intro A B Y
  have hA : IsMatrixUnitary A := stationaryPauliWindow_unitary V hV _
  have hB : IsMatrixUnitary B := stationaryPauliWindow_unitary V hV _
  have hW : IsMatrixUnitary (matrixPlaquette A B) :=
    isMatrixUnitary_mul
      (isMatrixUnitary_mul (isMatrixUnitary_mul hA hB) (isMatrixUnitary_adjoint hA))
      (isMatrixUnitary_adjoint hB)
  have hy : (adjointAction B ∘ adjointAction A) Y = X := by
    rw [adjointAction_comp_function]
    exact congrFun (adjointAction_adjoint_inverse (isMatrixUnitary_mul hB hA)).2 X
  rw [matrixPlaquette_comp_reverseOrder A B hA hB, Function.comp_apply, hy]
  change adjointAction (matrixPlaquette A B) X = X ↔ Commute (matrixPlaquette A B) X
  constructor
  · intro hf
    change matrixPlaquette A B * X = X * matrixPlaquette A B
    have he := congrArg (fun M : BoundaryMatrix => M * matrixPlaquette A B) hf
    simpa only [adjointAction, mul_assoc, hW.1, mul_one] using he
  · intro hc
    rw [adjointAction, hc.eq, mul_assoc, hW.2, mul_one]

/-- Commuting with a branch matrix unit fixes its column and row and
requires equality of the two corresponding diagonal entries. -/
theorem commute_branchMatrixUnit_iff (W : BoundaryMatrix) (a b : Fin 4) :
    Commute W (E a b) ↔ W a a = W b b ∧
      (∀ i, i ≠ a → W i a = 0) ∧ (∀ j, j ≠ b → W b j = 0) := by
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_, fun j hj => ?_⟩
    · simpa [E] using congrArg (fun M : BoundaryMatrix => M a b) h.eq
    · simpa [E, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi] using
        congrArg (fun M : BoundaryMatrix => M i b) h.eq
    · simpa [E, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj] using
        (congrArg (fun M : BoundaryMatrix => M a j) h.eq).symm
  · rintro ⟨hentry, hcol, hrow⟩
    change W * E a b = E a b * W
    ext i j
    by_cases hi : i = a <;> by_cases hj : j = b
    · subst i j
      simpa [E] using hentry
    · subst i
      simp [E, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, hrow j hj]
    · subst j
      simp [E, Matrix.single_mul_apply_of_ne _ _ _ _ _ hi, hcol i hi]
    · rw [E, Matrix.mul_single_apply_of_ne _ _ _ _ _ hj,
        Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]

theorem commute_branchMatrixUnit_diagonal_iff (d : Fin 4 → ℂ) (a b : Fin 4) :
    Commute (Matrix.diagonal d) (E a b) ↔ d a = d b := by
  rw [commute_branchMatrixUnit_iff]
  constructor
  · intro h
    simpa only [Matrix.diagonal_apply_eq] using h.1
  · intro h
    exact ⟨by simpa only [Matrix.diagonal_apply_eq] using h,
      fun i hi => Matrix.diagonal_apply_ne _ hi,
      fun j hj => Matrix.diagonal_apply_ne _ hj.symm⟩

theorem commute_all_branchProjectors_iff_diagonal (W : BoundaryMatrix) :
    (∀ a, Commute W (E a a)) ↔ W = Matrix.diagonal (fun a => W a a) := by
  constructor
  · intro h
    ext i j
    by_cases hij : i = j
    · subst j
      rw [Matrix.diagonal_apply_eq]
    · rw [Matrix.diagonal_apply_ne _ hij]
      exact ((commute_branchMatrixUnit_iff W j j).mp (h j)).2.1 i hij
  · intro h a
    rw [h, commute_branchMatrixUnit_diagonal_iff]

/-- On a diagonal face the equality test on an actual ordered matrix
unit gives the partition by equal plaquette eigenvalues. -/
theorem stationaryOrderedMatrixUnit_diagonal_iff
    (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (p : Fin 6) (d : Fin 4 → ℂ)
    (hW : stationaryPauliParentPlaquette V p = Matrix.diagonal d)
    (a b : Fin 4) :
    let A := stationaryPauliFourWindow V (orientedPlaquetteEquiv p).1.1
    let B := stationaryPauliFourWindow V (orientedPlaquetteEquiv p).1.2
    let Y := adjointAction (B * A)ᴴ (E a b)
    (adjointAction A ∘ adjointAction B) Y = (adjointAction B ∘ adjointAction A) Y ↔ d a = d b := by
  intro A B Y
  have h := stationaryOrderedTransport_agree_iff V hV p (E a b)
  change ((adjointAction A ∘ adjointAction B) Y = (adjointAction B ∘ adjointAction A) Y ↔
    Commute (stationaryPauliParentPlaquette V p) (E a b)) at h
  apply h.trans
  rw [hW, commute_branchMatrixUnit_diagonal_iff]

/-- At an allowed non-diagonal parent, equality of the two orders on
every matrix unit cannot be represented by equality of branch labels.
In particular, that proposed comparison would have to be reflexive. -/
theorem stationaryFullPauli_not_signatureEquality_on_all_matrixUnits :
    ¬ ∃ f : Fin 4 → Fin 2 × Fin 2, ∀ a b, f a = f b ↔
      Commute (stationaryPauliParentPlaquette stationaryFullParent 0) (E a b) := by
  rintro ⟨f, hf⟩
  let W := stationaryPauliParentPlaquette stationaryFullParent 0
  have hdiag : W = Matrix.diagonal (fun i => W i i) :=
    (commute_all_branchProjectors_iff_diagonal W).1 (fun a => (hf a a).1 rfl)
  have he : adjointAction W (E 1 0) 1 3 = (1 / 2 : ℂ) :=
    stationaryFullPlaquette_markedLeakage
  rw [hdiag, adjointAction, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul] at he
  norm_num [E, Matrix.single_apply] at he

end OrderedTransport

section OrderExchange

private theorem involutions_product_square_iff_commute {M : Type*} [Monoid M]
    (X Y : M) (hX : X * X = 1) (hY : Y * Y = 1) :
    (X * Y) * (X * Y) = 1 ↔ Commute X Y := by
  constructor
  · intro h
    change X * Y = Y * X
    calc
      X * Y = X * ((X * Y) * (X * Y)) * Y := by rw [h, mul_one]
      _ = (X * X) * (Y * X) * (Y * Y) := by simp only [mul_assoc]
      _ = Y * X := by rw [hX, hY, one_mul, mul_one]
  · intro h
    calc
      (X * Y) * (X * Y) = X * (Y * X) * Y := by simp only [mul_assoc]
      _ = (X * X) * (Y * Y) := by rw [← h.eq]; simp only [mul_assoc]
      _ = 1 := by rw [hX, hY, mul_one]

/-- The branch exchange sends one actual order into the other. Transporting
that reflection through the first order gives a second reflection. Their
ordered product is the actual implementing plaquette. -/
theorem stationaryOrderedReflections (V : BoundaryMatrix) (hV : IsMatrixUnitary V)
    (μ ν : Fin 4) :
    let K := boundaryWindowBranch (pauliProductLabel μ ν)
    let C := stationaryBoundaryFourWindow V μ * stationaryBoundaryFourWindow V ν
    let Z := adjointAction C K
    let W := stationaryPlaquetteMatrix V (μ, ν)
    (Kᴴ = K ∧ K * K = 1) ∧ (Zᴴ = Z ∧ Z * Z = 1) ∧
      Z * K = W ∧ (Commute Z K ↔ W * W = 1) := by
  intro K C Z W
  let D := stationaryBoundaryFourWindow V ν * stationaryBoundaryFourWindow V μ
  have hK : IsMatrixUnitary K := boundaryWindowBranch_unitary _
  have hKad : Kᴴ = K := boundaryWindowBranch_selfadjoint _
  have hKK : K * K = 1 := boundaryWindowBranch_square _
  have hC : IsMatrixUnitary C := isMatrixUnitary_mul
    (stationaryBoundaryFourWindow_unitary V hV μ) (stationaryBoundaryFourWindow_unitary V hV ν)
  have hswapFirst : pauliProductLabel (pauliProductLabel μ ν) μ = ν := by
    fin_cases μ <;> fin_cases ν <;> decide
  have hswapSecond : pauliProductLabel (pauliProductLabel μ ν) ν = μ := by
    fin_cases μ <;> fin_cases ν <;> decide
  have hAB : adjointAction K (stationaryBoundaryFourWindow V μ) =
      stationaryBoundaryFourWindow V ν := by
    change adjointAction (boundaryWindowBranch (pauliProductLabel μ ν))
      (stationaryBoundaryFourWindow V μ) = _
    rw [stationaryBoundaryFourWindow_pauliConjugation, hswapFirst]
  have hBA : adjointAction K (stationaryBoundaryFourWindow V ν) =
      stationaryBoundaryFourWindow V μ := by
    change adjointAction (boundaryWindowBranch (pauliProductLabel μ ν))
      (stationaryBoundaryFourWindow V ν) = _
    rw [stationaryBoundaryFourWindow_pauliConjugation, hswapSecond]
  have hD : D = K * C * K := by
    calc
      D = adjointAction K (stationaryBoundaryFourWindow V μ) *
          adjointAction K (stationaryBoundaryFourWindow V ν) := by rw [hAB, hBA]
      _ = adjointAction K C := (adjointAction_mul_of_unitary _ _ _ hK).symm
      _ = _ := by rw [adjointAction, hKad]
  have hW : W = C * Dᴴ := by
    simp only [W, C, D, stationaryPlaquetteMatrix, matrixPlaquette, Matrix.conjTranspose_mul,
      mul_assoc]
  have hZadj : Zᴴ = Z := by
    simp only [Z, adjointAction, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hKad, mul_assoc]
  have hZsq : Z * Z = 1 := by
    change adjointAction C K * adjointAction C K = 1
    rw [← adjointAction_mul_of_unitary C K K hC, hKK, adjointAction, mul_one, hC.2]
  have hprod : Z * K = W := by
    calc
      Z * K = C * (K * Cᴴ * K) := by simp only [Z, adjointAction, mul_assoc]
      _ = C * Dᴴ := by simp only [hD, Matrix.conjTranspose_mul, hKad, mul_assoc]
      _ = W := hW.symm
  refine ⟨⟨hKad, hKK⟩, ⟨hZadj, hZsq⟩, hprod, ?_⟩
  rw [← hprod]
  exact (involutions_product_square_iff_commute Z K hZsq hKK).symm

/-- An allowed parent whose genuine stationary plaquette is not an
involution, even on the barred action. -/
theorem stationaryFull_temporalX_barredPlaquette_square_ne_one :
    let W := stationaryPlaquetteMatrix stationaryFullParent (0, 1)
    barredUnitary W * barredUnitary W ≠ (1 : BoundaryDefect) := by
  intro W h
  have hW : W = Matrix.diagonal phaseParentIEigenvalue :=
    stationaryFullParent_temporalX_plaquette
  rw [barredUnitary_mul, hW, Matrix.diagonal_mul_diagonal'] at h
  have he := congrArg (fun T : BoundaryDefect => T (1, 0) (1, 0)) h
  norm_num [barredUnitary, twoSided, Matrix.kronecker_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, phaseParentIEigenvalue, Complex.I_mul_I] at he

/-- On the same example the oriented plaquette cannot be the product of two
commuting involutions, even if the equality is at the barred level. -/
theorem stationaryFull_temporalX_barredPlaquette_no_commuting_factors :
    let W := stationaryPlaquetteMatrix stationaryFullParent (0, 1)
    ¬ ∃ S T : BoundaryDefect, S * S = 1 ∧ T * T = 1 ∧ Commute S T ∧ S * T = barredUnitary W := by
  intro W h
  obtain ⟨S, T, hS, hT, hST, hprod⟩ := h
  have hsq := (involutions_product_square_iff_commute S T hS hT).mpr hST
  rw [hprod] at hsq
  exact stationaryFull_temporalX_barredPlaquette_square_ne_one hsq

end OrderExchange

section DistanceSigns

/-- Put the proved distance change for each probe branch on its Pauli line. -/
def orderedDistanceObservable (tailDepth : ℕ) (μ ν : Fin 4)
    (ζ : Word tailDepth) : BoundaryMatrix :=
  Matrix.diagonal (fun a => (forwardDistanceChange a (orderedFutureWord tailDepth μ ν ζ) : ℂ))

private def distanceProbeSign (μ a : Fin 4) : Fin 2 := if a = μ then 0 else 1

theorem orderedDistanceObservable_eq (tailDepth : ℕ) (μ ν : Fin 4) (ζ : Word tailDepth) :
    orderedDistanceObservable tailDepth μ ν ζ = 1 - (2 : ℂ) • E μ μ := by
  rw [orderedDistanceObservable]
  simp_rw [orderedFutureDistanceChange]
  ext i j
  by_cases hij : i = j
  · subst j
    rcases eq_or_ne i μ with rfl | h
    · norm_num [E]
    · norm_num [E, Matrix.one_apply, Matrix.single_apply, h, Ne.symm h]
  · simp [E, Matrix.single_apply, hij]
    intro h
    subst i
    intro he
    exact hij he

private theorem orderedDistanceObservable_asSigns
    (tailDepth : ℕ) (μ ν : Fin 4) (ζ : Word tailDepth) :
    orderedDistanceObservable tailDepth μ ν ζ =
      Matrix.diagonal (fun a => if distanceProbeSign μ a = 0 then (-1 : ℂ) else 1) := by
  rw [orderedDistanceObservable]
  congr 1
  funext a
  rw [orderedFutureDistanceChange]
  by_cases h : a = μ <;> simp [h, distanceProbeSign]

theorem orderedDistanceObservable_selfadjoint
    (tailDepth : ℕ) (μ ν : Fin 4) (ζ : Word tailDepth) :
    (orderedDistanceObservable tailDepth μ ν ζ)ᴴ = orderedDistanceObservable tailDepth μ ν ζ := by
  rw [orderedDistanceObservable_asSigns, Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  by_cases h : distanceProbeSign μ a = 0 <;> simp [h]

theorem orderedDistanceObservable_square
    (tailDepth : ℕ) (μ ν : Fin 4) (ζ : Word tailDepth) :
    orderedDistanceObservable tailDepth μ ν ζ * orderedDistanceObservable tailDepth μ ν ζ = 1 := by
  rw [orderedDistanceObservable_asSigns, Matrix.diagonal_mul_diagonal', ← Matrix.diagonal_one']
  congr 1
  funext a
  change (if distanceProbeSign μ a = 0 then (-1 : ℂ) else 1) *
    (if distanceProbeSign μ a = 0 then (-1 : ℂ) else 1) = 1
  split <;> norm_num

theorem orderedDistanceObservables_commute
    (tailDepth : ℕ) (μ ν : Fin 4) (ζ : Word tailDepth) :
    Commute (orderedDistanceObservable tailDepth μ ν ζ) (orderedDistanceObservable tailDepth ν μ ζ) := by
  change _ * _ = _ * _
  simp only [orderedDistanceObservable, Matrix.diagonal_mul_diagonal, mul_comm]

/-- Apply the joint-projector identity to the two actual distance signs. -/
def orderedDistanceResolution (tailDepth : ℕ) (μ ν : Fin 4)
    (ζ : Word tailDepth) : ProjectionResolution (Fin 2 × Fin 2) (Fin 4) :=
  jointSignatureResolution (orderedDistanceObservable tailDepth μ ν ζ)
    (orderedDistanceObservable tailDepth ν μ ζ)
    (orderedDistanceObservable_selfadjoint tailDepth μ ν ζ)
    (orderedDistanceObservable_selfadjoint tailDepth ν μ ζ)
    (orderedDistanceObservable_square tailDepth μ ν ζ)
    (orderedDistanceObservable_square tailDepth ν μ ζ)
    (orderedDistanceObservables_commute tailDepth μ ν ζ)

/-- In the order (--), (-+), (+-), (++) the four ranks are 0, 1, 1, 2
on every distinct face, independently of the unresolved tail. -/
theorem orderedDistanceResolution_rank
    (tailDepth : ℕ) (μ ν : Fin 4) (ζ : Word tailDepth) (hμν : μ ≠ ν)
    (s : Fin 2 × Fin 2) :
    ((orderedDistanceResolution tailDepth μ ν ζ).proj s).rank = s.1.val + s.2.val := by
  unfold orderedDistanceResolution
  rw [jointSignatureResolution_rank_eq_branchCount (fun a => (distanceProbeSign μ a,
    distanceProbeSign ν a)) _ _ _ _ _ _ _ (orderedDistanceObservable_asSigns _ _ _ _)
    (orderedDistanceObservable_asSigns _ _ _ _) s]
  have hc : ∀ (μ ν : Fin 4) (s : Fin 2 × Fin 2), μ ≠ ν →
      Fintype.card {a : Fin 4 // (distanceProbeSign μ a, distanceProbeSign ν a) = s} =
        s.1.val + s.2.val := by decide
  exact hc μ ν s hμν

theorem orderedDistanceResolution_no_rank_three
    (tailDepth : ℕ) (μ ν : Fin 4) (ζ : Word tailDepth) (hμν : μ ≠ ν)
    (s : Fin 2 × Fin 2) :
    ((orderedDistanceResolution tailDepth μ ν ζ).proj s).rank ≠ 3 := by
  rw [orderedDistanceResolution_rank _ _ _ _ hμν]
  have h₁ := s.1.isLt
  have h₂ := s.2.isLt
  omega

end DistanceSigns











end
end BoundaryV2
