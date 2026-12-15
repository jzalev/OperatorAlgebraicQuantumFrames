module
public import PartIVRealizedHopV2
@[expose] public section

/-!
# IV.5 · Sector momentum and generator coefficients

The temporal momentum is the spectral sum over distinct levels. A proposed
scalar coupling to an independently fixed direction has an exact
Hilbert–Schmidt coefficient and an exact proportionality test.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix BigOperators ComplexOrder Kronecker

section Coefficient

variable {ι : Type*} [Fintype ι]

private theorem trace_adjoint_mul_self_re (H : Operator ι) :
    (Matrix.trace (Hᴴ * H)).re = hilbertSchmidtNormSq H := by
  have h : (hilbertSchmidtNormSq H : ℂ) = Matrix.trace (Hᴴ * H) := by
    simp only [hilbertSchmidtNormSq, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  exact (congrArg Complex.re h).symm

/-- The coefficient a real scalar multiple of the fixed generator must have. -/
def generatorScalarCoefficient (reference actual : Operator ι) : ℝ :=
  (Matrix.trace (referenceᴴ * actual)).re / hilbertSchmidtNormSq reference

theorem generatorScalarCoefficient_smul
    (reference : Operator ι) (hne : reference ≠ 0) (g : ℝ) :
    generatorScalarCoefficient reference ((g : ℂ) • reference) = g := by
  have hnorm : hilbertSchmidtNormSq reference ≠ 0 :=
    fun hz => hne ((hilbertSchmidtNormSq_eq_zero_iff reference).mp hz)
  rw [generatorScalarCoefficient, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    trace_adjoint_mul_self_re, mul_div_cancel_right₀ _ hnorm]

theorem generatorScalarCoefficient_factor_iff
    (reference actual : Operator ι) (hne : reference ≠ 0) :
    (∃ g : ℝ, actual = (g : ℂ) • reference) ↔
      actual = (generatorScalarCoefficient reference actual : ℂ) • reference := by
  constructor
  · rintro ⟨g, rfl⟩
    rw [generatorScalarCoefficient_smul reference hne]
  · intro h
    exact ⟨_, h⟩

theorem generatorScalarCoefficient_common_iff
    {a : Type*} (reference actual : a → Operator ι) (i₀ : a)
    (hne : reference i₀ ≠ 0) :
    (∃ g : ℝ, ∀ i, actual i = (g : ℂ) • reference i) ↔
      ∀ i, actual i = (generatorScalarCoefficient (reference i₀) (actual i₀) : ℂ) •
        reference i := by
  constructor
  · rintro ⟨g, hg⟩
    rw [hg i₀, generatorScalarCoefficient_smul (reference i₀) hne]
    exact hg
  · intro h
    exact ⟨_, h⟩

private theorem trace_hermitian_eq_ofReal {A : Operator ι} (hA : A.IsHermitian) :
    Matrix.trace A = ((Matrix.trace A).re : ℂ) := by
  have hstar : star (Matrix.trace A) = Matrix.trace A := by
    rw [← Matrix.trace_conjTranspose, hA.eq]
  apply Complex.ext
  · simp
  · have him := congrArg Complex.im hstar
    simp only [Complex.star_def, Complex.conj_im] at him
    simp only [Complex.ofReal_im]
    linarith

private theorem matrixTraceMean_eq_ofReal (A : Operator ι) (hA : A.IsHermitian) :
    matrixTraceMean A = ((matrixTraceMean A).re : ℂ) := by
  unfold matrixTraceMean
  rw [trace_hermitian_eq_ofReal hA]
  simp

end Coefficient

section Central

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

/-- The fixed central pair from IV.2(v) acts on a rectangular block by its
left scalar minus its right scalar, namely r+s. -/
theorem rectangularRelativeReference_effective :
    rectangularEffectiveGenerator
      (relativeCentralGenerator (L := L) (R := R)).1.val
      (relativeCentralGenerator (L := L) (R := R)).2.val =
      ((Fintype.card L : ℂ) + (Fintype.card R : ℂ)) • (1 : Operator (L × R)) := by
  have hleft : (relativeCentralGenerator (L := L) (R := R)).1.val =
      (Fintype.card R : ℂ) • (1 : Operator L) := by
    ext i j
    simp [relativeCentralGenerator, Matrix.smul_apply, Complex.real_smul]
  have hright : (relativeCentralGenerator (L := L) (R := R)).2.val =
      -(Fintype.card L : ℂ) • (1 : Operator R) := by
    ext i j
    simp [relativeCentralGenerator, Matrix.smul_apply, Complex.real_smul]
  rw [hleft, hright]
  simp only [rectangularEffectiveGenerator, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    ← sub_smul, sub_neg_eq_add, add_comm]

/-- With the scale already fixed by IV.2(v), the central coefficient is the
difference of the mean generators divided by r+s. -/
theorem rectangularRelativeGenerator_scalar
    [Nonempty L] (HL : Operator L) (HR : Operator R)
    (hL : HL.IsHermitian) (hR : HR.IsHermitian) :
    let g := ((matrixTraceMean HL).re - (matrixTraceMean HR).re) /
      ((Fintype.card L : ℝ) + (Fintype.card R : ℝ))
    rectangularRelativeGenerator HL HR = (g : ℂ) • rectangularEffectiveGenerator
      (relativeCentralGenerator (L := L) (R := R)).1.val
      (relativeCentralGenerator (L := L) (R := R)).2.val := by
  intro g
  have hcard : (Fintype.card L : ℝ) + (Fintype.card R : ℝ) ≠ 0 := by
    have hLpos : 0 < (Fintype.card L : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := L)
    exact ne_of_gt (add_pos_of_pos_of_nonneg hLpos (Nat.cast_nonneg _))
  rw [rectangularRelativeReference_effective, smul_smul]
  have hscalar : g * ((Fintype.card L : ℝ) + (Fintype.card R : ℝ)) =
      (matrixTraceMean HL).re - (matrixTraceMean HR).re :=
    div_mul_cancel₀ _ hcard
  have hcast := congrArg (fun r : ℝ => (r : ℂ)) hscalar
  push_cast at hcast
  unfold rectangularRelativeGenerator
  rw [hcast, ← matrixTraceMean_eq_ofReal HL hL, ← matrixTraceMean_eq_ofReal HR hR]

end Central

section MomentumComparison

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- In the spectral coordinates on each side, the comparison carries the
total momentum exactly when every nonzero matrix entry joins equal levels. -/
theorem momentumPullback_iff_equalLevels
    (U : Matrix b a ℂ) (pminus : a → ℝ) (pplus : b → ℝ)
    (hin : Uᴴ * U = 1) (hout : U * Uᴴ = 1) :
    Uᴴ * Matrix.diagonal (fun i => (pplus i : ℂ)) * U =
        Matrix.diagonal (fun i => (pminus i : ℂ)) ↔
      ∀ i j, U i j ≠ 0 → pplus i = pminus j := by
  let Aminus := Matrix.diagonal (fun i => (pminus i : ℂ))
  let Aplus := Matrix.diagonal (fun i => (pplus i : ℂ))
  change Uᴴ * Aplus * U = Aminus ↔ _
  have hcomm : Uᴴ * Aplus * U = Aminus ↔ Aplus * U = U * Aminus := by
    constructor
    · intro h
      calc
        _ = (U * Uᴴ) * Aplus * U := by rw [hout, Matrix.one_mul]
        _ = U * (Uᴴ * Aplus * U) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h]
    · intro h
      calc
        _ = Uᴴ * (Aplus * U) := Matrix.mul_assoc _ _ _
        _ = (Uᴴ * U) * Aminus := by rw [h, Matrix.mul_assoc]
        _ = _ := by rw [hin, Matrix.one_mul]
  rw [hcomm]
  constructor
  · intro h i j hne
    have hij := congrArg (fun M : Matrix b a ℂ => M i j) h
    simp only [Aplus, Aminus, Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    rw [mul_comm (pplus i : ℂ) (U i j)] at hij
    exact_mod_cast mul_left_cancel₀ hne hij
  · intro h
    ext i j
    simp only [Aplus, Aminus, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hne : U i j = 0
    · simp [hne]
    · rw [h i j hne, mul_comm]

end MomentumComparison

section SpectralMomentum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem hermitianSpectralProjector_weighted_sum
    {A : Operator ι} (hA : A.IsHermitian) (f : ℝ → ℂ) :
    ∑ lambda ∈ Finset.univ.image hA.eigenvalues, f lambda • hermitianSpectralProjector hA lambda =
      adjointAction (hA.eigenvectorUnitary : Operator ι)
        (Matrix.diagonal (fun i => f (hA.eigenvalues i))) := by
  classical
  have hdiag : (∑ lambda ∈ Finset.univ.image hA.eigenvalues,
      f lambda • diagonalSpectralProjector hA.eigenvalues lambda) =
        Matrix.diagonal (fun i => f (hA.eigenvalues i)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.sum_apply, Matrix.smul_apply, diagonalSpectralProjector,
        Matrix.diagonal_apply_eq, smul_eq_mul]
      rw [Finset.sum_eq_single (hA.eigenvalues i)]
      · simp
      · intro lambda _ hne
        simp [Ne.symm hne]
      · intro hn
        exact (hn (Finset.mem_image_of_mem _ (Finset.mem_univ i))).elim
    · simp [diagonalSpectralProjector, hij]
  let U : Operator ι := hA.eigenvectorUnitary
  calc
    _ = ∑ lambda ∈ Finset.univ.image hA.eigenvalues,
        U * (f lambda • diagonalSpectralProjector hA.eigenvalues lambda) * Uᴴ := by
      apply Finset.sum_congr rfl
      intro lambda _
      simp only [hermitianSpectralProjector, U, Matrix.mul_smul, Matrix.smul_mul]
    _ = _ := by rw [adjointAction, ← Matrix.sum_mul, ← Matrix.mul_sum, hdiag]

def spectralRestMomentum (A : Operator ι) (hA : A.PosSemidef) : Operator ι :=
  adjointAction (hA.isHermitian.eigenvectorUnitary : Operator ι)
    (Matrix.diagonal fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ))

theorem spectralRestMomentum_eq_sum (A : Operator ι) (hA : A.PosSemidef) :
    spectralRestMomentum A hA =
      ∑ lambda ∈ Finset.univ.image hA.isHermitian.eigenvalues,
        (Real.sqrt lambda : ℂ) • hermitianSpectralProjector hA.isHermitian lambda := by
  classical
  exact (hermitianSpectralProjector_weighted_sum hA.isHermitian
    (fun lambda => (Real.sqrt lambda : ℂ))).symm

theorem spectralRestMomentum_sq (A : Operator ι) (hA : A.PosSemidef) :
    spectralRestMomentum A hA * spectralRestMomentum A hA = A := by
  let U : Operator ι := hA.isHermitian.eigenvectorUnitary
  have hU : IsMatrixUnitary U :=
    ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩
  let D := Matrix.diagonal (fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ))
  change adjointAction U D * adjointAction U D = A
  have hmul : adjointAction U D * adjointAction U D = adjointAction U (D * D) := by
    unfold adjointAction
    calc
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [mul_assoc]
      _ = _ := by rw [hU.1, mul_one, mul_assoc U D D]
  rw [hmul]
  have hD : D * D = Matrix.diagonal (RCLike.ofReal ∘ hA.isHermitian.eigenvalues) := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) *
      (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ) = (hA.isHermitian.eigenvalues i : ℂ)
    exact_mod_cast Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  rw [hD]
  exact hA.isHermitian.spectral_theorem.symm

theorem spectralRestMomentum_selfadjoint (A : Operator ι) (hA : A.PosSemidef) :
    (spectralRestMomentum A hA).IsHermitian := by
  change (spectralRestMomentum A hA)ᴴ = spectralRestMomentum A hA
  have hstar : star (fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ)) =
      fun g => (Real.sqrt (hA.isHermitian.eigenvalues g) : ℂ) := by
    funext g
    simp
  simp only [spectralRestMomentum, adjointAction, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    hstar, Matrix.mul_assoc]

/-- A noncommuting fixed-observable direction has an actual positive density
of trace one which detects the signed response. -/
theorem fixedMomentumResponse_exists_density_iff
    (P H : Operator ι) (hP : P.IsHermitian) (hH : H.IsHermitian) :
    (∃ rho : Operator ι, rho.PosSemidef ∧ Matrix.trace rho = 1 ∧
      fixedMomentumResponse rho P H ≠ 0) ↔ ¬ Commute P H := by
  constructor
  · rintro ⟨rho, _, _, hresponse⟩ hcomm
    apply hresponse
    change Matrix.trace (rho * symmetryMomentumVelocity P H) = 0
    simp [symmetryMomentumVelocity, hcomm.eq]
  · intro hcomm
    let Z := symmetryMomentumVelocity P H
    have hZ : Z.IsHermitian := symmetryMomentumVelocity_hermitian hP hH
    have hNZ : Z ≠ 0 := by
      intro hzero
      apply hcomm
      have hz : Complex.I • (P * H - H * P) = 0 := hzero
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)
    have heig : ∃ i, hZ.eigenvalues i ≠ 0 := by
      by_contra! hall
      apply hNZ
      have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hZ.eigenvalues) = (0 : Operator ι) := by
        ext i j
        simp [Matrix.diagonal_apply, Function.comp_apply, hall]
      rw [hZ.spectral_theorem, hdiag, map_zero]
    obtain ⟨i, hlambda⟩ := heig
    let Q := hermitianSpectralProjector hZ (hZ.eigenvalues i)
    have hQ : Q.IsHermitian := hermitianSpectralProjector_selfadjoint _ _
    have hQQ : Q * Q = Q := hermitianSpectralProjector_idempotent _ _
    have hpos : Q.PosSemidef := by
      simpa only [hQ.eq, hQQ] using Matrix.posSemidef_conjTranspose_mul_self Q
    have htrace : 0 < (Matrix.trace Q).re := hermitianSpectralProjector_trace_pos hZ i
    have htReal : Matrix.trace Q = ((Matrix.trace Q).re : ℂ) :=
      trace_hermitian_eq_ofReal hQ
    have htNe : Matrix.trace Q ≠ 0 := by
      rw [htReal]
      exact_mod_cast htrace.ne'
    let rho := (((Matrix.trace Q).re)⁻¹ : ℝ) • Q
    have hpsd : rho.PosSemidef := hpos.smul (inv_nonneg.mpr htrace.le)
    have hnorm : Matrix.trace rho = 1 := by
      rw [show rho = _ • Q from rfl, Matrix.trace_smul, Complex.real_smul, htReal]
      exact_mod_cast inv_mul_cancel₀ htrace.ne'
    refine ⟨rho, hpsd, hnorm, ?_⟩
    have hpair : Matrix.trace (Q * Z) = (hZ.eigenvalues i : ℂ) * Matrix.trace Q := by
      calc
        _ = Matrix.trace (Q * Z * Q) := by rw [Matrix.trace_mul_cycle, hQQ]
        _ = _ := by
          rw [hermitianSpectralProjector_sandwich hZ (hZ.eigenvalues i),
            Matrix.trace_smul, smul_eq_mul]
    change Matrix.trace (rho * Z) ≠ 0
    rw [show rho = _ • Q from rfl, Matrix.smul_mul, Matrix.trace_smul, hpair,
      Complex.real_smul]
    exact mul_ne_zero (by exact_mod_cast inv_ne_zero htrace.ne')
      (mul_ne_zero (by exact_mod_cast hlambda) htNe)

end SpectralMomentum

section ActualSector

/-- In the rooted chart the temporal component is the rest spectral sum,
with the absent sector contributing zero. -/
def stationarySectorRestMomentum (V P Q : BoundaryMatrix) : Operator (Fin 3) := by
  classical
  exact if StationarySectorPresent V P Q then
    spectralRestMomentum _ (stationarySectorSpatialQuadratic_posSemidef V P Q)
  else 0

theorem stationarySectorRestMomentum_eq_sum (V P Q : BoundaryMatrix) :
    let hA := (stationarySectorSpatialQuadratic_posSemidef V P Q).isHermitian
    stationarySectorRestMomentum V P Q =
      ∑ lambda ∈ Finset.univ.image hA.eigenvalues,
        (Real.sqrt lambda : ℂ) • stationarySectorSpectralProjector V P Q lambda := by
  intro hA
  classical
  by_cases h : StationarySectorPresent V P Q
  · simpa only [stationarySectorRestMomentum, stationarySectorSpectralProjector, ite_eq_left h]
      using spectralRestMomentum_eq_sum _ (stationarySectorSpatialQuadratic_posSemidef V P Q)
  · simp [stationarySectorRestMomentum, stationarySectorSpectralProjector, h]

theorem vacuum_stationarySectorRestMomentum (P Q : BoundaryMatrix) :
    stationarySectorRestMomentum 1 P Q = 0 := by
  have hn : ¬ StationarySectorPresent 1 P Q := by
    rintro ⟨X, hX, hne⟩
    rw [stationaryPauliDefect_one_bimodule, Submodule.mem_bot] at hX
    simp [hX] at hne
  simp [stationarySectorRestMomentum, hn]

private theorem stationaryFullMarked_present :
    StationarySectorPresent stationaryFullParent
      rootedSpatialProjector (pauliCharacterPlusProjector 1) := by
  refine ⟨boundaryMatrixUnit 1 0, ?_, ?_⟩
  · rw [stationaryPauliDefect_complete_eq_top _ stationaryFullParent_completeDefectBimodule_eq_top]
    exact Submodule.mem_top
  · intro hz
    have h := congrArg (fun M : BoundaryMatrix => M 1 0) hz
    norm_num [rootedSpatialProjector, pauliCharacterPlusProjector,
      pauliFourierCharacter, boundaryMatrixUnit, Matrix.diagonal_mul,
      Matrix.mul_diagonal, Matrix.single_apply] at h

theorem stationaryFullMarked_temporalMomentum_trace_pos :
    0 < (Matrix.trace (stationarySectorRestMomentum stationaryFullParent
      rootedSpatialProjector (pauliCharacterPlusProjector 1))).re := by
  rw [stationarySectorRestMomentum, ite_eq_left stationaryFullMarked_present]
  let hA := stationarySectorSpatialQuadratic_posSemidef stationaryFullParent
    rootedSpatialProjector (pauliCharacterPlusProjector 1)
  change 0 < (Matrix.trace (adjointAction
    (hA.isHermitian.eigenvectorUnitary : Operator (Fin 3))
    (Matrix.diagonal fun i => (Real.sqrt (hA.isHermitian.eigenvalues i) : ℂ)))).re
  rw [trace_adjointAction (Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary),
    Matrix.trace_diagonal]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  apply Finset.sum_pos
  · intro g _
    exact Real.sqrt_pos.mpr (stationaryFullSpatialQuadratic_eigenvalues_pos g)
  · exact Finset.univ_nonempty

/-- On the actual marked sector a Hermitian spatial direction detects a
nonzero fixed-observable response. The density is positive and has trace one. -/
theorem stationaryFullMarked_nonzero_fixedResponse :
    let P := stationarySectorRestMomentum stationaryFullParent
      rootedSpatialProjector (pauliCharacterPlusProjector 1)
    let H : Operator (Fin 3) := Matrix.diagonal ![1, 0, 0]
    ∃ rho : Operator (Fin 3), rho.PosSemidef ∧ Matrix.trace rho = 1 ∧
      fixedMomentumResponse rho P H ≠ 0 := by
  classical
  intro P H
  let A := stationarySpatialQuadratic stationaryFullParent 1
  let hA := stationarySpatialQuadratic_posSemidef stationaryFullParent 1
  have hP : P = spectralRestMomentum A hA := by
    change (if StationarySectorPresent stationaryFullParent rootedSpatialProjector
      (pauliCharacterPlusProjector 1) then spectralRestMomentum A hA else 0) = _
    rw [ite_eq_left stationaryFullMarked_present]
  have hH : H.IsHermitian := by
    change (Matrix.diagonal (![1, 0, 0] : Fin 3 → ℂ))ᴴ = _
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H, Matrix.diagonal_apply]
  rw [hP, fixedMomentumResponse_exists_density_iff _ _
    (spectralRestMomentum_selfadjoint A hA) hH]
  intro h
  have hcomm : Commute A H := by
    rw [← spectralRestMomentum_sq A hA]
    exact h.mul_left h
  have hentry : A 0 1 = 0 := by
    have heq := congrArg (fun M : Operator (Fin 3) => M 0 1) hcomm.eq
    simpa [H, Matrix.mul_diagonal, Matrix.diagonal_mul] using heq.symm
  change stationarySpatialQuadratic stationaryFullParent 1 0 1 = 0 at hentry
  rw [stationaryFullSpatialQuadratic_exact 1 (by decide)] at hentry
  have hre := congrArg Complex.re hentry
  norm_num [stationarySpatialRestriction, stationaryFullProjectedLeftExpected,
    stationaryFullProjectedRightExpected, Matrix.add_apply, Matrix.smul_apply,
    Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.normSq_apply] at hre

/-- The direction used in the response is the spatial restriction of an
admissible Hermitian parent-window variation on branch t. -/
theorem stationaryFullMarked_nonzero_parentResponse :
    ∃ Hwin : BoundaryMatrix, Hwin.IsHermitian ∧
      let H := stationarySpatialRestriction (boundaryInPauliCoordinates
        (adjointAction (boundaryWindowBranch 0) Hwin))
      let P := stationarySectorRestMomentum stationaryFullParent
        rootedSpatialProjector (pauliCharacterPlusProjector 1)
      ∃ rho : Operator (Fin 3), rho.PosSemidef ∧ Matrix.trace rho = 1 ∧
        fixedMomentumResponse rho P H ≠ 0 := by
  let H₀ := boundaryMatrixUnit 1 1
  let Hwin := adjointAction windowPauliFrame H₀
  have h₀ : H₀ᴴ = H₀ := boundaryMatrixUnit_conjTranspose 1 1
  refine ⟨Hwin, ?_, ?_⟩
  · change Hwinᴴ = Hwin
    simp only [Hwin, adjointAction, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, h₀, mul_assoc]
  · have hroot : boundaryInPauliCoordinates
        (adjointAction (boundaryWindowBranch 0) Hwin) = H₀ := by
      rw [boundaryWindowBranch_temporal]
      have hId : adjointAction (1 : BoundaryMatrix) Hwin = Hwin := by simp [adjointAction]
      rw [hId]
      exact congrFun (adjointAction_adjoint_inverse windowPauliFrame_unitary).1 H₀
    have hspatial : stationarySpatialRestriction H₀ = Matrix.diagonal ![1, 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [H₀, stationarySpatialRestriction, boundaryMatrixUnit,
          Matrix.single_apply, Matrix.diagonal_apply]
    dsimp only
    rw [hroot, hspatial]
    exact stationaryFullMarked_nonzero_fixedResponse

end ActualSector












end
end BoundaryV2
