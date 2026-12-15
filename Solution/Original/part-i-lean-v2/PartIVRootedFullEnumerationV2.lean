module
public import PartIVSignatureMultiplicityV2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section

/-! # The joint rooted sector of the full stationary parent

With all three spatial marks present, the right signature bits distinguish
the four column labels. The commute equations then split into four boundary
matrix blocks. Three actual plaquette columns certify the remaining common
block is scalar.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open scoped Matrix BigOperators Kronecker

private def leftBit (a : Fin 4) : Fin 2 := if a = 0 then 0 else 1

private def rightBit (s : Fin 3) (b : Fin 4) : Fin 2 :=
  if b = 0 ∨ b = s.succ then 1 else 0

private theorem leftProjector_diagonal (i : Fin 2) :
    rootedLeftResolution.proj i =
      Matrix.diagonal (fun a => if leftBit a = i then 1 else 0) := by
  fin_cases i
  · change 1 - rootedSpatialProjector = _
    ext a c
    fin_cases a <;> fin_cases c <;>
      norm_num [leftBit, rootedSpatialProjector, Matrix.one_apply, Matrix.diagonal_apply]
  · change rootedSpatialProjector = _
    ext a c
    fin_cases a <;> fin_cases c <;>
      norm_num [leftBit, rootedSpatialProjector, Matrix.diagonal_apply]

private theorem rightProjector_diagonal (s : Fin 3) (n : Fin 2) :
    (rootedRightResolution s.succ).proj n =
      Matrix.diagonal (fun b => if rightBit s b = n then 1 else 0) := by
  fin_cases n
  · change 1 - pauliCharacterPlusProjector s.succ = _
    ext b d
    by_cases h : b = d
    · subst d
      fin_cases s <;> fin_cases b <;>
        norm_num [rightBit, pauliCharacterPlusProjector, pauliFourierCharacter]
    · simp [pauliCharacterPlusProjector, h]
  · change pauliCharacterPlusProjector s.succ = _
    ext b d
    by_cases h : b = d
    · subst d
      fin_cases s <;> fin_cases b <;>
        norm_num [rightBit, pauliCharacterPlusProjector, pauliFourierCharacter]
    · simp [pauliCharacterPlusProjector, h]

private theorem corner_diagonal (s : Fin 3) (i n : Fin 2) :
    cornerProjection rootedLeftResolution (rootedRightResolution s.succ) i n =
      Matrix.diagonal (fun a : Fin 4 × Fin 4 =>
        if leftBit a.1 = i ∧ rightBit s a.2 = n then 1 else 0) := by
  rw [cornerProjection, leftProjector_diagonal, rightProjector_diagonal, twoSided,
    Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext ⟨a, b⟩
  by_cases ha : leftBit a = i <;> by_cases hb : rightBit s b = n <;> simp [ha, hb]

private theorem rightBit_separates (b d : Fin 4) (h : b ≠ d) :
    ∃ s : Fin 3, rightBit s b ≠ rightBit s d := by
  revert b d
  decide

private theorem rooted_entry_zero (Y : Superoperator (Fin 4))
    (hcorner : ∀ (s : Fin 3) (i n : Fin 2),
      Commute Y (cornerProjection rootedLeftResolution (rootedRightResolution s.succ) i n))
    (a b c d : Fin 4) (hne : leftBit a ≠ leftBit c ∨ b ≠ d) :
    Y (a, b) (c, d) = 0 := by
  obtain ⟨s, hs⟩ : ∃ s : Fin 3, leftBit a ≠ leftBit c ∨ rightBit s b ≠ rightBit s d := by
    rcases hne with hleft | hright
    · exact ⟨0, Or.inl hleft⟩
    · obtain ⟨s, hs⟩ := rightBit_separates b d hright
      exact ⟨s, Or.inr hs⟩
  have h := (hcorner s (leftBit a) (rightBit s b)).eq
  rw [corner_diagonal] at h
  have entry := congrArg (fun M : Superoperator (Fin 4) => M (a,b) (c,d)) h
  have hfalse : ¬ (leftBit c = leftBit a ∧ rightBit s d = rightBit s b) := by
    intro bad
    exact hs.elim (fun hn => hn bad.1.symm) (fun hn => hn bad.2.symm)
  simpa [Matrix.mul_diagonal, Matrix.diagonal_mul, hfalse] using entry.symm

private def columnBlock (Y : Superoperator (Fin 4)) (b : Fin 4) : BoundaryMatrix :=
  Matrix.of fun a c => Y (a,b) (c,b)

private theorem columnBlock_mul_eq (Y : Superoperator (Fin 4)) (W : BoundaryMatrix)
    (hzero : ∀ (a b c d : Fin 4), b ≠ d → Y (a,b) (c,d) = 0)
    (hcomm : Commute Y (barredUnitary W)) (b d : Fin 4) (hW : W b d ≠ 0) :
    columnBlock Y b * W = W * columnBlock Y d := by
  ext a c
  apply mul_right_cancel₀ (star_ne_zero.mpr hW)
  have h := congrArg (fun M : Superoperator (Fin 4) => M (a,b) (c,d)) hcomm.eq
  simp only [barredUnitary, twoSided, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply] at h
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
  calc
    _ = ∑ k : Fin 4, ∑ j : Fin 4, Y (a,b) (k,j) * (W k c * star (W j d)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single b]
      · simp only [columnBlock, Matrix.of_apply, mul_assoc]
      · intro j _ hj
        rw [hzero _ _ _ _ (Ne.symm hj), zero_mul]
      · simp
    _ = ∑ k : Fin 4, ∑ j : Fin 4, (W a k * star (W b j)) * Y (k,j) (c,d) := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_eq_single d]
      · simp only [columnBlock, Matrix.of_apply]
        ring
      · intro j _ hj
        rw [hzero _ _ _ _ hj, mul_zero]
      · simp

abbrev fullPlaquette (p : Fin 6) : BoundaryMatrix :=
  stationaryPauliParentPlaquette stationaryFullParent p

private theorem fullPlaquette_unitary (p : Fin 6) : IsMatrixUnitary (fullPlaquette p) := by
  rw [fullPlaquette, stationaryPauliParentPlaquette_eq, boundaryInPauliCoordinates, adjointAction,
    Matrix.conjTranspose_conjTranspose]
  apply isMatrixUnitary_mul _ windowPauliFrame_unitary
  apply isMatrixUnitary_mul (isMatrixUnitary_adjoint windowPauliFrame_unitary)
  exact matrixPlaquette_unitary (stationaryBoundaryFourWindow_unitary _ stationaryFullParent_unitary _)
    (stationaryBoundaryFourWindow_unitary _ stationaryFullParent_unitary _)

private def cyclicColumns : BoundaryMatrix :=
  !![(1 : ℂ), 1/2, (1 - Complex.I)/2, 1/2;
     0, -Complex.I/2, -Complex.I/2, -(1 : ℂ)/2;
     0, -(1 : ℂ)/2, Complex.I/2, -Complex.I/2;
     0, 1/2, 0, -(1 : ℂ)/2]

private theorem cyclicColumns_one (a : Fin 4) : cyclicColumns a 1 = fullPlaquette 1 a 0 := by
  rw [fullPlaquette, stationaryPauliParentPlaquette_eq, stationaryFullParent_plaquette_eq_explicit,
    boundaryInPauliCoordinates_eq_half, windowPauliColumns_eq_explicit]
  fin_cases a <;>
    norm_num [cyclicColumns, stationaryFullPlaquetteExplicit, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Fin.sum_univ_four]
  all_goals ring_nf
  norm_num [pow_two, Complex.I_sq]

private theorem cyclicColumns_two (a : Fin 4) : cyclicColumns a 2 = fullPlaquette 2 a 0 := by
  rw [fullPlaquette, stationaryPauliParentPlaquette_eq, stationaryFullParent_plaquette_eq_explicit,
    boundaryInPauliCoordinates_eq_half, windowPauliColumns_eq_explicit]
  fin_cases a <;>
    norm_num [cyclicColumns, stationaryFullPlaquetteExplicit, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Fin.sum_univ_four] <;>
    ring_nf

private theorem cyclicColumns_three (a : Fin 4) : cyclicColumns a 3 = fullPlaquette 3 a 0 := by
  rw [fullPlaquette, stationaryPauliParentPlaquette_eq, stationaryFullParent_plaquette_eq_explicit,
    boundaryInPauliCoordinates_eq_half, windowPauliColumns_eq_explicit]
  fin_cases a <;>
    norm_num [cyclicColumns, stationaryFullPlaquetteExplicit, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Fin.sum_univ_four] <;>
    ring_nf

private theorem fullPlaquette_one_column_ne (b : Fin 4) : fullPlaquette 1 b 0 ≠ 0 := by
  rw [← cyclicColumns_one]
  fin_cases b <;> norm_num [cyclicColumns, Complex.I_ne_zero]

private theorem cyclicColumns_det : cyclicColumns.det = (-1 + Complex.I) / 4 := by
  rw [Matrix.det_succ_column_zero]
  norm_num [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, cyclicColumns]
  ring_nf
  norm_num [pow_two, Complex.I_sq]
  ring

private theorem cyclicColumns_det_ne : cyclicColumns.det ≠ 0 := by
  rw [cyclicColumns_det]
  intro h
  have hre := congrArg Complex.re h
  norm_num at hre

private theorem eq_zero_of_cyclic_columns (Z : BoundaryMatrix)
    (hcol : ∀ a, Z a 0 = 0)
    (hone : ∀ a, (Z * fullPlaquette 1) a 0 = 0)
    (htwo : ∀ a, (Z * fullPlaquette 2) a 0 = 0)
    (hthree : ∀ a, (Z * fullPlaquette 3) a 0 = 0) : Z = 0 := by
  have hz : Z * cyclicColumns = 0 := by
    ext a b
    fin_cases b
    · simp [Matrix.mul_apply, Fin.sum_univ_four, cyclicColumns, hcol]
    · change (Z * cyclicColumns) a 1 = 0
      simpa only [Matrix.mul_apply, cyclicColumns_one] using hone a
    · change (Z * cyclicColumns) a 2 = 0
      simpa only [Matrix.mul_apply, cyclicColumns_two] using htwo a
    · change (Z * cyclicColumns) a 3 = 0
      simpa only [Matrix.mul_apply, cyclicColumns_three] using hthree a
  have hc := Matrix.mul_nonsing_inv_cancel_right cyclicColumns Z
    (isUnit_iff_ne_zero.mpr cyclicColumns_det_ne)
  rw [hz, zero_mul] at hc
  exact hc.symm

/-- The temporal Pauli corner and its actual closed-loop transports for the
full stationary parent have only scalar matrices in their common commutant. -/
theorem rootedFull_temporalTransport_commutant_scalar (Y : BoundaryMatrix)
    (hmarked : Commute Y rootedTemporalProjector)
    (htransport : ∀ p : Fin 6, Commute Y
      (adjointAction (stationaryPauliParentPlaquette stationaryFullParent p)
        rootedTemporalProjector)) :
    Y = Y 0 0 • (1 : BoundaryMatrix) := by
  let Z := Y - Y 0 0 • (1 : BoundaryMatrix)
  have hcol (a : Fin 4) : Z a 0 = 0 := by
    by_cases ha : a = 0
    · subst a
      simp [Z]
    · have h := congrArg (fun M : BoundaryMatrix => M a 0) hmarked.eq
      have hy : Y a 0 = 0 := by
        simpa [rootedTemporalProjector, Matrix.mul_diagonal, Matrix.diagonal_mul, ha] using h
      simp [Z, ha, hy]
  have hloop (p : Fin 6) (hp : fullPlaquette p 0 0 ≠ 0) (a : Fin 4) :
      (Z * fullPlaquette p) a 0 = 0 := by
    let P := adjointAction (fullPlaquette p) rootedTemporalProjector
    have hP : Commute Y P := htransport p
    have hZP : Commute Z P :=
      hP.sub_left ((Commute.one_left P).smul_left (Y 0 0))
    have hentry (b : Fin 4) : P b 0 = fullPlaquette p b 0 * star (fullPlaquette p 0 0) := by
      dsimp only [P, adjointAction]
      rw [Matrix.mul_apply, Finset.sum_eq_single 0]
      · simp [rootedTemporalProjector, Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      · intro c _ hc
        simp [rootedTemporalProjector, Matrix.mul_diagonal, hc]
      · simp
    have hzero : (Z * P) a 0 = 0 := by
      rw [hZP.eq]
      simp [Matrix.mul_apply, hcol]
    have hmul : (Z * fullPlaquette p) a 0 * star (fullPlaquette p 0 0) = 0 := by
      rw [Matrix.mul_apply, Finset.sum_mul]
      simpa only [Matrix.mul_apply, hentry, mul_assoc] using hzero
    exact (mul_eq_zero.mp hmul).resolve_right (star_ne_zero.mpr hp)
  have htwo : fullPlaquette 2 0 0 ≠ 0 := by
    rw [← cyclicColumns_two]
    intro h
    have hre := congrArg Complex.re h
    norm_num [cyclicColumns] at hre
  have hthree : fullPlaquette 3 0 0 ≠ 0 := by
    rw [← cyclicColumns_three]
    norm_num [cyclicColumns]
  exact sub_eq_zero.mp (eq_zero_of_cyclic_columns Z hcol
    (hloop 1 (fullPlaquette_one_column_ne 0)) (hloop 2 htwo) (hloop 3 hthree))

private theorem block_scalar (B : BoundaryMatrix)
    (hzero : ∀ a : Fin 4, a ≠ 0 → B a 0 = 0)
    (hcomm : ∀ p : Fin 6, Commute B (fullPlaquette p)) :
    B = B 0 0 • (1 : BoundaryMatrix) := by
  let Z := B - B 0 0 • (1 : BoundaryMatrix)
  have hcol (a : Fin 4) : Z a 0 = 0 := by
    by_cases h : a = 0
    · subst a
      simp [Z]
    · simp [Z, h, hzero a h]
  have hcommZ (p : Fin 6) : Z * fullPlaquette p = fullPlaquette p * Z := by
    simp [Z, Matrix.sub_mul, Matrix.mul_sub, (hcomm p).eq]
  have hm (p : Fin 6) (a : Fin 4) : (Z * fullPlaquette p) a 0 = 0 := by
    rw [hcommZ p, Matrix.mul_apply]
    simp [hcol]
  exact sub_eq_zero.mp (eq_zero_of_cyclic_columns Z hcol (hm 1) (hm 2) (hm 3))

/-- For the full stationary parent and all three rooted marks, the generated
signature algebra has scalar commutant. Every plaquette and projector in the
statement is the one already defined by the rooted witness. -/
theorem rootedFull_commutant_scalar (Y : Superoperator (Fin 4))
    (hcorner : ∀ (s : Fin 3) (i n : Fin 2),
      Commute Y (cornerProjection rootedLeftResolution (rootedRightResolution s.succ) i n))
    (hplaquette : ∀ p : Fin 6, Commute Y (barredUnitary (fullPlaquette p))) :
    ∃ z : ℂ, Y = z • (1 : Superoperator (Fin 4)) := by
  have zeros (a b c d : Fin 4) (hne : b ≠ d) : Y (a,b) (c,d) = 0 :=
    rooted_entry_zero Y hcorner a b c d (Or.inr hne)
  have hunit := fullPlaquette_unitary 1
  have heq (b : Fin 4) : columnBlock Y b = columnBlock Y 0 := by
    have h₁ := columnBlock_mul_eq Y (fullPlaquette 1) zeros (hplaquette 1) b 0
      (fullPlaquette_one_column_ne b)
    have h₀ := columnBlock_mul_eq Y (fullPlaquette 1) zeros (hplaquette 1) 0 0
      (fullPlaquette_one_column_ne 0)
    calc
      _ = (columnBlock Y b * fullPlaquette 1) * (fullPlaquette 1)ᴴ := by
        rw [Matrix.mul_assoc, hunit.2, mul_one]
      _ = _ := by rw [h₁, ← h₀, Matrix.mul_assoc, hunit.2, mul_one]
  have hblock (p : Fin 6) : Commute (columnBlock Y 0) (fullPlaquette p) := by
    have hnonzero : ∃ b d : Fin 4, fullPlaquette p b d ≠ 0 := by
      by_contra! h
      have hW : fullPlaquette p = 0 := by ext b d; simpa using h b d
      have hunitary := fullPlaquette_unitary p
      rw [hW] at hunitary
      have hc := congrArg (fun M : BoundaryMatrix => M 0 0) hunitary.2
      simp at hc
    obtain ⟨b, d, h⟩ := hnonzero
    change columnBlock Y 0 * fullPlaquette p = fullPlaquette p * columnBlock Y 0
    simpa only [heq b, heq d] using columnBlock_mul_eq Y (fullPlaquette p) zeros
      (hplaquette p) b d h
  have hs := block_scalar (columnBlock Y 0) (fun a ha => by
    apply rooted_entry_zero Y hcorner
    exact Or.inl (by simp [leftBit, ha])) hblock
  refine ⟨columnBlock Y 0 0 0, ?_⟩
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : b = d
  · subst d
    change columnBlock Y b a c = _
    rw [heq b]
    have hh := congrArg (fun M : BoundaryMatrix => M a c) hs
    simpa [Matrix.one_apply, Prod.ext_iff, mul_comm] using hh
  · simp [zeros _ _ _ _ h, Prod.ext_iff, h]

/-- The combined corner and plaquette data have only the zero and identity
central projections. Thus the full witness has one joint central sector. -/
theorem rootedFull_centralProjection_zero_or_one (Y : Superoperator (Fin 4))
    (hcomm : ∀ X ∈ signatureTransitionAlgebra (fun _ : Fin 3 => rootedLeftResolution)
      (fun s => rootedRightResolution s.succ) (fun p => barredUnitary (fullPlaquette p)),
      Commute Y X)
    (hproj : Y * Y = Y) : Y = 0 ∨ Y = 1 := by
  have hcomm' := hcomm
  rw [signatureTransitionAlgebra_eq_adjoin _ _ _ (0 : Fin 3) rfl rfl] at hcomm'
  obtain ⟨z, rfl⟩ := rootedFull_commutant_scalar Y
    (fun s i n => hcomm' _ (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨s, (i,n), rfl⟩)))
    (fun p => hcomm' _ (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p, rfl⟩)))
  have hz := congrArg (fun M : Superoperator (Fin 4) => M (0,0) (0,0)) hproj
  simp only [Matrix.mul_smul, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hz
  have hsem : z * (z - 1) = 0 := by rw [mul_sub, hz, mul_one, sub_self]
  rcases mul_eq_zero.mp hsem with rfl | h
  · exact Or.inl (zero_smul ℂ _)
  · rw [sub_eq_zero.mp h, one_smul]
    exact Or.inr rfl

/-- The complete list of nonzero central sector projectors for this
stationary witness consists of the identity. -/
theorem rootedFull_nonzeroSectorProjection_iff (Y : Superoperator (Fin 4)) :
    (Y ≠ 0 ∧ Y * Y = Y ∧
      ∀ X ∈ signatureTransitionAlgebra (fun _ : Fin 3 => rootedLeftResolution)
        (fun s => rootedRightResolution s.succ) (fun p => barredUnitary (fullPlaquette p)),
        Commute Y X) ↔ Y = 1 := by
  constructor
  · rintro ⟨hne, hproj, hcomm⟩
    exact (rootedFull_centralProjection_zero_or_one Y hcomm hproj).resolve_left hne
  · rintro rfl
    exact ⟨one_ne_zero, mul_one 1, fun X _ => Commute.one_left X⟩

theorem rootedFull_uniqueSector_rank : (1 : Superoperator (Fin 4)).rank = 16 := by
  norm_num [Matrix.rank_one, Fintype.card_prod]







end
end BoundaryV2
