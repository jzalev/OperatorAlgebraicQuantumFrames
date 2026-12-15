module
public import PartIVLinkingSpectrumV2
public import PartIVDiagonalSectorsV2
public import PartIVSignatureSectorCovarianceV2
@[expose] public section

/-! # IV.1(vi) and IV.2(i) · Sectors of the stationary quadratic observations

The carrier Gram operators are computed from the actual ordered plaquette
defects. Spectral corners and all the defect maps between them generate
the same algebra as these Gram actions and the plaquette adjoints.
-/

namespace BoundaryV2

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped BigOperators Matrix Kronecker ComplexOrder

/-- The uncut Gram operator of one actual stationary plaquette. -/
def stationaryFaceGram (V : BoundaryMatrix) (p : Fin 6) : BoundaryMatrix :=
  projectedOnePlaquetteLeftGram 1 1 (stationaryPauliParentPlaquette V p)

theorem stationaryFaceGram_eq_samples (V : BoundaryMatrix) (p : Fin 6) :
    let X := fun a : Fin 4 × Fin 4 =>
      onePlaquetteDifference (stationaryPauliParentPlaquette V p) (standardBoundaryMatrixUnit a)
    stationaryFaceGram V p = rectangularLeftGram X ∧
      stationaryFaceGram V p = rectangularRightGram X := by
  intro X
  constructor
  · simp only [stationaryFaceGram, projectedOnePlaquetteLeftGram, rectangularLeftGram,
      Fintype.sum_prod_type, one_mul, mul_one, X]
  · rw [stationaryFaceGram, ← projectedOnePlaquetteRightGram_eq_leftGram 1 1 _
      Matrix.conjTranspose_one Matrix.conjTranspose_one]
    simp only [projectedOnePlaquetteRightGram, rectangularRightGram, Fintype.sum_prod_type,
      one_mul, mul_one, X]

theorem stationaryFaceGram_posSemidef (V : BoundaryMatrix) (p : Fin 6) :
    (stationaryFaceGram V p).PosSemidef := by
  rw [(stationaryFaceGram_eq_samples V p).1]
  exact rectangularLeftGram_posSemidef _

theorem stationaryPauliFace_unitary (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (p : Fin 6) :
    IsMatrixUnitary (stationaryPauliParentPlaquette V p) := by
  have hchild (a : Fin 4) : IsMatrixUnitary (stationaryPauliFourWindow V a) := by
    simp only [stationaryPauliFourWindow, simultaneousFrameGauge, adjointAction,
      Matrix.conjTranspose_conjTranspose]
    exact isMatrixUnitary_mul
      (isMatrixUnitary_mul (isMatrixUnitary_adjoint windowPauliFrame_unitary)
        (stationaryBoundaryFourWindow_unitary V hV a)) windowPauliFrame_unitary
  simp only [stationaryPauliParentPlaquette, matrixPlaquette]
  exact isMatrixUnitary_mul (isMatrixUnitary_mul (isMatrixUnitary_mul (hchild _) (hchild _))
    (isMatrixUnitary_adjoint (hchild _))) (isMatrixUnitary_adjoint (hchild _))

theorem stationaryFaceGram_formula (V : BoundaryMatrix) (hV : IsMatrixUnitary V) (p : Fin 6) :
    let W := stationaryPauliParentPlaquette V p
    stationaryFaceGram V p =
      (8 : ℂ) • (1 : BoundaryMatrix) - Matrix.trace Wᴴ • W - Matrix.trace W • Wᴴ := by
  intro W
  have hU : IsMatrixUnitary W := stationaryPauliFace_unitary V hV p
  rw [stationaryFaceGram, projectedOnePlaquetteLeftGram_formula _ _ _
    Matrix.conjTranspose_one Matrix.conjTranspose_one]
  change _ = (8 : ℂ) • (1 : BoundaryMatrix) - Matrix.trace Wᴴ • W - Matrix.trace W • Wᴴ
  simp only [← show W = stationaryPauliParentPlaquette V p from rfl, one_mul, mul_one,
    hU.1, hU.2, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
  module

abbrev StationaryGramGenerator := Fin 6 ⊕ (Fin 6 ⊕ Fin 6)

def stationaryGramAction (V : BoundaryMatrix) : StationaryGramGenerator → BoundaryDefect
  | .inl p => twoSided (stationaryFaceGram V p) 1
  | .inr (.inl p) => twoSided 1 (stationaryFaceGram V p)
  | .inr (.inr p) => barredUnitary (stationaryPauliParentPlaquette V p)

def stationaryGramSectorAlgebra (V : BoundaryMatrix) : StarSubalgebra ℂ BoundaryDefect :=
  StarAlgebra.adjoin ℂ (Set.range (stationaryGramAction V))

section SpectralResolution

private theorem spectralProjection_mem_carrierAlgebra
    (A : BoundaryMatrix) (hA : A.IsHermitian) (level : ℝ) :
    hermitianSpectralProjector hA level ∈ StarAlgebra.adjoin ℂ ({A} : Set BoundaryMatrix) := by
  classical
  let φ := Unitary.conjStarAlgAut ℂ BoundaryMatrix hA.eigenvectorUnitary
  let f : Unit → Fin 4 → ℂ := fun _ i => (hA.eigenvalues i : ℂ)
  let S := StarAlgebra.adjoin ℂ ({A} : Set BoundaryMatrix)
  have hdiag : φ (Matrix.diagonal (f ())) = A := hA.spectral_theorem.symm
  have hle : diagonalTestAlgebra f ≤ S.comap φ.toStarAlgHom := by
    apply StarAlgebra.adjoin_le
    rintro _ ⟨⟨⟩, rfl⟩
    change φ (Matrix.diagonal (f ())) ∈ S
    rw [hdiag]
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Set.mem_singleton A)
  change φ (diagonalSpectralProjector hA.eigenvalues level) ∈ S
  by_cases h : ∃ i, hA.eigenvalues i = level
  · obtain ⟨i, hi⟩ := h
    have hP : diagonalSpectralProjector hA.eigenvalues level = diagonalJointSector f i := by
      rw [← hi, diagonalSpectralProjector, diagonalJointSector]
      congr 1
      funext j
      simp [f]
    rw [hP]
    exact hle (diagonalJointSector_mem f i)
  · have hP : diagonalSpectralProjector hA.eigenvalues level = 0 := by
      rw [diagonalSpectralProjector, ← Matrix.diagonal_zero]
      congr 1
      funext i
      exact ite_eq_right (fun hi => h ⟨i, hi⟩)
    rw [hP, map_zero]
    exact zero_mem S

private theorem leftSpectralAction_mem
    (S : StarSubalgebra ℂ BoundaryDefect) (A : BoundaryMatrix) (hA : A.IsHermitian)
    (hL : twoSided A 1 ∈ S) (level : ℝ) :
    twoSided (hermitianSpectralProjector hA level) 1 ∈ S := by
  apply StarAlgebra.adjoin_induction
    (p := fun B _ => twoSided B 1 ∈ S) _ _ _ _ _
    (spectralProjection_mem_carrierAlgebra A hA level)
  · intro B hB
    rwa [Set.mem_singleton_iff.mp hB]
  · intro r
    rw [Algebra.algebraMap_eq_smul_one]
    simpa [twoSided, Matrix.transpose_one, Matrix.smul_kronecker] using S.smul_mem S.one_mem r
  · intro B C _ _ hB hC
    simpa [twoSided, Matrix.add_kronecker] using S.add_mem hB hC
  · intro B C _ _ hB hC
    simpa [twoSided_mul] using S.mul_mem hB hC
  · intro B _ hB
    simpa [Matrix.star_eq_conjTranspose, twoSided_adjoint] using star_mem (s := S) hB

private theorem rightSpectralAction_mem
    (S : StarSubalgebra ℂ BoundaryDefect) (A : BoundaryMatrix) (hA : A.IsHermitian)
    (hR : twoSided 1 A ∈ S) (level : ℝ) :
    twoSided 1 (hermitianSpectralProjector hA level) ∈ S := by
  apply StarAlgebra.adjoin_induction
    (p := fun B _ => twoSided 1 B ∈ S) _ _ _ _ _
    (spectralProjection_mem_carrierAlgebra A hA level)
  · intro B hB
    rwa [Set.mem_singleton_iff.mp hB]
  · intro r
    rw [Algebra.algebraMap_eq_smul_one]
    simpa [twoSided, Matrix.transpose_smul, Matrix.transpose_one, Matrix.kronecker_smul] using
      S.smul_mem S.one_mem r
  · intro B C _ _ hB hC
    simpa [twoSided, Matrix.transpose_add, Matrix.kronecker_add] using S.add_mem hB hC
  · intro B C _ _ hB hC
    simpa [twoSided_mul] using S.mul_mem hC hB
  · intro B _ hB
    simpa [Matrix.star_eq_conjTranspose, twoSided_adjoint] using star_mem (s := S) hB

private theorem spectralProjection_sum {A : BoundaryMatrix} (hA : A.IsHermitian) :
    ∑ level ∈ Finset.univ.image hA.eigenvalues, hermitianSpectralProjector hA level = 1 := by
  have hU : (hA.eigenvectorUnitary : BoundaryMatrix) *
      (hA.eigenvectorUnitary : BoundaryMatrix)ᴴ = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simpa [Matrix.diagonal_one', adjointAction, hU] using
    hermitianSpectralProjector_weighted_sum hA (fun _ => (1 : ℂ))

private theorem spectralProjection_weighted {A : BoundaryMatrix} (hA : A.IsHermitian) :
    ∑ level ∈ Finset.univ.image hA.eigenvalues, (level : ℂ) • hermitianSpectralProjector hA level = A :=
  (hermitianSpectralProjector_weighted_sum hA (fun level => (level : ℂ))).trans hA.spectral_theorem.symm

end SpectralResolution

def stationaryGramCorner (V : BoundaryMatrix) (p q : Fin 6) (level η : ℝ) : BoundaryDefect :=
  twoSided (hermitianSpectralProjector (stationaryFaceGram_posSemidef V p).isHermitian level)
    (hermitianSpectralProjector (stationaryFaceGram_posSemidef V q).isHermitian η)

theorem stationaryGramCorner_mem (V : BoundaryMatrix) (p q : Fin 6) (level η : ℝ) :
    stationaryGramCorner V p q level η ∈ stationaryGramSectorAlgebra V := by
  let S := stationaryGramSectorAlgebra V
  have hL : twoSided (stationaryFaceGram V p) 1 ∈ S :=
    StarAlgebra.mem_adjoin_of_mem ℂ ⟨.inl p, rfl⟩
  have hR : twoSided 1 (stationaryFaceGram V q) ∈ S :=
    StarAlgebra.mem_adjoin_of_mem ℂ ⟨.inr (.inl q), rfl⟩
  have h := S.mul_mem
    (leftSpectralAction_mem S _ (stationaryFaceGram_posSemidef V p).isHermitian hL level)
    (rightSpectralAction_mem S _ (stationaryFaceGram_posSemidef V q).isHermitian hR η)
  change stationaryGramCorner V p q level η ∈ S.toSubalgebra
  simpa only [stationaryGramCorner, twoSided_mul, mul_one, one_mul] using h

def stationaryGramCornerSet (V : BoundaryMatrix) : Set BoundaryDefect :=
  {P | ∃ (p q : Fin 6) (level η : ℝ), P = stationaryGramCorner V p q level η}

def stationaryGramTransitionSet (V : BoundaryMatrix) : Set BoundaryDefect :=
  {D | ∃ (p q r : Fin 6) (level η level' η' : ℝ),
    D = stationaryGramCorner V p q level η * stationaryOrientedDefect V r *
      stationaryGramCorner V p q level' η'}

private theorem sum_twoSided_left {κ : Type*} (F : Finset κ) (A : κ → BoundaryMatrix)
    (B : BoundaryMatrix) :
    twoSided (∑ i ∈ F, A i) B = ∑ i ∈ F, twoSided (A i) B := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [twoSided]
  | @insert i F hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      simp [twoSided, Matrix.add_kronecker]

private theorem sum_twoSided_right {κ : Type*} (F : Finset κ) (A : BoundaryMatrix)
    (B : κ → BoundaryMatrix) :
    twoSided A (∑ i ∈ F, B i) = ∑ i ∈ F, twoSided A (B i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [twoSided]
  | @insert i F hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      simp [twoSided, Matrix.transpose_add, Matrix.kronecker_add]

abbrev stationaryFaceHermitian (V : BoundaryMatrix) (p : Fin 6) :=
  (stationaryFaceGram_posSemidef V p).isHermitian

theorem stationaryGramCorner_sum (V : BoundaryMatrix) (p q : Fin 6) :
    ∑ level ∈ Finset.univ.image (stationaryFaceHermitian V p).eigenvalues,
      ∑ η ∈ Finset.univ.image (stationaryFaceHermitian V q).eigenvalues,
        stationaryGramCorner V p q level η = 1 := by
  simp only [stationaryGramCorner]
  simp_rw [← sum_twoSided_right, spectralProjection_sum]
  rw [← sum_twoSided_left, spectralProjection_sum]
  simp [twoSided]

/-- The left and right Gram actions are recovered from the signature
projectors alone, by summing over the complementary block and weighting
the remaining blocks by their Gram levels. -/
theorem stationaryGramActions_commute_of_corners (V : BoundaryMatrix) (T : BoundaryDefect)
    (h : ∀ p q x y, Commute T (stationaryGramCorner V p q x y)) :
    (∀ p, Commute T (twoSided (stationaryFaceGram V p) 1)) ∧
    (∀ p, Commute T (twoSided 1 (stationaryFaceGram V p))) := by
  classical
  have hLeft (p : Fin 6) (x : ℝ) :
      Commute T (twoSided (hermitianSpectralProjector (stationaryFaceHermitian V p) x) 1) := by
    have he := Commute.sum_right (Finset.univ.image (stationaryFaceHermitian V p).eigenvalues)
      (stationaryGramCorner V p p x) T (fun y _ => h p p x y)
    simpa only [stationaryGramCorner, ← sum_twoSided_right, spectralProjection_sum] using he
  have hRight (p : Fin 6) (y : ℝ) :
      Commute T (twoSided 1 (hermitianSpectralProjector (stationaryFaceHermitian V p) y)) := by
    have he := Commute.sum_right (Finset.univ.image (stationaryFaceHermitian V p).eigenvalues)
      (fun x => stationaryGramCorner V p p x y) T (fun x _ => h p p x y)
    simpa only [stationaryGramCorner, ← sum_twoSided_left, spectralProjection_sum] using he
  constructor
  · intro p
    rw [← spectralProjection_weighted (stationaryFaceHermitian V p), sum_twoSided_left]
    apply Commute.sum_right
    intro x _
    rw [show twoSided ((x : ℂ) • hermitianSpectralProjector (stationaryFaceHermitian V p) x)
      1 = (x : ℂ) • twoSided (hermitianSpectralProjector (stationaryFaceHermitian V p) x) 1 by
        simp only [twoSided, Matrix.smul_kronecker]]
    exact (hLeft p x).smul_right (x : ℂ)
  · intro p
    rw [← spectralProjection_weighted (stationaryFaceHermitian V p), sum_twoSided_right]
    apply Commute.sum_right
    intro y _
    rw [show twoSided 1 ((y : ℂ) • hermitianSpectralProjector (stationaryFaceHermitian V p) y) =
      (y : ℂ) • twoSided 1 (hermitianSpectralProjector (stationaryFaceHermitian V p) y) by
        simp only [twoSided, Matrix.transpose_smul, Matrix.kronecker_smul]]
    exact (hRight p y).smul_right (y : ℂ)

/-- The generators in IV.2(i) are recovered from the quadratic carrier
actions, and the carrier actions are reconstructed from their spectral
corners. Summing all transition blocks gives each unrestricted defect. -/
theorem stationaryGramSectorAlgebra_eq_transitions (V : BoundaryMatrix) :
    stationaryGramSectorAlgebra V =
      StarAlgebra.adjoin ℂ (stationaryGramCornerSet V ∪ stationaryGramTransitionSet V) := by
  classical
  let S := StarAlgebra.adjoin ℂ (stationaryGramCornerSet V ∪ stationaryGramTransitionSet V)
  have hcorner (p q : Fin 6) (level η : ℝ) : stationaryGramCorner V p q level η ∈ S :=
    StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨p, q, level, η, rfl⟩)
  have left_mem (p : Fin 6) (level : ℝ) :
      twoSided (hermitianSpectralProjector (stationaryFaceHermitian V p) level) 1 ∈ S := by
    have h := S.sum_mem (t := Finset.univ.image (stationaryFaceHermitian V p).eigenvalues)
      (fun η _ => hcorner p p level η)
    change _ ∈ S.toSubalgebra
    simpa only [stationaryGramCorner, ← sum_twoSided_right, spectralProjection_sum] using h
  have right_mem (p : Fin 6) (η : ℝ) :
      twoSided 1 (hermitianSpectralProjector (stationaryFaceHermitian V p) η) ∈ S := by
    have h := S.sum_mem (t := Finset.univ.image (stationaryFaceHermitian V p).eigenvalues)
      (fun level _ => hcorner p p level η)
    change _ ∈ S.toSubalgebra
    simpa only [stationaryGramCorner, ← sum_twoSided_left, spectralProjection_sum] using h
  have defect_mem (r : Fin 6) : stationaryOrientedDefect V r ∈ S := by
    have h := S.sum_mem (t := Finset.univ.image (stationaryFaceHermitian V 0).eigenvalues)
      (fun level _ => S.sum_mem (t := Finset.univ.image (stationaryFaceHermitian V 0).eigenvalues)
        (fun η _ => S.sum_mem (t := Finset.univ.image (stationaryFaceHermitian V 0).eigenvalues)
          (fun level' _ => S.sum_mem (t := Finset.univ.image (stationaryFaceHermitian V 0).eigenvalues)
            (fun η' _ => StarAlgebra.mem_adjoin_of_mem ℂ
              (Or.inr ⟨0, 0, r, level, η, level', η', rfl⟩)))))
    have hsum : (∑ level ∈ Finset.univ.image (stationaryFaceHermitian V 0).eigenvalues,
        ∑ η ∈ Finset.univ.image (stationaryFaceHermitian V 0).eigenvalues,
        ∑ level' ∈ Finset.univ.image (stationaryFaceHermitian V 0).eigenvalues,
        ∑ η' ∈ Finset.univ.image (stationaryFaceHermitian V 0).eigenvalues,
          stationaryGramCorner V 0 0 level η * stationaryOrientedDefect V r *
            stationaryGramCorner V 0 0 level' η') = stationaryOrientedDefect V r := by
      simp only [← Finset.mul_sum, stationaryGramCorner_sum, mul_one,
        ← Finset.sum_mul, one_mul]
    exact hsum ▸ h
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    rintro _ ⟨p | p | p, rfl⟩
    · have h := S.sum_mem (t := Finset.univ.image (stationaryFaceHermitian V p).eigenvalues)
        (fun level _ => S.smul_mem (left_mem p level) (level : ℂ))
      have hScale (z : ℂ) (Q : BoundaryMatrix) : z • twoSided Q 1 = twoSided (z • Q) 1 := by
        simp only [twoSided, Matrix.smul_kronecker]
      simp_rw [hScale] at h
      rw [← sum_twoSided_left, spectralProjection_weighted] at h
      exact h
    · have h := S.sum_mem (t := Finset.univ.image (stationaryFaceHermitian V p).eigenvalues)
        (fun η _ => S.smul_mem (right_mem p η) (η : ℂ))
      have hScale (z : ℂ) (Q : BoundaryMatrix) : z • twoSided 1 Q = twoSided 1 (z • Q) := by
        simp only [twoSided, Matrix.transpose_smul, Matrix.kronecker_smul]
      simp_rw [hScale] at h
      rw [← sum_twoSided_right, spectralProjection_weighted] at h
      exact h
    · change barredUnitary (stationaryPauliParentPlaquette V p) ∈ S.toSubalgebra
      simpa only [stationaryOrientedDefect, sub_add_cancel] using S.add_mem (defect_mem p) S.one_mem
  · apply StarAlgebra.adjoin_le
    rintro _ (⟨p, q, level, η, rfl⟩ | ⟨p, q, r, level, η, level', η', rfl⟩)
    · exact stationaryGramCorner_mem V p q level η
    · let G := stationaryGramSectorAlgebra V
      have hW : barredUnitary (stationaryPauliParentPlaquette V r) ∈ G :=
        StarAlgebra.mem_adjoin_of_mem ℂ ⟨.inr (.inr r), rfl⟩
      exact G.mul_mem (G.mul_mem (stationaryGramCorner_mem V p q level η)
        (sub_mem hW G.one_mem)) (stationaryGramCorner_mem V p q level' η')



end
end BoundaryV2
