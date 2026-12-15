module
public import ParentDerivedAlgebra
@[expose] public section

/-!
Relate the actual six quadratic operators and face adjoint actions to the
complete spectral corners and all transitions between them. Only the parent V
is supplied. The interpolation and left/right multiplication lemmas below
adapt the generic finite proofs of PartIVDiagonalSectorsV2 and
PartIVGramSectorsV2, with no import of those models.
-/
namespace ParentDerivedQuadratic
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedAlgebra
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

section JointSectors

variable {ι G : Type*} [Fintype ι] [DecidableEq ι]

def diagonalTestAlgebra (f : G → ι → ℂ) : StarSubalgebra ℂ (Operator ι) :=
  StarAlgebra.adjoin ℂ (Set.range fun g => Matrix.diagonal (f g))

def diagonalJointSector (f : G → ι → ℂ) (a : ι) : Operator ι := by
  classical
  exact Matrix.diagonal fun b => if ∀ g, f g b = f g a then 1 else 0

/-- For each test separately multiply the scalar interpolation factors
that equal one at its selected eigenvalue and vanish at the other
eigenvalues. This constructs the joint projector inside the algebra. -/
theorem diagonalJointSector_mem [Fintype G] (f : G → ι → ℂ) (a : ι) :
    diagonalJointSector f a ∈ diagonalTestAlgebra f := by
  classical
  let A := diagonalTestAlgebra f
  let D : (ι → ℂ) →ₐ[ℂ] Operator ι := Matrix.diagonalAlgHom ℂ
  let C := A.toSubalgebra.comap D
  let s := Finset.univ.filter (fun z : G × ι => f z.1 z.2 ≠ f z.1 a)
  let factor (z : G × ι) : ι → ℂ := fun b =>
    (f z.1 b - f z.1 z.2) / (f z.1 a - f z.1 z.2)
  have hfactor (z : G × ι) : factor z ∈ C := by
    change Matrix.diagonal (factor z) ∈ A
    have hgen : Matrix.diagonal (f z.1) ∈ A :=
      StarAlgebra.mem_adjoin_of_mem ℂ ⟨z.1, rfl⟩
    have hscalar : algebraMap ℂ (Operator ι) (f z.1 z.2) ∈ A :=
      A.algebraMap_mem _
    have h := A.smul_mem (sub_mem hgen hscalar) (f z.1 a - f z.1 z.2)⁻¹
    rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_sub, ← Matrix.diagonal_smul] at h
    exact (show Matrix.diagonal (factor z) =
      Matrix.diagonal ((f z.1 a - f z.1 z.2)⁻¹ • (f z.1 - fun _ => f z.1 z.2)) from by
        congr 1
        funext b
        simp only [factor, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv]
        exact mul_comm _ _).symm ▸ h
  have hprod : (∏ z ∈ s, factor z) ∈ C := prod_mem fun z _ => hfactor z
  have heq : (∏ z ∈ s, factor z) =
      fun b => @ite ℂ (∀ g, f g b = f g a) (Classical.propDecidable _) 1 0 := by
    funext b
    rw [Finset.prod_apply]
    by_cases hb : ∀ g, f g b = f g a
    · rw [ite_eq_left hb]
      apply Finset.prod_eq_one
      intro z hz
      have hne : f z.1 z.2 ≠ f z.1 a := (Finset.mem_filter.mp hz).2
      unfold factor
      rw [hb z.1, div_self (sub_ne_zero.mpr hne.symm)]
    · rw [ite_eq_right hb]
      push Not at hb
      obtain ⟨g, hg⟩ := hb
      exact Finset.prod_eq_zero (i := (g,b)) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
        (by simp [factor])
  change D (∏ z ∈ s, factor z) ∈ A at hprod
  rw [heq] at hprod
  exact hprod

end JointSectors

private theorem spectralProjection_mem_carrierAlgebra
    (A : M) (hA : A.IsHermitian) (level : ℝ) :
    hermitianSpectralProjector hA level ∈ StarAlgebra.adjoin ℂ ({A} : Set M) := by
  classical
  let φ := Unitary.conjStarAlgAut ℂ M hA.eigenvectorUnitary
  let f : Unit → Index → ℂ := fun _ i => (hA.eigenvalues i : ℂ)
  let S := StarAlgebra.adjoin ℂ ({A} : Set M)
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
    (S : StarSubalgebra ℂ EndM) (A : M) (hA : A.IsHermitian)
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
    (S : StarSubalgebra ℂ EndM) (A : M) (hA : A.IsHermitian)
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

private theorem spectralProjection_sum {A : M} (hA : A.IsHermitian) :
    ∑ level ∈ Finset.univ.image hA.eigenvalues, hermitianSpectralProjector hA level = 1 := by
  have hU : (hA.eigenvectorUnitary : M) *
      (hA.eigenvectorUnitary : M)ᴴ = 1 :=
    Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simpa [Matrix.diagonal_one', adjointAction, hU] using
    hermitianSpectralProjector_weighted_sum hA (fun _ => (1 : ℂ))

private theorem spectralProjection_weighted {A : M} (hA : A.IsHermitian) :
    ∑ level ∈ Finset.univ.image hA.eigenvalues, (level : ℂ) • hermitianSpectralProjector hA level = A :=
  (hermitianSpectralProjector_weighted_sum hA (fun level => (level : ℂ))).trans hA.spectral_theorem.symm

private theorem sum_twoSided_left {κ : Type*} (F : Finset κ) (A : κ → M)
    (B : M) :
    twoSided (∑ i ∈ F, A i) B = ∑ i ∈ F, twoSided (A i) B := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [twoSided]
  | @insert i F hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      simp [twoSided, Matrix.add_kronecker]

private theorem sum_twoSided_right {κ : Type*} (F : Finset κ) (A : M)
    (B : κ → M) :
    twoSided A (∑ i ∈ F, B i) = ∑ i ∈ F, twoSided A (B i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp [twoSided]
  | @insert i F hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
      simp [twoSided, Matrix.transpose_add, Matrix.kronecker_add]

/-- Both multiplication actions and each adjoint action are determined by the same parent. -/
def quadraticAlgebra (V : U4) : StarSubalgebra ℂ EndM :=
  StarAlgebra.adjoin ℂ
    ({S | ∃ p : Face, S = twoSided (faceLeftGram V p) 1} ∪
     {S | ∃ q : Face, S = twoSided 1 (faceLeftGram V q)} ∪
     {S | ∃ p : Face, S = barredUnitary (plaquette V p.val.1 p.val.2)})

theorem corner_mem (V : U4) (p q : Face) (x y : ℝ) :
    spectralCorner V p q x y ∈ quadraticAlgebra V := by
  let S := quadraticAlgebra V
  have hL : twoSided (faceLeftGram V p) 1 ∈ S :=
    StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inl ⟨p,rfl⟩))
  have hR : twoSided 1 (faceLeftGram V q) ∈ S :=
    StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl (Or.inr ⟨q,rfl⟩))
  have h := S.mul_mem
    (leftSpectralAction_mem S _ (faceLeftGram_positive V p).isHermitian hL x)
    (rightSpectralAction_mem S _ (faceLeftGram_positive V q).isHermitian hR y)
  change spectralCorner V p q x y ∈ S.toSubalgebra
  simpa only [spectralCorner,twoSided_mul,mul_one,one_mul] using h

abbrev levels (V : U4) (p : Face) := Finset.univ.image (faceLeftGram_positive V p).isHermitian.eigenvalues

theorem left_recovery (V : U4) (p q : Face) :
    (∑ x ∈ levels V p, ∑ y ∈ levels V q, (x:ℂ) • spectralCorner V p q x y) =
      twoSided (faceLeftGram V p) 1 := by
  simp only [spectralCorner,levels]
  simp_rw [← Finset.smul_sum,← sum_twoSided_right,spectralProjection_sum]
  have h (z : ℂ) (A B : M) : z • twoSided A B = twoSided (z • A) B := by
    simp only [twoSided,Matrix.smul_kronecker]
  simp_rw [h,← sum_twoSided_left,spectralProjection_weighted]

theorem right_recovery (V : U4) (p q : Face) :
    (∑ x ∈ levels V p, ∑ y ∈ levels V q, (y:ℂ) • spectralCorner V p q x y) =
      twoSided 1 (faceLeftGram V q) := by
  rw [Finset.sum_comm]
  simp only [spectralCorner,levels]
  simp_rw [← Finset.smul_sum,← sum_twoSided_left,spectralProjection_sum]
  have h (z : ℂ) (A B : M) : z • twoSided A B = twoSided A (z • B) := by
    simp only [twoSided,Matrix.transpose_smul, Matrix.kronecker_smul]
  simp_rw [h,← sum_twoSided_right,spectralProjection_weighted]

theorem quadratic_eq_actual (V : U4) : quadraticAlgebra V = actualSectorAlgebra V := by
  have hc (p q : Face) (x y : ℝ) : spectralCorner V p q x y ∈ actualSectorAlgebra V :=
    StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨p,q,x,y,rfl⟩)
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    rintro X ((⟨p,rfl⟩ | ⟨q,rfl⟩) | ⟨p,rfl⟩)
    · rw [← left_recovery V p p]
      exact sum_mem fun x _ => sum_mem fun y _ => (actualSectorAlgebra V).smul_mem (hc p p x y) _
    · rw [← right_recovery V q q]
      exact sum_mem fun x _ => sum_mem fun y _ => (actualSectorAlgebra V).smul_mem (hc q q x y) _
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p,rfl⟩)
  · apply StarAlgebra.adjoin_le
    rintro X (⟨p,q,x,y,rfl⟩ | ⟨p,rfl⟩)
    · exact corner_mem V p q x y
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p,rfl⟩)

theorem quadratic_eq_transitions (V : U4) : quadraticAlgebra V = transitionAlgebra V :=
  (quadratic_eq_actual V).trans (actual_transition_algebra V).symm



end
end ParentDerivedQuadratic
