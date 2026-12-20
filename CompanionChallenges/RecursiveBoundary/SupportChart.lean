module
public import Solution.ParentRecovery
public import Solution.AdmissibleBootstrap
@[expose] public section

/-!
# Two-copy coordinates from the actual support advance (G002–G003)

The index (i,0) denotes the old basis vector. The vector at (i,1) is
the normalized orthogonal part of its image under the supplied advance.
This constructs a basis of the least enlarged support used in D005.
No choice of an unrelated orthogonal copy or of a boundary unitary
enters the construction.
-/
namespace PalomarChallenge.MeasurementAdvance
open Part8Draft Part9Draft
open scoped InnerProductSpace Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Chart
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S : Submodule ℂ H} [FiniteDimensional ℂ S]

/-- At every step an arbitrary old basis extends in the order used by D035.
This also applies to nonorthogonal advances, via the positive Gram scale. -/
theorem support_chart {k : ℕ} (r : RealizedAdvance S)
    (b : OrthonormalBasis (FrameIndex k) ℂ S) :
    ∃ (c : ℝ) (v : FrameIndex (k+1) → H), 0 < c ∧ Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range v) = forwardSupport S r.direction ∧
      (∀ i : FrameIndex k, v (i,0) = (b i : H)) ∧
      ∀ i : FrameIndex k, v (i,1) =
        ((Real.sqrt c : ℂ)⁻¹) • innovation S r.direction (b i) := by
  classical
  obtain ⟨c,hc,hgram⟩ := realized_advance_positive_gram r
  let D := innovation S r.direction
  let a : ℂ := (Real.sqrt c : ℂ)⁻¹
  let v : FrameIndex k × Fin 2 → H :=
    fun p => if p.2 = 0 then (b p.1 : H) else a • D (b p.1)
  have bo (i j : FrameIndex k) :
      ⟪(b i : H), (b j : H)⟫_ℂ = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal i j
  have cross (i j : FrameIndex k) : ⟪(b i : H), D (b j)⟫_ℂ = 0 := by
    have h : D (b j) ∈ Sᗮ :=
      BoundaryV2.innovation_orthogonal S r.direction ⟨b j, rfl⟩
    exact (S.mem_orthogonal _).mp h _ (b i).property
  have nn (i j : FrameIndex k) :
      ⟪a • D (b i), a • D (b j)⟫_ℂ = if i = j then 1 else 0 := by
    have h : D.adjoint (D (b j)) = (c : ℂ) • b j :=
      congrArg (fun F : S →L[ℂ] S => F (b j)) hgram
    have ha : (starRingEnd ℂ) a * a * (c : ℂ) = 1 := by
      have hh : (Real.sqrt c : ℂ) ^ 2 = (c : ℂ) := by exact_mod_cast Real.sq_sqrt hc.le
      simp only [a, map_inv₀, Complex.conj_ofReal]
      rw [← mul_inv, ← pow_two, hh, inv_mul_cancel₀ (by exact_mod_cast hc.ne')]
    rw [inner_smul_left, inner_smul_right, ← ContinuousLinearMap.adjoint_inner_right,
      h, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal i j,
      ← mul_assoc, ← mul_assoc, ha, one_mul]
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,u⟩ ⟨j,w⟩
    have cross' : ⟪D (b i), (b j : H)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, cross, map_zero]
    fin_cases u <;> fin_cases w <;> simp [v, bo, nn, inner_smul_left, inner_smul_right,
      cross, cross']
  refine ⟨c,v,hc,orth,?_,fun _ => rfl,fun _ => rfl⟩
  have : FiniteDimensional ℂ (forwardSupport S r.direction) :=
    Submodule.finiteDimensional_sup S (S.map (r.direction : H →ₗ[ℂ] H))
  apply Submodule.eq_of_le_of_finrank_eq
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨i,u⟩,rfl⟩
    change v (i,u) ∈ BoundaryV2.forwardSupport S r.direction
    rw [BoundaryV2.forwardSupport_eq_sup_innovation]
    dsimp [v]
    split
    · exact Submodule.mem_sup_left (b i).property
    · exact Submodule.mem_sup_right (Submodule.smul_mem _ _ ⟨b i,rfl⟩)
  · rw [finrank_span_eq_card orth.linearIndependent,realized_advance_doubles,
      Module.finrank_eq_card_basis b.toBasis, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
/-- The inherited action in the chart is the actual representation
carried by r. Its matrix on either copy is the old matrix of A. -/
def InheritedOn {k : ℕ} (r : RealizedAdvance S)
    (b : OrthonormalBasis (FrameIndex k) ℂ S) (v : FrameIndex (k+1) → H) : Prop :=
  ∀ (A : S →L[ℂ] S) (i : FrameIndex k) (t : Fin 2),
    r.inherit A (v (i,t)) = ∑ n, ⟪b n, A (b i)⟫_ℂ • v (n,t)

theorem inherited_on {k : ℕ} (r : RealizedAdvance S)
    (b : OrthonormalBasis (FrameIndex k) ℂ S) (v : FrameIndex (k+1) → H)
    (c : ℝ) (left : ∀ i, v (i,0) = (b i : H))
    (right : ∀ i, v (i,1) = ((Real.sqrt c : ℂ)⁻¹) • innovation S r.direction (b i)) :
    InheritedOn r b v := by
  intro A i t
  have split (F : S →L[ℂ] H) :
      F (A (b i)) = ∑ n, ⟪b n, A (b i)⟫_ℂ • F (b n) := by
    have h := congrArg F (b.sum_repr' (A (b i)))
    rw [map_sum] at h
    simpa only [map_smul] using h.symm
  fin_cases t
  · have h : r.inherit A (b i : H) = (A (b i) : H) :=
      congrArg (fun L : S →L[ℂ] H => L (b i)) (r.onSupport A)
    simp only [Fin.zero_eta, left, h]
    exact split S.subtypeL
  · have h : r.inherit A (innovation S r.direction (b i)) =
        innovation S r.direction (A (b i)) :=
      congrArg (fun L : S →L[ℂ] H => L (b i)) (r.sourceStep.intertwines A).symm
    change r.inherit A (v (i,1)) = ∑ n, ⟪b n, A (b i)⟫_ℂ • v (n,1)
    simp only [right, map_smul, h]
    exact split (((Real.sqrt c : ℂ)⁻¹) • innovation S r.direction)

end Chart

/-- Range of a matrix in the ambient Hilbert space, with its columns
interpreted using the represented vectors v. -/
def physicalRange {ι H : Type} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (v : ι → H) (X : Operator ι) : Submodule ℂ H :=
  Submodule.span ℂ (Set.range fun y : ι → ℂ => ∑ i, (X *ᵥ y) i • v i)

theorem full_range {ι H : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ι → H)
    (X Y : Operator ι) (h : X * Y = 1) :
    physicalRange v X = Submodule.span ℂ (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply Submodule.subset_span
    refine ⟨Y *ᵥ Pi.single i (1 : ℂ), ?_⟩
    dsimp only
    rw [Matrix.mulVec_mulVec,h,Matrix.one_mulVec]
    simp [Pi.single_apply]

/-- In the same chart, the old history operator extended by D035 has
exactly its original physical range. This fixes the location of the
incoming support before the measurement is applied. -/
theorem incoming_range {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : Submodule ℂ H} {k : ℕ} (b : OrthonormalBasis (FrameIndex k) ℂ S)
    (v : FrameIndex (k+1) → H) (first : ∀ i : FrameIndex k, v (i,0) = (b i : H))
    (j : Word k) :
    physicalRange v (zeroExtend (FrameIndex k) (Q k j)) = S := by
  classical
  let U : Operator (FrameIndex k × Fin 2) := Q k j ⊗ₖ E (0 : Fin 2) 0
  have step (y : FrameIndex k × Fin 2 → ℂ) :
      (∑ a : FrameIndex k × Fin 2, (U *ᵥ y) a • v a) =
        ∑ i : FrameIndex k, (Q k j *ᵥ fun t => y (t,0)) i • (b i : H) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fin.sum_univ_two, U, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, E, Matrix.single_apply, first]
  change physicalRange (ι := FrameIndex k × Fin 2) (fun p => v p) U = S
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨y,rfl⟩
    dsimp only
    rw [step]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (b i).property
  · intro x hx
    let w : S := ⟨x,hx⟩
    let z : FrameIndex k → ℂ := fun a => ⟪b a, w⟫_ℂ
    apply Submodule.subset_span
    refine ⟨fun a => (Q k j *ᵥ z) a.1,?_⟩
    dsimp only
    rw [step]
    change (∑ i, (Q k j *ᵥ Q k j *ᵥ z) i • (b i : H)) = x
    rw [Matrix.mulVec_mulVec, (Q_involution k j).2, Matrix.one_mulVec]
    have h := congrArg S.subtype (b.sum_repr' w)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h

#print axioms inherited_on
#print axioms incoming_range
#print axioms full_range
#print axioms support_chart
end
end PalomarChallenge.MeasurementAdvance
end
