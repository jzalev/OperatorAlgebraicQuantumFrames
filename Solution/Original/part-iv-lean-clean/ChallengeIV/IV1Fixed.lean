module
public import ChallengeIV.IV0
public import ChallengeIV.IV1Classification
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open BoundaryV2
open scoped Matrix BigOperators
theorem hilbertSchmidtPair_adjointDifference_eq_zero_of_commute
    (W X Y : M) (hW : IsMatrixUnitary W)
    (hcomm : Commute W Y) :
    hilbertSchmidtPair Y (adjointAction W X - X) = 0 := by
  have hstar : Wᴴ * Yᴴ = Yᴴ * Wᴴ := by
    have h := congrArg Matrix.conjTranspose hcomm.eq
    simpa only [Matrix.conjTranspose_mul] using h.symm
  have hcancel : Wᴴ * Yᴴ * W = Yᴴ := by
    calc
      Wᴴ * Yᴴ * W = Yᴴ * Wᴴ * W := by rw [hstar]
      _ = Yᴴ * (Wᴴ * W) := by rw [mul_assoc]
      _ = Yᴴ := by rw [hW.1, mul_one]
  rw [hilbertSchmidtPair, Matrix.mul_sub, Matrix.trace_sub]
  have htrace : Matrix.trace (Yᴴ * adjointAction W X) =
      Matrix.trace (Yᴴ * X) := by
    rw [adjointAction]
    calc
      Matrix.trace (Yᴴ * (W * X * Wᴴ)) =
          Matrix.trace ((Yᴴ * W * X) * Wᴴ) := by
            congr 1
            simp only [mul_assoc]
      _ = Matrix.trace (Wᴴ * (Yᴴ * W * X)) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace ((Wᴴ * Yᴴ * W) * X) := by
            congr 1
            simp only [mul_assoc]
      _ = Matrix.trace (Yᴴ * X) := by rw [hcancel]
  rw [htrace, sub_self]

/-- The preceding orthogonality criterion is exact: a matrix orthogonal to the
complete image of `Ad_W - I` must commute with `W`. -/
theorem commute_iff_hilbertSchmidtPair_adjointDifference_eq_zero
    (W Y : M) (hW : IsMatrixUnitary W) :
    Commute W Y ↔
      ∀ X : M,
        hilbertSchmidtPair Y (adjointAction W X - X) = 0 := by
  constructor
  · intro hcomm X
    exact hilbertSchmidtPair_adjointDifference_eq_zero_of_commute
      W X Y hW hcomm
  · intro horth
    have htrace : ∀ X : M,
        Matrix.trace ((Wᴴ * Yᴴ * W) * X) = Matrix.trace (Yᴴ * X) := by
      intro X
      have h := horth X
      change Matrix.trace (Yᴴ * (adjointAction W X - X)) = 0 at h
      rw [Matrix.mul_sub, Matrix.trace_sub, sub_eq_zero] at h
      calc
        Matrix.trace ((Wᴴ * Yᴴ * W) * X) =
            Matrix.trace (Wᴴ * (Yᴴ * W * X)) := by
              congr 1
              simp only [mul_assoc]
        _ = Matrix.trace ((Yᴴ * W * X) * Wᴴ) := by
              rw [Matrix.trace_mul_comm]
        _ = Matrix.trace (Yᴴ * (W * X * Wᴴ)) := by
              congr 1
              simp only [mul_assoc]
        _ = Matrix.trace (Yᴴ * X) := h
    have hfixedStar : Wᴴ * Yᴴ * W = Yᴴ :=
      Matrix.ext_iff_trace_mul_right.mpr htrace
    have hfixed : Wᴴ * Y * W = Y := by
      have h := congrArg Matrix.conjTranspose hfixedStar
      simpa only [Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, mul_assoc] using h
    apply Commute.eq
    calc
      W * Y = W * (Wᴴ * Y * W) := by rw [hfixed]
      _ = (W * Wᴴ) * Y * W := by simp only [mul_assoc]
      _ = Y * W := by rw [hW.2, one_mul]


def allDefects (V : U4) (p : Fin 4 × Fin 4) : EndM := defect V p.1 p.2

def commonCommutant (V : U4) : StarSubalgebra ℂ M :=
  StarSubalgebra.centralizer ℂ (Set.range (fun p : Fin 4 × Fin 4 => plaquette V p.1 p.2))

def commonCommutantSpace (V : U4) : Submodule ℂ M :=
  (commonCommutant V).toSubalgebra.toSubmodule

theorem commutant_membership (V : U4) (Y : M) :
    Y ∈ commonCommutant V ↔ ∀ p : Fin 4 × Fin 4, Commute (plaquette V p.1 p.2) Y := by
  rw [commonCommutant, StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h p
    exact Commute.eq (h _ ⟨p,rfl⟩).1
  · intro h g hg
    rcases hg with ⟨p,rfl⟩
    constructor
    · exact (h p).eq
    · change Commute (plaquette V p.1 p.2)ᴴ Y
      rw [← plaquette_reverse]
      exact (h (p.2,p.1)).eq

theorem seed_annihilator (V : U4) (Y : M) :
    Y ∈ commonCommutant V ↔
      ∀ Z ∈ defectSeed (allDefects V), hilbertSchmidtPair Y Z = 0 := by
  rw [commutant_membership]
  constructor
  · intro h Z hZ
    refine Submodule.span_induction (p := fun Z _ => hilbertSchmidtPair Y Z = 0)
      ?_ ?_ ?_ ?_ hZ
    · rintro Z ⟨p,X,rfl⟩
      rw [allDefects,defect_apply]
      exact hilbertSchmidtPair_adjointDifference_eq_zero_of_commute _ _ _
        (plaquette_unitary V p.1 p.2) (h p)
    · simp [hilbertSchmidtPair]
    · intro A B _ _ hA hB
      simp [hilbertSchmidtPair, Matrix.mul_add, Matrix.trace_add,
        show Matrix.trace (Yᴴ*A)=0 from hA, show Matrix.trace (Yᴴ*B)=0 from hB]
    · intro a A _ hA
      simp [hilbertSchmidtPair, Matrix.trace_smul,
        show Matrix.trace (Yᴴ*A)=0 from hA]
  · intro h p
    apply (commute_iff_hilbertSchmidtPair_adjointDifference_eq_zero _ _
      (plaquette_unitary V p.1 p.2)).2
    intro X
    have hm : act (allDefects V p) X ∈ defectSeed (allDefects V) :=
      Submodule.subset_span ⟨p,X,rfl⟩
    simpa only [allDefects,defect_apply] using h _ hm

theorem seed_eq_fixed_orthogonal (V : U4) :
    defectSeed (allDefects V) = hilbertSchmidtOrthogonal (commonCommutantSpace V) := by
  have hh : commonCommutantSpace V = hilbertSchmidtOrthogonal (defectSeed (allDefects V)) := by
    ext Y
    rw [mem_hilbertSchmidtOrthogonal_iff]
    change (Y ∈ commonCommutant V) ↔ _
    rw [seed_annihilator]
    exact forall_congr' fun Z => forall_congr' fun _ => hilbertSchmidtPair_eq_zero_comm Y Z
  have ho := congrArg hilbertSchmidtOrthogonal hh
  rw [hilbertSchmidtOrthogonal_orthogonal] at ho
  exact ho.symm

theorem actual_bimodule_classification (V : U4) :
    completeDefectBimodule (allDefects V) = ⊥ ∨
    (∃ P : M, Pᴴ=P ∧ P*P=P ∧ P≠0 ∧ P≠1 ∧
      ∀ X : M, X ∈ completeDefectBimodule (allDefects V) ↔
        X = P*X*(1-P)+(1-P)*X*P) ∨
    completeDefectBimodule (allDefects V) = ⊤ := by
  have he : completeDefectBimodule (allDefects V) = starComplementHull (commonCommutant V) := by
    rw [completeDefectBimodule, starComplementHull, starComplement, seed_eq_fixed_orthogonal]
    rfl
  rw [he]
  exact starComplementHull_exhaustive (commonCommutant V)
end
end ChallengeIV
