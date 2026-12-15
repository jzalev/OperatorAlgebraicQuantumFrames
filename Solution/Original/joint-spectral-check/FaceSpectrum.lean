module
public import FacePair
public import ChallengeIV.FaceGrams
public import ChallengeIV.PauliLabels
public import ChallengeIV.SpectralResolution
@[expose] public section

namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

/-- Multiplicity of a complete eigenspace in any unitary diagonalization. -/
theorem rank_from_roots {A : M} (h : A.IsHermitian) (v : ℝ) :
    ((hermitianSpectralProjector h v).rank : ℂ) =
      (A.charpoly.roots.map (fun z : ℂ => if z = v then (1:ℂ) else 0)).sum := by
  classical
  rw [← idempotent_trace_rank (hermitianSpectralProjector_idempotent h v)]
  unfold hermitianSpectralProjector
  rw [trace_conj _ (unitary_eqs h.eigenvectorUnitary), diagonalSpectralProjector,
    Matrix.trace_diagonal, h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  change (∑ i, if h.eigenvalues i = v then (1:ℂ) else 0) =
    ∑ i, if (h.eigenvalues i : ℂ) = (v : ℂ) then (1:ℂ) else 0
  simp

theorem roots_diag (U : U4) (f : Index → ℂ) :
    ((U:M) * Matrix.diagonal f * (U:M)ᴴ).charpoly.roots =
      Finset.univ.val.map f := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, (unitary_eqs U).1, Matrix.one_mul,
    Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

theorem rank_from_diag {A : M} (h : A.IsHermitian) (v : ℝ)
    (U : U4) (f : Index → ℂ) (heq : A = (U:M) * Matrix.diagonal f * (U:M)ᴴ) :
    ((hermitianSpectralProjector h v).rank : ℂ) =
      ∑ i, if f i = v then (1:ℂ) else 0 := by
  rw [rank_from_roots, heq, roots_diag, Multiset.map_map]
  rfl

theorem squared_pairs (a b c d : ℂ)
    (h : a + b + (c + d) = 0)
    (h3 : a*a*a + b*b*b + (c*c*c + d*d*d) = 0) :
    (a*a=b*b ∧ c*c=d*d) ∨ (a*a=c*c ∧ b*b=d*d) ∨ (a*a=d*d ∧ b*b=c*c) := by
  have ht : (a+b)*(a+c)*(b+c) = 0 := by
    linear_combination ((a+b+c)^2 - (a+b+c)*d + d^2)/3 * h - h3 / 3
  rcases mul_eq_zero.mp ht with ht|ht
  · rcases mul_eq_zero.mp ht with hx|hx
    · left
      constructor
      · linear_combination (a-b)*hx
      · linear_combination (c-d)*h - (c-d)*hx
    · right; left
      constructor
      · linear_combination (a-c)*hx
      · linear_combination (b-d)*h - (b-d)*hx
  · right; right
    constructor
    · linear_combination (a-d)*h - (a-d)*ht
    · linear_combination (b-c)*ht

theorem even_count (f : Index → ℂ) (r s v : ℂ)
    (h : (∑ i, f i) = 0) (h3 : (∑ i, f i * f i * f i) = 0) :
    let n := ∑ i, if s - r * (f i * f i) = v then (1:ℂ) else 0
    n = 0 ∨ n = 2 ∨ n = 4 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h h3 ⊢
  rcases squared_pairs _ _ _ _ h h3 with ⟨ha,hb⟩ | ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
    simp only [ha,hb] <;> split_ifs <;> norm_num

theorem gram_diagonal (V : U4) (a b : Fin 4) (hab : a ≠ b) :
    ∃ (U : U4) (f : Index → ℂ) (r : ℂ), (∑ i, f i) = 0 ∧
      (∑ i, f i * f i * f i) = 0 ∧
      sampleLeftGram (defect V a b) =
        (U:M) * Matrix.diagonal (fun i => (8+2*r) - r*(f i*f i)) * (U:M)ᴴ := by
  obtain ⟨H,r,hH,h1,h3,hg⟩ := gram_square V a b hab
  let U : U4 := hH.eigenvectorUnitary
  let f : Index → ℂ := fun i => hH.eigenvalues i
  have hf : H = coordinates U (Matrix.diagonal f) := hH.spectral_theorem
  refine ⟨U,f,r,hH.trace_eq_sum_eigenvalues.symm.trans h1,?_,?_⟩
  · rw [hf, ← coordinate_mul, ← coordinate_mul, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal] at h3
    unfold coordinates adjointAction at h3
    rw [trace_conj _ (unitary_eqs U), Matrix.trace_diagonal] at h3
    exact h3
  · rw [hg,hf,← coordinate_mul, Matrix.diagonal_mul_diagonal]
    have hd : Matrix.diagonal (fun i => (8+2*r) - r*(f i*f i)) =
        (8+2*r) • (1:M) - r • Matrix.diagonal (fun i => f i*f i) := by
      ext i j
      by_cases hx : i=j <;> simp [hx]
    rw [hd]
    simp only [coordinates,adjointAction,Matrix.mul_sub,Matrix.sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,(unitary_eqs U).2]

theorem actual_face_ranks (V : U4) (a b : Fin 4) (hab : a ≠ b) (v : ℝ) :
    let n := (hermitianSpectralProjector
      (sample_left_positive (defect V a b)).isHermitian v).rank
    n = 0 ∨ n = 2 ∨ n = 4 := by
  obtain ⟨U,f,r,h1,h3,hg⟩ := gram_diagonal V a b hab
  have ht := even_count f r (8+2*r) v h1 h3
  have hn := rank_from_diag (sample_left_positive (defect V a b)).isHermitian v U _ hg
  dsimp only at ht ⊢
  rw [← hn] at ht
  exact_mod_cast ht



end
end ActualJointSpectrum
