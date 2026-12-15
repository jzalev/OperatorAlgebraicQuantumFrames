module
public import DefectDimension
@[expose] public section
namespace ActualJointSpectrum
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open ChallengeIV BoundaryV2
open scoped BigOperators Matrix ComplexOrder Kronecker

open scoped Classical

/-- A split denotes a nonscalar complete face matrix. The theorem below
identifies this test with a rank-two resolution, with both eigenvalues retained. -/
def splitFace (V : U4) (a b : Fin 4) : Bool :=
  decide (¬ Scalar (sampleLeftGram (defect V a b)))

theorem base_split (V : U4) (a b : Fin 4) :
    splitFace V a b = splitFace V 0 (pauliProductLabel a b) := by
  simp only [splitFace,translate_scalar V a b]

theorem rank_count {A : M} (h : A.IsHermitian) (v : ℝ) :
    (hermitianSpectralProjector h v).rank =
      (Finset.univ.filter (fun i => h.eigenvalues i = v)).card := by
  have he : A = (h.eigenvectorUnitary:M) *
      Matrix.diagonal (fun i => (h.eigenvalues i:ℂ)) * (h.eigenvectorUnitary:M)ᴴ :=
    h.spectral_theorem
  have ht := rank_from_diag h v h.eigenvectorUnitary _ he
  simp only [Complex.ofReal_inj,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one] at ht
  exact_mod_cast ht

theorem rank_full_iff {A : M} (h : A.IsHermitian) (v : ℝ)
    (hv : v ∈ Finset.univ.image h.eigenvalues) :
    (hermitianSpectralProjector h v).rank = 4 ↔ Scalar A := by
  rw [rank_count,show 4 = (Finset.univ : Finset Index).card by simp [Index,WindowIndex],
    Finset.card_filter_eq_iff]
  let U : U4 := h.eigenvectorUnitary
  let f : Index → ℂ := fun i => h.eigenvalues i
  have he : A = coordinates U (Matrix.diagonal f) := h.spectral_theorem
  conv_rhs => rw [he,scalar_conj_iff]
  constructor
  · intro hh
    refine ⟨(v:ℂ),?_⟩
    ext i j
    by_cases hx : i=j <;> simp [hx,f,hh j (Finset.mem_univ j)]
  · rintro ⟨z,hz⟩ i _
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
    have h1 (a : Index) : (h.eigenvalues a:ℂ) = z := by
      simpa [f] using congrArg (fun X : M => X a a) hz
    exact (Complex.ofReal_injective ((h1 i).trans (h1 j).symm)).trans hj

theorem actual_rank_value (V : U4) (a b : Fin 4) (hab : a ≠ b) (v : ℝ)
    (hv : v ∈ Finset.univ.image (sample_left_positive (defect V a b)).isHermitian.eigenvalues) :
    (hermitianSpectralProjector (sample_left_positive (defect V a b)).isHermitian v).rank =
      if splitFace V a b then 2 else 4 := by
  let h := (sample_left_positive (defect V a b)).isHermitian
  have hn : (hermitianSpectralProjector h v).rank ≠ 0 := by
    rw [rank_count]
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp hv
    exact ne_of_gt (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩)
  have hf := rank_full_iff h v hv
  by_cases hs : Scalar (sampleLeftGram (defect V a b))
  · simpa [splitFace,hs] using hf.mpr hs
  · have hh := ((actual_face_ranks V a b hab v).resolve_left hn).resolve_right (mt hf.mp hs)
    simpa [splitFace,hs] using hh

abbrev Mask := Bool × Bool × Bool
def bits (V : U4) : Mask := (splitFace V 0 1, splitFace V 0 2, splitFace V 0 3)
abbrev Data := ℕ × Mask
def profile (V : U4) : Data := (Module.finrank ℂ (hull V), bits V)
def unsplit : Mask := (false,false,false)

def profiles : Finset Data :=
  insert (0,unsplit) (insert (8,unsplit) (Finset.univ.image (fun m : Mask => (16,m))))

theorem split_only_full (V : U4) (h : bits V ≠ unsplit) : hull V = ⊤ := by
  by_contra hn
  have hs : ∀ a b, Scalar (sampleLeftGram (defect V a b)) := by
    by_cases hb : hull V = ⊥
    · exact bottom_scalar V hb
    · exact (proper_summary V hb hn).2.1
  exact h (by simp [bits,splitFace,hs,unsplit])

theorem full_profile (V : U4) (h : hull V = ⊤) : profile V = (16,bits V) := by
  unfold profile
  rw [h,finrank_top,boundaryMatrix_finrank]

theorem upper_bound (V : U4) : profile V ∈ profiles := by
  by_cases ht : hull V = ⊤
  · rw [full_profile V ht]
    simp [profiles]
  have he : bits V = unsplit := by by_contra hn; exact ht (split_only_full V hn)
  by_cases hb : hull V = ⊥
  · simp [profiles,profile,hb,he]
  · simp [profiles,profile,(proper_summary V hb ht).1,he]




end
end ActualJointSpectrum
