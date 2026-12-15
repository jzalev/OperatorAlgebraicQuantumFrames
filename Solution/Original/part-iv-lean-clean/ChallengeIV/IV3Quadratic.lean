module
public import ChallengeIV.IV1Fixed
public import ChallengeIV.Spectral
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open BoundaryV2
open scoped BigOperators Matrix ComplexOrder
def spatialPauliEmbedding : Matrix WindowIndex (Fin 3) ℂ :=
  fun α g => ((Real.sqrt 2 : ℂ)⁻¹) * vec (spatialPauli g) α

theorem spatialPauliEmbedding_isometry :
    spatialPauliEmbeddingᴴ * spatialPauliEmbedding = 1 := by
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
  have hsqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
  ext g h
  fin_cases g <;> fin_cases h <;>
    norm_num [spatialPauliEmbedding, spatialPauli, pauli, vec,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, Real.sq_sqrt] <;>
    field_simp <;>
    simp [hsqrt_sq] <;>
    norm_num


abbrev Face := {p : Fin 4 × Fin 4 // p.1 < p.2}
abbrev SampleIndex := Face × (Index × Index)

theorem face_count : Fintype.card Face = 6 := by decide

def selectedSamples (V : U4) (P : EndM) (s : SampleIndex) : M :=
  act P (act (defect V s.1.val.1 s.1.val.2) (E s.2.1 s.2.2))

def spatialQuadratic (V : U4) (P : EndM) : Operator (Fin 3) :=
  spatialPauliEmbeddingᴴ * quadraticDefectMatrix (selectedSamples V P) * spatialPauliEmbedding

theorem spatialQuadratic_pos (V : U4) (P : EndM) :
    (spatialQuadratic V P).PosSemidef :=
  (quadraticDefectMatrix_posSemidef _).conjTranspose_mul_mul_same _

theorem actual_three_roots (V : U4) (P : EndM) :
    (spatialQuadratic V P).charpoly.roots =
      Multiset.map (RCLike.ofReal ∘ (spatialQuadratic_pos V P).isHermitian.eigenvalues)
        Finset.univ.val :=
  (spatialQuadratic_pos V P).isHermitian.roots_charpoly_eq_eigenvalues

theorem actual_root_count (V : U4) (P : EndM) :
    (spatialQuadratic V P).charpoly.roots.card = 3 :=
  three_dimensional_characteristic_root_count _

theorem actual_roots_nonnegative (V : U4) (P : EndM) (g : Fin 3) :
    0 ≤ (spatialQuadratic_pos V P).isHermitian.eigenvalues g :=
  (spatialQuadratic_pos V P).eigenvalues_nonneg g

def selfAdjointSample (X : M) : Operator (Index ⊕ Index) := Matrix.fromBlocks 0 X Xᴴ 0

theorem sample_square (X : M) :
    selfAdjointSample X * selfAdjointSample X = Matrix.fromBlocks (X*Xᴴ) 0 0 (Xᴴ*X) := by
  simp [selfAdjointSample, Matrix.fromBlocks_multiply]

theorem sample_selfadjoint (X : M) : (selfAdjointSample X)ᴴ = selfAdjointSample X := by
  simp [selfAdjointSample, Matrix.fromBlocks_conjTranspose]

theorem sample_square_positive (X : M) :
    (selfAdjointSample X * selfAdjointSample X).PosSemidef := by
  simpa only [sample_selfadjoint X] using
    Matrix.posSemidef_conjTranspose_mul_self (selfAdjointSample X)

def linkingQuadratic (V : U4) (P : EndM) : Operator (Index ⊕ Index) :=
  ∑ s : SampleIndex, selfAdjointSample (selectedSamples V P s) * selfAdjointSample (selectedSamples V P s)

theorem linkingQuadratic_positive (V : U4) (P : EndM) : (linkingQuadratic V P).PosSemidef := by
  apply Matrix.posSemidef_sum
  intro s _
  exact sample_square_positive _

theorem linkingQuadratic_blocks (V : U4) (P : EndM) :
    linkingQuadratic V P = Matrix.fromBlocks
      (∑ s, selectedSamples V P s * (selectedSamples V P s)ᴴ) 0 0
      (∑ s, (selectedSamples V P s)ᴴ * selectedSamples V P s) := by
  simp only [linkingQuadratic, sample_square]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp

end
end ChallengeIV
