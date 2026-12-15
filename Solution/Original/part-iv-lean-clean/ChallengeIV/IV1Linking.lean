module
public import ChallengeIV.IV1Fixed
public import Mathlib.Algebra.Star.NonUnitalSubalgebra
@[expose] public section
namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped Matrix
abbrev DefectLinkMatrix := Operator (Index ⊕ Index)

def linkUpper : M →ₗ[ℂ] DefectLinkMatrix where
  toFun X := Matrix.fromBlocks 0 X 0 0
  map_add' X Y := by simp [Matrix.fromBlocks_add]
  map_smul' r X := by simp [Matrix.fromBlocks_smul]

private def linkLeft (A : M) : DefectLinkMatrix :=
  Matrix.fromBlocks A 0 0 0

private def linkRight (B : M) : DefectLinkMatrix :=
  Matrix.fromBlocks 0 0 0 B

/-- The four blocks determined by a ternary-closed defect space. -/
def defectLinkingAlgebra (E : Submodule ℂ M) (hE : IsTernaryClosed E) :
    NonUnitalStarSubalgebra ℂ DefectLinkMatrix where
  carrier := {Z | ∃ A X Y B : M,
    A ∈ leftAlgebraSpace E ∧ X ∈ E ∧ Y ∈ E ∧ B ∈ rightAlgebraSpace E ∧
      Z = Matrix.fromBlocks A X Yᴴ B}
  zero_mem' := ⟨0, 0, 0, 0, zero_mem _, zero_mem _, zero_mem _, zero_mem _, by simp⟩
  add_mem' := by
    rintro M N ⟨A, X, Y, B, hA, hX, hY, hB, rfl⟩ ⟨C, U, V, D, hC, hU, hV, hD, rfl⟩
    exact ⟨A + C, X + U, Y + V, B + D, add_mem hA hC, add_mem hX hU,
      add_mem hY hV, add_mem hB hD, by rw [Matrix.fromBlocks_add, Matrix.conjTranspose_add]⟩
  smul_mem' := by
    rintro r M ⟨A, X, Y, B, hA, hX, hY, hB, rfl⟩
    exact ⟨r • A, r • X, star r • Y, r • B, (leftAlgebraSpace E).smul_mem r hA,
      E.smul_mem r hX, E.smul_mem (star r) hY, (rightAlgebraSpace E).smul_mem r hB,
      by simp [Matrix.fromBlocks_smul, Matrix.conjTranspose_smul]⟩
  star_mem' := by
    rintro M ⟨A, X, Y, B, hA, hX, hY, hB, rfl⟩
    refine ⟨Aᴴ, Y, X, Bᴴ, leftAlgebraSpace_star_closed E hA, hY, hX,
      rightAlgebraSpace_star_closed E hB, ?_⟩
    change (Matrix.fromBlocks A X Yᴴ B)ᴴ = _
    simp [Matrix.fromBlocks_conjTranspose]
  mul_mem' := by
    rintro M N ⟨A, X, Y, B, hA, hX, hY, hB, rfl⟩ ⟨C, U, V, D, hC, hU, hV, hD, rfl⟩
    refine ⟨A * C + X * Vᴴ, A * U + X * D, Cᴴ * Y + V * Bᴴ, Yᴴ * U + B * D,
      ?_, ?_, ?_, ?_, ?_⟩
    · exact add_mem (leftAlgebraSpace_mul_closed E hE hA hC)
        (Submodule.subset_span ⟨X, hX, V, hV, rfl⟩)
    · exact add_mem (leftAlgebraSpace_smul_defect E hE hA hU)
        (defect_smul_rightAlgebraSpace E hE hX hD)
    · exact add_mem (leftAlgebraSpace_smul_defect E hE (leftAlgebraSpace_star_closed E hC) hY)
        (defect_smul_rightAlgebraSpace E hE hV (rightAlgebraSpace_star_closed E hB))
    · exact add_mem (Submodule.subset_span ⟨Y, hY, U, hU, rfl⟩)
        (rightAlgebraSpace_mul_closed E hE hB hD)
    · rw [Matrix.fromBlocks_multiply, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_conjTranspose]

/-- Generate the algebra directly from the outputs of the six actual
defect actions in the common window representation. -/
def stationaryLinkedDefects (V : U4) : NonUnitalStarSubalgebra ℂ DefectLinkMatrix :=
  NonUnitalStarAlgebra.adjoin ℂ (linkUpper '' defectImages (allDefects V))

/-- The stationary defect insertions generate exactly the full linking
algebra. No left or right projector resolution enters the statement. -/
theorem stationaryLinkedDefects_eq_linking (V : U4) :
    stationaryLinkedDefects V = defectLinkingAlgebra (completeDefectBimodule (allDefects V))
      (completeDefectBimodule_closed (allDefects V)) := by
  let E := completeDefectBimodule (allDefects V)
  let G := stationaryLinkedDefects V
  let U := G.toNonUnitalSubalgebra.toSubmodule.comap linkUpper
  have hU : E ≤ U := by
    apply ternaryHull_minimal
    · apply Submodule.span_le.mpr
      intro X hX
      change linkUpper X ∈ G
      exact NonUnitalStarAlgebra.mem_adjoin_of_mem ℂ ⟨X, hX, rfl⟩
    · intro X Y Z hX hY hZ
      change linkUpper (X * Yᴴ * Z) ∈ G
      have hm := G.mul_mem (G.mul_mem hX (star_mem (s := G) hY)) hZ
      simpa [linkUpper, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply] using hm
  have left_mem (A : M) (hA : A ∈ leftAlgebraSpace E) : linkLeft A ∈ G := by
    refine Submodule.span_induction (p := fun A _ => linkLeft A ∈ G) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨X, hX, Y, hY, rfl⟩
      have hm := G.mul_mem (hU hX) (star_mem (s := G) (hU hY))
      simpa [linkUpper, linkLeft, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply] using hm
    · simp [linkLeft]
    · intro A B _ _ hA hB
      simpa [linkLeft, Matrix.fromBlocks_add] using G.add_mem hA hB
    · intro r A _ hA
      simpa [linkLeft, Matrix.fromBlocks_smul] using G.smul_mem r hA
  have right_mem (B : M) (hB : B ∈ rightAlgebraSpace E) : linkRight B ∈ G := by
    refine Submodule.span_induction (p := fun B _ => linkRight B ∈ G) ?_ ?_ ?_ ?_ hB
    · rintro _ ⟨X, hX, Y, hY, rfl⟩
      have hm := G.mul_mem (star_mem (s := G) (hU hX)) (hU hY)
      simpa [linkUpper, linkRight, Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose,
        Matrix.fromBlocks_multiply] using hm
    · simp [linkRight]
    · intro A B _ _ hA hB
      simpa [linkRight, Matrix.fromBlocks_add] using G.add_mem hA hB
    · intro r A _ hA
      simpa [linkRight, Matrix.fromBlocks_smul] using G.smul_mem r hA
  apply le_antisymm
  · apply NonUnitalStarAlgebra.adjoin_le
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨0, X, 0, 0, zero_mem _, defectSeed_le_completeDefectBimodule _ (Submodule.subset_span hX),
      zero_mem _, zero_mem _, by simp [linkUpper]⟩
  · rintro M ⟨A, X, Y, B, hA, hX, hY, hB, rfl⟩
    have hm := G.add_mem (G.add_mem (G.add_mem (left_mem A hA) (hU hX)) (star_mem (s := G) (hU hY)))
      (right_mem B hB)
    simpa [linkLeft, linkRight, linkUpper, Matrix.star_eq_conjTranspose,
      Matrix.fromBlocks_add, Matrix.fromBlocks_conjTranspose] using hm


end
end ChallengeIV
