module
public import PartIVRectangularDerivativeV2
public import PartIVBridgeV2
@[expose] public section

/-!
# Part IV: the derived rooted rank-(3,2) corner

This module supplies the application bridge omitted by a bare dimension count.
It constructs an explicit linear equivalence between the projector-derived
rooted corner and the complete rectangular matrix space on its three-element
left support and two-element right support.  The general rectangular generator
quotient therefore has real dimension twelve on this actual derived corner.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
open scoped BigOperators Matrix ComplexOrder Pointwise

abbrev RootedSpatialIndex := {i : Fin 4 // i ≠ 0}

abbrev PauliPlusIndex (s : Fin 4) :=
  {j : Fin 4 // pauliFourierCharacter s j = 1}

def rootedRank32EmbedMatrix (s : Fin 4)
    (X : Matrix RootedSpatialIndex (PauliPlusIndex s) ℂ) : BoundaryMatrix :=
  fun i j =>
    if hi : i ≠ 0 then
      if hj : pauliFourierCharacter s j = 1 then
        X ⟨i, hi⟩ ⟨j, hj⟩
      else 0
    else 0

def rootedRank32Embed (s : Fin 4) :
    Matrix RootedSpatialIndex (PauliPlusIndex s) ℂ →ₗ[ℂ] BoundaryMatrix where
  toFun := rootedRank32EmbedMatrix s
  map_add' X Y := by
    ext i j
    by_cases hi : i ≠ 0 <;>
      by_cases hj : pauliFourierCharacter s j = 1 <;>
        simp [rootedRank32EmbedMatrix, hi, hj, Matrix.add_apply]
  map_smul' c X := by
    ext i j
    by_cases hi : i ≠ 0 <;>
      by_cases hj : pauliFourierCharacter s j = 1 <;>
        simp [rootedRank32EmbedMatrix, hi, hj, Matrix.smul_apply]

@[simp]
theorem rootedRank32Embed_apply
    (s : Fin 4) (X : Matrix RootedSpatialIndex (PauliPlusIndex s) ℂ)
    (i j : Fin 4) :
    rootedRank32Embed s X i j = rootedRank32EmbedMatrix s X i j :=
  rfl

def rootedRank32Restrict (s : Fin 4) :
    rootedRank32Corner s →ₗ[ℂ]
      Matrix RootedSpatialIndex (PauliPlusIndex s) ℂ where
  toFun X i j := X.1 i.1 j.1
  map_add' X Y := by rfl
  map_smul' c X := by rfl

@[simp]
theorem rootedRank32Restrict_apply
    (s : Fin 4) (X : rootedRank32Corner s)
    (i : RootedSpatialIndex) (j : PauliPlusIndex s) :
    rootedRank32Restrict s X i j = X.1 i.1 j.1 :=
  rfl

theorem rootedRank32CornerMap_apply_entry
    (s : Fin 4) (X : BoundaryMatrix) (i j : Fin 4) :
    rootedRank32CornerMap s X i j =
      (if i = 0 then 0 else 1) * X i j *
        (if pauliFourierCharacter s j = 1 then 1 else 0) := by
  simp [rootedRank32CornerMap, rootedSpatialProjector,
    pauliCharacterPlusProjector, Matrix.diagonal_mul, Matrix.mul_diagonal]

theorem rootedRank32CornerMap_idempotent (s : Fin 4) :
    (rootedRank32CornerMap s).comp (rootedRank32CornerMap s) =
      rootedRank32CornerMap s := by
  apply LinearMap.ext
  intro X
  ext i j
  rw [LinearMap.comp_apply]
  simp only [rootedRank32CornerMap_apply_entry]
  by_cases hi : i = 0 <;>
    by_cases hj : pauliFourierCharacter s j = 1 <;>
      simp [hi, hj]

theorem rootedRank32CornerMap_embed
    (s : Fin 4)
    (X : Matrix RootedSpatialIndex (PauliPlusIndex s) ℂ) :
    rootedRank32CornerMap s (rootedRank32Embed s X) =
      rootedRank32Embed s X := by
  ext i j
  rw [rootedRank32CornerMap_apply_entry]
  by_cases hi : i = 0
  · simp [rootedRank32EmbedMatrix, hi]
  · by_cases hj : pauliFourierCharacter s j = 1
    · simp [rootedRank32EmbedMatrix, hi, hj]
    · simp [rootedRank32EmbedMatrix, hi, hj]

def rootedRank32EmbedToCorner (s : Fin 4) :
    Matrix RootedSpatialIndex (PauliPlusIndex s) ℂ →ₗ[ℂ]
      rootedRank32Corner s :=
  (rootedRank32Embed s).codRestrict (rootedRank32Corner s) (fun X => by
    rw [← rootedRank32CornerMap_range s]
    exact ⟨rootedRank32Embed s X, rootedRank32CornerMap_embed s X⟩)

theorem rootedRank32Restrict_embed
    (s : Fin 4)
    (X : Matrix RootedSpatialIndex (PauliPlusIndex s) ℂ) :
    rootedRank32Restrict s (rootedRank32EmbedToCorner s X) = X := by
  ext i j
  change (rootedRank32Embed s X) i.1 j.1 = X i j
  simp [rootedRank32EmbedMatrix, i.property, j.property]

theorem rootedRank32Embed_restrict
    (s : Fin 4) (X : rootedRank32Corner s) :
    rootedRank32EmbedToCorner s (rootedRank32Restrict s X) = X := by
  apply Subtype.ext
  have hmem : (X : BoundaryMatrix) ∈ LinearMap.range (rootedRank32CornerMap s) := by
    rw [rootedRank32CornerMap_range s]
    exact X.property
  obtain ⟨Y, hY⟩ := hmem
  have hfixed : rootedRank32CornerMap s (X : BoundaryMatrix) = X := by
    rw [← hY, ← LinearMap.comp_apply,
      rootedRank32CornerMap_idempotent, hY]
  ext i j
  by_cases hi : i = 0
  · have hentry := congrArg (fun Z : BoundaryMatrix => Z i j) hfixed
    rw [rootedRank32CornerMap_apply_entry] at hentry
    change rootedRank32EmbedMatrix s (rootedRank32Restrict s X) i j = X.1 i j
    simpa [rootedRank32EmbedMatrix, hi] using hentry
  · by_cases hj : pauliFourierCharacter s j = 1
    · change rootedRank32EmbedMatrix s (rootedRank32Restrict s X) i j = X.1 i j
      simp [rootedRank32EmbedMatrix, hi, hj]
    · have hentry := congrArg (fun Z : BoundaryMatrix => Z i j) hfixed
      rw [rootedRank32CornerMap_apply_entry] at hentry
      change rootedRank32EmbedMatrix s (rootedRank32Restrict s X) i j = X.1 i j
      simpa [rootedRank32EmbedMatrix, hi, hj] using hentry

def rootedRank32MatrixEquivCorner (s : Fin 4) :
    Matrix RootedSpatialIndex (PauliPlusIndex s) ℂ ≃ₗ[ℂ]
      rootedRank32Corner s where
  toLinearMap := rootedRank32EmbedToCorner s
  invFun := rootedRank32Restrict s
  left_inv := rootedRank32Restrict_embed s
  right_inv := rootedRank32Embed_restrict s

theorem rootedSpatialIndex_card : Fintype.card RootedSpatialIndex = 3 := by
  simp [Fintype.card_subtype_compl]

theorem rootedRank32GeneratorQuotient_finrank
    (s : Fin 4) (hs : s ≠ 0) :
    Module.finrank ℝ
        ((selfAdjoint (Matrix RootedSpatialIndex RootedSpatialIndex ℂ) ×
            selfAdjoint (Matrix (PauliPlusIndex s) (PauliPlusIndex s) ℂ)) ⧸
          commonScalarGeneratorSubmodule
            (L := RootedSpatialIndex) (R := PauliPlusIndex s)) = 12 := by
  let _ : Nonempty RootedSpatialIndex := ⟨⟨1, by decide⟩⟩
  rw [finrank_rectangularGeneratorQuotient,
    rootedSpatialIndex_card, pauliCharacterPlusSupport_card s hs]




end
end BoundaryV2
