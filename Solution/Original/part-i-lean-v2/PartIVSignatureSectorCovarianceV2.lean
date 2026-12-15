module
public import PartIVSignatureMultiplicityV2
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
@[expose] public section

/-! # Common-frame and adjoint transport of the signature transition algebra

All statements hold for the represented signature resolutions. The frame
comparison makes the transport of each underlying projector explicit.
Adjunction exchanges the left and right resolutions and acts
conjugate-linearly on the represented algebra.
-/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix Kronecker BigOperators

variable {L R ResolutionPair Plaquette : Type*}
variable [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

abbrev WindowAction := Superoperator (Fin 4)

/-- Conjugation of a superoperator by the actual common-frame action. -/
def signatureFrameConjugation (F : BoundaryMatrix) (hF : IsMatrixUnitary F) :
    WindowAction ≃⋆ₐ[ℂ] WindowAction :=
  Unitary.conjStarAlgAut ℂ WindowAction
    ⟨barredUnitary F, by
      rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
      exact barredUnitary_unitary hF⟩

theorem signatureFrameConjugation_apply (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (D : WindowAction) :
    signatureFrameConjugation F hF D = barredUnitary F * D * (barredUnitary F)ᴴ := by
  rw [signatureFrameConjugation, Unitary.conjStarAlgAut_apply]
  rfl

theorem signatureFrameConjugation_corner (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (PL PL' : ProjectionResolution L (Fin 4)) (PR PR' : ProjectionResolution R (Fin 4))
    (i : L) (n : R)
    (hL : PL'.proj i = adjointAction F (PL.proj i))
    (hR : PR'.proj n = adjointAction F (PR.proj n)) :
    signatureFrameConjugation F hF (cornerProjection PL PR i n) =
      cornerProjection PL' PR' i n := by
  rw [signatureFrameConjugation_apply, barredUnitary_adjoint]
  simp only [cornerProjection, barredUnitary, twoSided_mul, Matrix.conjTranspose_conjTranspose,
    hL, hR, adjointAction, Matrix.mul_assoc]

theorem signatureFrameConjugation_plaquette (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (W : BoundaryMatrix) :
    signatureFrameConjugation F hF (barredUnitary W) =
      barredUnitary (adjointAction F W) := by
  rw [signatureFrameConjugation_apply, barredUnitary_adjoint, barredUnitary_mul,
    barredUnitary_mul, adjointAction]

theorem signatureFrameConjugation_central_iff (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (A : StarSubalgebra ℂ WindowAction) (P : WindowAction) :
    (∀ X ∈ A.map (signatureFrameConjugation F hF).toStarAlgHom,
        Commute (signatureFrameConjugation F hF P) X) ↔
      (∀ X ∈ A, Commute P X) := by
  let φ := signatureFrameConjugation F hF
  constructor
  · intro h X hX
    have hc : Commute (φ P) (φ X) := h _ ⟨X, hX, rfl⟩
    change P * X = X * P
    have heq : φ (P * X) = φ (X * P) := by
      simpa only [map_mul] using hc.eq
    exact φ.injective heq
  · intro h X hX
    rcases hX with ⟨Y, hY, rfl⟩
    change φ P * φ Y = φ Y * φ P
    simpa only [map_mul] using congrArg φ (h Y hY).eq

theorem signatureFrameConjugation_transition (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (PL PL' : ProjectionResolution L (Fin 4)) (PR PR' : ProjectionResolution R (Fin 4))
    (hL : ∀ i, PL'.proj i = adjointAction F (PL.proj i))
    (hR : ∀ n, PR'.proj n = adjointAction F (PR.proj n))
    (D : WindowAction) (a b : L × R) :
    signatureFrameConjugation F hF (signatureDefectBlock PL PR D a b) =
      signatureDefectBlock PL' PR' (signatureFrameConjugation F hF D) a b := by
  simp only [signatureDefectBlock, map_mul,
    signatureFrameConjugation_corner F hF PL PL' PR PR' _ _ (hL _) (hR _)]

theorem signatureTransitionAlgebra_reframe (F : BoundaryMatrix) (hF : IsMatrixUnitary F)
    (PL PL' : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR PR' : ResolutionPair → ProjectionResolution R (Fin 4))
    (hL : ∀ r i, (PL' r).proj i = adjointAction F ((PL r).proj i))
    (hR : ∀ r n, (PR' r).proj n = adjointAction F ((PR r).proj n))
    (W : Plaquette → BoundaryMatrix) :
    (signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p))).map
        (signatureFrameConjugation F hF).toStarAlgHom =
      signatureTransitionAlgebra PL' PR' (fun p => barredUnitary (adjointAction F (W p))) := by
  have hcorner (r : ResolutionPair) (a : L × R) :
      signatureFrameConjugation F hF (cornerProjection (PL r) (PR r) a.1 a.2) =
        cornerProjection (PL' r) (PR' r) a.1 a.2 :=
    signatureFrameConjugation_corner F hF _ _ _ _ _ _ (hL _ _) (hR _ _)
  have htransition (r : ResolutionPair) (p : Plaquette) (a b : L × R) :
      signatureFrameConjugation F hF
        (signatureDefectBlock (PL r) (PR r) (barredUnitary (W p) - 1) a b) =
        signatureDefectBlock (PL' r) (PR' r)
          (barredUnitary (adjointAction F (W p)) - 1) a b := by
    rw [signatureFrameConjugation_transition F hF _ _ _ _ (hL r) (hR r),
      map_sub, map_one, signatureFrameConjugation_plaquette]
  simp only [signatureTransitionAlgebra, StarAlgHom.map_adjoin]
  congr 1
  ext X
  constructor
  · rintro ⟨Y, (⟨r, a, rfl⟩ | ⟨r, p, a, b, rfl⟩), rfl⟩
    · exact Or.inl ⟨r, a, (hcorner r a)⟩
    · exact Or.inr ⟨r, p, a, b, htransition r p a b⟩
  · rintro (⟨r, a, rfl⟩ | ⟨r, p, a, b, rfl⟩)
    · exact ⟨_, Or.inl ⟨r, a, rfl⟩, hcorner r a⟩
    · exact ⟨_, Or.inr ⟨r, p, a, b, rfl⟩, htransition r p a b⟩

/-- The matrix of `J ∘ D ∘ J` where `J[X] = Xᴴ`. The swap on the
matrix-unit indices is accompanied by complex conjugation of coefficients. -/
def signatureAdjunction (D : WindowAction) : WindowAction :=
  (starRingEnd ℂ).mapMatrix (Matrix.reindexRingEquiv ℂ (Equiv.prodComm (Fin 4) (Fin 4)) D)

theorem signatureAdjunction_entry (D : WindowAction) (a b c d : Fin 4) :
    signatureAdjunction D (a,b) (c,d) = star (D (b,a) (d,c)) :=
  rfl

theorem signatureAdjunction_act (D : WindowAction) (X : BoundaryMatrix) :
    act (signatureAdjunction D) X = (act D Xᴴ)ᴴ := by
  ext a b
  simp only [act, Matrix.mulVec, dotProduct, vec, Matrix.conjTranspose_apply,
    star_sum, star_mul, star_star]
  apply Fintype.sum_equiv (Equiv.prodComm (Fin 4) (Fin 4))
  rintro ⟨i,j⟩
  simp [signatureAdjunction_entry, mul_comm]

@[simp] theorem signatureAdjunction_involutive (D : WindowAction) :
    signatureAdjunction (signatureAdjunction D) = D := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [signatureAdjunction_entry, star_star]

theorem signatureAdjunction_add (A B : WindowAction) :
    signatureAdjunction (A + B) = signatureAdjunction A + signatureAdjunction B := by
  simp only [signatureAdjunction, map_add]

theorem signatureAdjunction_mul (A B : WindowAction) :
    signatureAdjunction (A * B) = signatureAdjunction A * signatureAdjunction B := by
  simp only [signatureAdjunction, map_mul]

theorem signatureAdjunction_sub (A B : WindowAction) :
    signatureAdjunction (A - B) = signatureAdjunction A - signatureAdjunction B := by
  simp only [signatureAdjunction, map_sub]

@[simp] theorem signatureAdjunction_one :
    signatureAdjunction (1 : WindowAction) = 1 := by
  simp only [signatureAdjunction, map_one]

@[simp] theorem signatureAdjunction_zero :
    signatureAdjunction (0 : WindowAction) = 0 := by
  simp only [signatureAdjunction, map_zero]

theorem signatureAdjunction_star (D : WindowAction) :
    signatureAdjunction (star D) = star (signatureAdjunction D) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  rfl

private theorem signatureAdjunction_algebraMap (c : ℂ) :
    signatureAdjunction (algebraMap ℂ WindowAction c) = algebraMap ℂ WindowAction (star c) := by
  ext ⟨a,b⟩ ⟨c',d⟩
  by_cases ha : a = c' <;> by_cases hb : b = d <;>
    simp [signatureAdjunction_entry, Matrix.algebraMap_matrix_apply, Prod.ext_iff, ha, hb]

theorem signatureAdjunction_twoSided (A B : BoundaryMatrix) :
    signatureAdjunction (twoSided A B) = twoSided Bᴴ Aᴴ := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [signatureAdjunction_entry, twoSided, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.conjTranspose_apply, star_mul, mul_comm]

theorem signatureAdjunction_corner (PL : ProjectionResolution L (Fin 4))
    (PR : ProjectionResolution R (Fin 4)) (i : L) (n : R) :
    signatureAdjunction (cornerProjection PL PR i n) = cornerProjection PR PL n i := by
  rw [cornerProjection, signatureAdjunction_twoSided, PL.selfadjoint, PR.selfadjoint]
  rfl

@[simp] theorem signatureAdjunction_plaquette (W : BoundaryMatrix) :
    signatureAdjunction (barredUnitary W) = barredUnitary W := by
  rw [barredUnitary, signatureAdjunction_twoSided, Matrix.conjTranspose_conjTranspose]

theorem signatureAdjunction_transition (PL : ProjectionResolution L (Fin 4))
    (PR : ProjectionResolution R (Fin 4)) (D : WindowAction) (a b : L × R) :
    signatureAdjunction (signatureDefectBlock PL PR D a b) =
      signatureDefectBlock PR PL (signatureAdjunction D) (a.2,a.1) (b.2,b.1) := by
  simp only [signatureDefectBlock, signatureAdjunction_mul, signatureAdjunction_corner]

private theorem signatureAdjunction_mem_swapped (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4)) (W : Plaquette → BoundaryMatrix)
    (Y : WindowAction)
    (hY : Y ∈ signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p))) :
    signatureAdjunction Y ∈ signatureTransitionAlgebra PR PL (fun p => barredUnitary (W p)) := by
  unfold signatureTransitionAlgebra at hY ⊢
  induction hY using StarAlgebra.adjoin_induction with
  | mem X hX =>
    rcases hX with ⟨r, ⟨i,n⟩, rfl⟩ | ⟨r, p, ⟨i,n⟩, ⟨i',n'⟩, rfl⟩
    · rw [signatureAdjunction_corner]
      exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨r, (n,i), rfl⟩)
    · rw [signatureAdjunction_transition, signatureAdjunction_sub, signatureAdjunction_plaquette,
        signatureAdjunction_one]
      exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨r, p, (n,i), (n',i'), rfl⟩)
  | algebraMap c => rw [signatureAdjunction_algebraMap]; exact algebraMap_mem _ _
  | add X Y hX hY ihX ihY => rw [signatureAdjunction_add]; exact add_mem ihX ihY
  | mul X Y hX hY ihX ihY => rw [signatureAdjunction_mul]; exact mul_mem ihX ihY
  | star X hX ihX => rw [signatureAdjunction_star]; exact star_mem ihX

/-- The adjoint map exchanges the represented left and right resolutions.
Reversing the plaquette orientation separately takes its operator adjoint. -/
theorem signatureAdjunction_mem_iff (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4)) (W : Plaquette → BoundaryMatrix)
    (Y : WindowAction) :
    signatureAdjunction Y ∈ signatureTransitionAlgebra PR PL (fun p => barredUnitary (W p)) ↔
      Y ∈ signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)) := by
  constructor
  · intro h
    simpa only [signatureAdjunction_involutive] using
      signatureAdjunction_mem_swapped PR PL W (signatureAdjunction Y) h
  · exact signatureAdjunction_mem_swapped PL PR W Y

theorem signatureTransitionAlgebra_reverse_plaquettes
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4)) (W : Plaquette → BoundaryMatrix)
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1) :
    signatureTransitionAlgebra PL PR (fun p => barredUnitary ((W p)ᴴ)) =
      signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)) := by
  rw [signatureTransitionAlgebra_eq_adjoin _ _ _ r hL hR,
    signatureTransitionAlgebra_eq_adjoin _ _ _ r hL hR]
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    rintro X (hX | ⟨p, rfl⟩)
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl hX)
    · change barredUnitary ((W p)ᴴ) ∈ _
      rw [← barredUnitary_adjoint, ← Matrix.star_eq_conjTranspose]
      exact star_mem (StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p, rfl⟩))
  · apply StarAlgebra.adjoin_le
    rintro X (hX | ⟨p, rfl⟩)
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl hX)
    · have hp := StarAlgebra.mem_adjoin_of_mem ℂ
        (s := signatureCornerProjectors PL PR ∪ Set.range (fun p => barredUnitary ((W p)ᴴ)))
        (Or.inr ⟨p, rfl⟩)
      have h := star_mem hp
      rwa [Matrix.star_eq_conjTranspose, barredUnitary_adjoint, Matrix.conjTranspose_conjTranspose]
        at h

/-- Adjunction relates the original and reversed ordered comparisons
with the right and left resolutions exchanged. -/
theorem signatureAdjunction_reversed_mem_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4)) (W : Plaquette → BoundaryMatrix)
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1)
    (Y : WindowAction) :
    signatureAdjunction Y ∈ signatureTransitionAlgebra PR PL
        (fun p => barredUnitary ((W p)ᴴ)) ↔
      Y ∈ signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)) := by
  rw [signatureTransitionAlgebra_reverse_plaquettes PR PL W r hR hL]
  exact signatureAdjunction_mem_iff PL PR W Y

theorem signatureAdjunction_commute_iff (P Q : WindowAction) :
    Commute (signatureAdjunction P) (signatureAdjunction Q) ↔ Commute P Q := by
  constructor
  · intro h
    have heq := congrArg signatureAdjunction h.eq
    change P * Q = Q * P
    simpa only [signatureAdjunction_mul, signatureAdjunction_involutive] using heq
  · intro h
    have heq := congrArg signatureAdjunction h.eq
    change signatureAdjunction P * signatureAdjunction Q =
      signatureAdjunction Q * signatureAdjunction P
    simpa only [signatureAdjunction_mul] using heq

theorem signatureAdjunction_central_iff
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4)) (W : Plaquette → BoundaryMatrix)
    (P : WindowAction) :
    (∀ Y ∈ signatureTransitionAlgebra PR PL (fun p => barredUnitary (W p)),
        Commute (signatureAdjunction P) Y) ↔
    (∀ Y ∈ signatureTransitionAlgebra PL PR (fun p => barredUnitary (W p)),
        Commute P Y) := by
  constructor
  · intro h Y hY
    exact (signatureAdjunction_commute_iff P Y).mp
      (h _ ((signatureAdjunction_mem_iff PL PR W Y).mpr hY))
  · intro h Y hY
    have hm := (signatureAdjunction_mem_iff PR PL W Y).mpr hY
    have hc := (signatureAdjunction_commute_iff P (signatureAdjunction Y)).mpr (h _ hm)
    simpa only [signatureAdjunction_involutive] using hc

theorem signatureAdjunction_orthogonal_iff (P Q : WindowAction) :
    signatureAdjunction P * signatureAdjunction Q = 0 ↔ P * Q = 0 := by
  constructor
  · intro h
    have heq := congrArg signatureAdjunction h
    simpa only [signatureAdjunction_mul, signatureAdjunction_involutive,
      signatureAdjunction_zero] using heq
  · intro h
    have heq := congrArg signatureAdjunction h
    simpa only [signatureAdjunction_mul, signatureAdjunction_zero] using heq

theorem signatureAdjunction_projection (P : WindowAction)
    (hP : Pᴴ = P) (hPP : P * P = P) :
    (signatureAdjunction P)ᴴ = signatureAdjunction P ∧
      signatureAdjunction P * signatureAdjunction P = signatureAdjunction P := by
  constructor
  · rw [← Matrix.star_eq_conjTranspose, ← signatureAdjunction_star,
      Matrix.star_eq_conjTranspose, hP]
  · rw [← signatureAdjunction_mul, hPP]











end
end BoundaryV2
