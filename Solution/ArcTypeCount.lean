module
public import Solution.WindowSymmetry
@[expose] public section

/-!
# Active Gram rows and the D053 retained types

The change from matrix-unit coordinates to normalized Pauli coordinates acts
on superoperators by a single star-algebra equivalence. It carries all three
families of generators and the six defect maps simultaneously.
-/
namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements ParentDerivedFullCarrier ParentDerivedGeneral
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The window coordinate change lifted to operators on matrices. -/
def sectorCoordinates : SourceOperator ≃⋆ₐ[ℂ] BoundaryV2.BoundaryDefect :=
  (Matrix.reindexStarAlgEquiv ℂ ℂ
    (Equiv.prodCongr BoundaryV2.windowIndexEquiv BoundaryV2.windowIndexEquiv)).trans
      (BoundaryV2.signatureFrameConjugation BoundaryV2.windowPauliFrameᴴ
        (BoundaryV2.isMatrixUnitary_adjoint BoundaryV2.windowPauliFrame_unitary))

theorem sectorCoordinates_twoSided (A B : WindowOperator) :
    sectorCoordinates (twoSided A B) =
      BoundaryV2.twoSided (markedPauliCoordinates A) (markedPauliCoordinates B) := by
  let F := BoundaryV2.windowPauliFrameᴴ
  have hF := BoundaryV2.isMatrixUnitary_adjoint BoundaryV2.windowPauliFrame_unitary
  change BoundaryV2.signatureFrameConjugation F hF
    (BoundaryV2.twoSided (windowBoundaryCoordinates A) (windowBoundaryCoordinates B)) =
    BoundaryV2.twoSided (BoundaryV2.adjointAction F (windowBoundaryCoordinates A))
      (BoundaryV2.adjointAction F (windowBoundaryCoordinates B))
  rw [BoundaryV2.signatureFrameConjugation_apply, BoundaryV2.barredUnitary_adjoint]
  simp only [BoundaryV2.barredUnitary, BoundaryV2.twoSided_mul,
    Matrix.conjTranspose_conjTranspose, BoundaryV2.adjointAction, mul_assoc]

theorem sectorCoordinates_barred (U : WindowOperator) :
    sectorCoordinates (barred U) =
      BoundaryV2.barredUnitary (markedPauliCoordinates U) := by
  rw [barred, sectorCoordinates_twoSided, ← Matrix.star_eq_conjTranspose, map_star]
  rfl

private theorem trace_coordinates (X : WindowOperator) :
    Matrix.trace (markedPauliCoordinates X) = Matrix.trace X := by
  simpa only [pairing, map_one, Matrix.conjTranspose_one, Matrix.one_mul] using
    markedPauliCoordinates_pairing (1 : WindowOperator) X

variable (p : Arc) (k : ℕ) (j : Word k)

private theorem face_coordinates (f : ChallengeIV.Face) :
    markedPauliCoordinates (ChallengeIV.faceLeftGram (sourceParent (parent p) (parent_unitary p) k j) f) =
    BoundaryV2.stationaryFaceGram (BoundaryV2.spatialSwapParent (phase p))
      (BoundaryV2.orientedPlaquetteEquiv.symm f) := by
  let V := sourceParent (parent p) (parent_unitary p) k j
  let U : WindowOperator := W V f
  have h : ChallengeIV.faceLeftGram V f =
      (8 : ℂ) • (1 : WindowOperator) - Uᴴ.trace • U - U.trace • Uᴴ :=
    ActualJointSpectrum.gram_formula V f.val.1 f.val.2
  have hs : markedPauliCoordinates (Uᴴ) = (markedPauliCoordinates U)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star]
  rw [BoundaryV2.stationaryFaceGram_formula _ (BoundaryV2.spatialSwapParent_unitary (phase p)),
    ← pauli_face p k j f]
  change markedPauliCoordinates (ChallengeIV.faceLeftGram V f) =
    (8 : ℂ) • (1 : BoundaryV2.BoundaryMatrix) - (markedPauliCoordinates U)ᴴ.trace •
      (markedPauliCoordinates U) - (markedPauliCoordinates U).trace • (markedPauliCoordinates U)ᴴ
  simp only [h, map_sub, map_smul, map_one]
  rw [← trace_coordinates (Uᴴ), ← trace_coordinates U, hs]

private theorem left_coordinates (f : ChallengeIV.Face) :
    sectorCoordinates (leftAction (leftGram (parent p) k j f.val.1 f.val.2)) =
      BoundaryV2.stationaryGramAction (BoundaryV2.spatialSwapParent (phase p))
        (.inl (BoundaryV2.orientedPlaquetteEquiv.symm f)) := by
  rw [leftGram_source _ (parent_unitary p) k j f, leftAction,
    sectorCoordinates_twoSided, face_coordinates, map_one]
  rfl

private theorem right_coordinates (f : ChallengeIV.Face) :
    sectorCoordinates (twoSided (1 : WindowOperator)
      (rightGram (parent p) k j f.val.1 f.val.2)) =
      BoundaryV2.stationaryGramAction (BoundaryV2.spatialSwapParent (phase p))
        (.inr (.inl (BoundaryV2.orientedPlaquetteEquiv.symm f))) := by
  rw [rightGram_source _ (parent_unitary p) k j f, sectorCoordinates_twoSided,
    face_coordinates, map_one]
  rfl

private theorem plaquette_coordinates (f : ChallengeIV.Face) :
    sectorCoordinates (barred (windowPlaquette (parent p) k j f.val.1 f.val.2)) =
      BoundaryV2.stationaryGramAction (BoundaryV2.spatialSwapParent (phase p))
        (.inr (.inr (BoundaryV2.orientedPlaquetteEquiv.symm f))) := by
  rw [sectorCoordinates_barred]
  exact congrArg BoundaryV2.barredUnitary (pauli_face p k j f)

/-- The entire represented sector algebra is carried onto the stationary Gram
algebra, including the oriented plaquette actions. -/
theorem typeAlgebra_coordinates :
    (typeAlgebra (parent p) k j).map sectorCoordinates.toStarAlgHom =
      BoundaryV2.stationaryGramSectorAlgebra (BoundaryV2.spatialSwapParent (phase p)) := by
  rw [typeAlgebra, StarAlgHom.map_adjoin, BoundaryV2.stationaryGramSectorAlgebra]
  congr 1
  ext X
  constructor
  · rintro ⟨Y,⟨a,b,hab,rfl|rfl|rfl⟩,rfl⟩
    · exact ⟨_,(left_coordinates p k j ⟨(a,b),hab⟩).symm⟩
    · exact ⟨_,(right_coordinates p k j ⟨(a,b),hab⟩).symm⟩
    · exact ⟨_,(plaquette_coordinates p k j ⟨(a,b),hab⟩).symm⟩
  · rintro ⟨n|n|n,rfl⟩
    · let f := BoundaryV2.orientedPlaquetteEquiv n
      refine ⟨_,⟨f.val.1,f.val.2,f.property,Or.inl rfl⟩,?_⟩
      rw [StarAlgEquiv.toStarAlgHom_apply, left_coordinates, show f = _ from rfl,
        Equiv.symm_apply_apply]
    · let f := BoundaryV2.orientedPlaquetteEquiv n
      refine ⟨_,⟨f.val.1,f.val.2,f.property,Or.inr (Or.inl rfl)⟩,?_⟩
      rw [StarAlgEquiv.toStarAlgHom_apply, right_coordinates, show f = _ from rfl,
        Equiv.symm_apply_apply]
    · let f := BoundaryV2.orientedPlaquetteEquiv n
      refine ⟨_,⟨f.val.1,f.val.2,f.property,Or.inr (Or.inr rfl)⟩,?_⟩
      rw [StarAlgEquiv.toStarAlgHom_apply, plaquette_coordinates, show f = _ from rfl,
        Equiv.symm_apply_apply]

private theorem central_coordinates (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) :
    IsCentralProjection A P ∧ P ≠ 0 ↔ BoundaryV2.IsCentralSectorProjection
      (A.map sectorCoordinates.toStarAlgHom) (sectorCoordinates P) := by
  let C := sectorCoordinates
  have hstar : C Pᴴ = (C P)ᴴ := map_star C P
  constructor
  · rintro ⟨⟨hm,⟨hs,hi⟩,hc⟩,hn⟩
    refine ⟨⟨P, hm, rfl⟩, hstar.symm.trans (congrArg C hs), ?_, ?_, ?_⟩
    · exact (map_mul C P P).symm.trans (congrArg C hi)
    · intro h
      exact hn (C.injective (h.trans (map_zero C).symm))
    · rintro Y ⟨X,hX,rfl⟩
      change C P * C X = C X * C P
      rw [← map_mul, ← map_mul, hc X hX]
  · intro h
    refine ⟨⟨?_,⟨C.injective (hstar.trans h.selfadjoint),
      C.injective ((map_mul C P P).trans h.idempotent)⟩,?_⟩,?_⟩
    · obtain ⟨X,hX,e⟩ := h.mem
      exact (C.injective e) ▸ hX
    · intro X hX
      apply C.injective
      rw [map_mul, map_mul]
      exact (h.central (C X) ⟨X,hX,rfl⟩).eq
    · intro e
      exact h.nonzero ((congrArg C e).trans (map_zero C))

private theorem minimal_coordinates (A : StarSubalgebra ℂ SourceOperator) (P : SourceOperator) :
    IsMinimalCentral A P ↔ BoundaryV2.IsMinimalCentralSectorProjection
      (A.map sectorCoordinates.toStarAlgHom) (sectorCoordinates P) := by
  let C := sectorCoordinates
  constructor
  · rintro ⟨hc,hn,hm⟩
    refine ⟨(central_coordinates A P).mp ⟨hc,hn⟩,?_⟩
    intro Y hY hmul
    obtain ⟨X,rfl⟩ := sectorCoordinates.surjective Y
    obtain ⟨hx,hne⟩ := (central_coordinates A X).mpr hY
    exact congrArg C ((hm X hx (C.injective ((map_mul C X P).trans hmul))).resolve_left hne)
  · rintro ⟨hc,hm⟩
    obtain ⟨hp,hn⟩ := (central_coordinates A P).mpr hc
    refine ⟨hp,hn,?_⟩
    intro X hX he
    by_cases hz : X = 0
    · exact Or.inl hz
    exact Or.inr (C.injective (hm (C X) ((central_coordinates A X).mp ⟨hX,hz⟩)
      ((map_mul C X P).symm.trans (congrArg C he))))

private theorem defect_coordinates (f : ChallengeIV.Face) :
    sectorCoordinates (faceD (sourceParent (parent p) (parent_unitary p) k j) f) =
      BoundaryV2.stationaryOrientedDefect (BoundaryV2.spatialSwapParent (phase p))
        (BoundaryV2.orientedPlaquetteEquiv.symm f) := by
  change sectorCoordinates (barred (windowPlaquette (parent p) k j f.val.1 f.val.2) - 1) = _
  rw [map_sub, map_one, plaquette_coordinates]
  rfl

private theorem activity_coordinates (P : SourceOperator) :
    active (parent p) k j P ↔ ∃ n, sectorCoordinates P *
      BoundaryV2.stationaryOrientedDefect (BoundaryV2.spatialSwapParent (phase p)) n ≠ 0 := by
  rw [active_faces_source _ (parent_unitary p)]
  constructor
  · rintro ⟨f,h⟩
    refine ⟨BoundaryV2.orientedPlaquetteEquiv.symm f,?_⟩
    rw [← defect_coordinates p k j, ← map_mul]
    intro e
    exact h (sectorCoordinates.injective (e.trans (map_zero sectorCoordinates).symm))
  · rintro ⟨n,h⟩
    refine ⟨BoundaryV2.orientedPlaquetteEquiv n,?_⟩
    intro e
    have h0 := (congrArg sectorCoordinates e).trans (map_zero sectorCoordinates)
    rw [map_mul, defect_coordinates, Equiv.symm_apply_apply] at h0
    exact h h0

theorem retained_iff_activeRow (P : SourceOperator) :
    P ∈ retainedTypes (parent p) k j ↔ sectorCoordinates P ∈ activeRows p := by
  rw [retainedTypes_spec, rows_spec, minimal_coordinates, typeAlgebra_coordinates,
    activity_coordinates]

/-- Every retained type corresponds to exactly one active row, and conversely. -/
def typeAtEquivRows : TypeAt (parent p) k j ≃ ↥(activeRows p) where
  toFun c := ⟨sectorCoordinates c.val, (retained_iff_activeRow p k j c.val).mp c.property⟩
  invFun d := ⟨sectorCoordinates.symm d.val, (retained_iff_activeRow p k j _).mpr
    ((sectorCoordinates.apply_symm_apply d.val).symm ▸ d.property)⟩
  left_inv c := Subtype.ext (sectorCoordinates.symm_apply_apply c.val)
  right_inv d := Subtype.ext (sectorCoordinates.apply_symm_apply d.val)

/-- Cardinality concerns available defect types. It places no positivity
assumption on a state and makes no assertion about occupation. -/
theorem typeAt_count :
    Fintype.card (TypeAt (parent p) k j) = if 2 * r p = 4 then 10 else 12 := by
  rw [Fintype.card_congr (typeAtEquivRows p k j), Fintype.card_coe, count]

theorem level_typeAt_count (c : Level) :
    Fintype.card (TypeAt (parent (atLevel c)) k j) = if c.val = 4 then 10 else 12 := by
  rw [typeAt_count,parameter]

theorem sectorCoordinates_rank (P : SourceOperator) :
    (sectorCoordinates P).rank = P.rank := by
  let e := Equiv.prodCongr BoundaryV2.windowIndexEquiv BoundaryV2.windowIndexEquiv
  let R := Matrix.reindex e e P
  let F := BoundaryV2.barredUnitary BoundaryV2.windowPauliFrameᴴ
  have hF : Fᴴ * F = 1 :=
    (BoundaryV2.barredUnitary_unitary
      (BoundaryV2.isMatrixUnitary_adjoint BoundaryV2.windowPauliFrame_unitary)).1
  have recover : Fᴴ * (F * R * Fᴴ) * F = R := by
    calc
      _ = (Fᴴ * F) * R * (Fᴴ * F) := by simp only [Matrix.mul_assoc]
      _ = R := by rw [hF, one_mul, mul_one]
  change (F * R * Fᴴ).rank = P.rank
  refine Eq.trans ?_ (Matrix.rank_reindex e e P)
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left (F * R) Fᴴ).trans (Matrix.rank_mul_le_right F R)
  · calc
      R.rank = (Fᴴ * (F * R * Fᴴ) * F).rank := congrArg Matrix.rank recover.symm
      _ ≤ (F * R * Fᴴ).rank :=
        (Matrix.rank_mul_le_left (Fᴴ * (F * R * Fᴴ)) F).trans
          (Matrix.rank_mul_le_right Fᴴ (F * R * Fᴴ))

theorem typeAt_generic_rank (h : 2 * r p ≠ 4) (c : TypeAt (parent p) k j) :
    c.val.rank = 1 := by
  rw [← sectorCoordinates_rank c.val]
  exact generic_rank p h _ ((retained_iff_activeRow p k j c.val).mp c.property)

/-- At the endpoint exactly two D053 types have rank two. Every other
retained type has rank one. The two pairs are the two opposite orientations
of (t,z) and (x,y) in the normalized Pauli coordinates. -/
theorem typeAt_peak_ranks (h : 2 * r p = 4) :
    ∃ c d : TypeAt (parent p) k j, c ≠ d ∧ c.val.rank = 2 ∧ d.val.rank = 2 ∧
      sectorCoordinates c.val = BoundaryV2.swapPhaseCellProjector {(0,3),(3,0)} ∧
      sectorCoordinates d.val = BoundaryV2.swapPhaseCellProjector {(1,2),(2,1)} ∧
      ∀ u : TypeAt (parent p) k j, u ≠ c → u ≠ d → u.val.rank = 1 := by
  let A : Finset BoundaryV2.SwapTableCell := {(0,3),(3,0)}
  let B : Finset BoundaryV2.SwapTableCell := {(1,2),(2,1)}
  have ha : BoundaryV2.swapPhaseCellProjector A ∈ activeRows p := by
    simpa [A,paired] using at_peak p h (0,3) (by decide)
  have hb : BoundaryV2.swapPhaseCellProjector B ∈ activeRows p := by
    simpa [B,paired] using at_peak p h (1,2) (by decide)
  let e := typeAtEquivRows p k j
  let c := e.symm ⟨_,ha⟩
  let d := e.symm ⟨_,hb⟩
  have hc : sectorCoordinates c.val = BoundaryV2.swapPhaseCellProjector A :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_,ha⟩)
  have hd : sectorCoordinates d.val = BoundaryV2.swapPhaseCellProjector B :=
    congrArg Subtype.val (e.apply_symm_apply ⟨_,hb⟩)
  refine ⟨c,d,?_,?_,?_,hc,hd,?_⟩
  · intro eq
    have he : A = B := projectors_injective (hc.symm.trans
      ((congrArg (fun x : TypeAt (parent p) k j => sectorCoordinates x.val) eq).trans hd))
    exact (by decide : A ≠ B) he
  · rw [← sectorCoordinates_rank c.val, hc, BoundaryV2.swapPhaseCellProjector_rank]
    decide
  · rw [← sectorCoordinates_rank d.val, hd, BoundaryV2.swapPhaseCellProjector_rank]
    decide
  · intro u huc hud
    rw [← sectorCoordinates_rank u.val]
    rcases doublets p h _ ((retained_iff_activeRow p k j _).mp u.property) with hu|⟨_,hu|hu⟩
    · exact hu
    · exact False.elim (huc (Subtype.ext (sectorCoordinates.injective (hu.trans hc.symm))))
    · exact False.elim (hud (Subtype.ext (sectorCoordinates.injective (hu.trans hd.symm))))

end
end PalomarChallenge.Part9Draft.ArcFamily
