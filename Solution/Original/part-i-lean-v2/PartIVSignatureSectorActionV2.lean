module
public import PartIVSignatureMultiplicityV2
public import PartIVRootedSwapEnumerationV2
@[expose] public section

/-! # IV.2(iv–v) · Marked corners and the maps between them -/

namespace BoundaryV2
noncomputable section
set_option autoImplicit false
open scoped Matrix

private theorem act_comp (A B : Superoperator (Fin 4)) (X : BoundaryMatrix) :
    act (A * B) X = act A (act B X) := by
  ext i j
  change ((A * B) *ᵥ vec X) (i, j) = (A *ᵥ vec (act B X)) (i, j)
  rw [vec_act, Matrix.mulVec_mulVec]

private theorem act_ext {A B : Superoperator (Fin 4)}
    (h : ∀ X, act A X = act B X) : A = B := by
  apply Matrix.ext_of_mulVec_single
  rintro ⟨i, j⟩
  have hv : vec (E i j) = Pi.single (i, j) 1 := by
    funext p
    rcases p with ⟨a, b⟩
    have hEq : (i = a ∧ j = b) ↔ (a = i ∧ b = j) :=
      ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩
    simp [vec, E, Matrix.single_apply, Pi.single_apply, Prod.mk.injEq, hEq]
  simpa only [vec_act, hv] using congrArg vec (h (E i j))

/-- A sector projector in the algebra of signature projectors and transitions. -/
structure IsCentralSectorProjection (A : StarSubalgebra ℂ (Superoperator (Fin 4)))
    (P : Superoperator (Fin 4)) : Prop where
  mem : P ∈ A
  selfadjoint : Pᴴ = P
  idempotent : P * P = P
  nonzero : P ≠ 0
  central : ∀ Y ∈ A, Commute P Y

/-- Minimality excludes proper nonzero central subprojections, while
allowing a sector to have any matrix size or representation multiplicity. -/
def IsMinimalCentralSectorProjection (A : StarSubalgebra ℂ (Superoperator (Fin 4)))
    (P : Superoperator (Fin 4)) : Prop :=
  IsCentralSectorProjection A P ∧
    ∀ Q, IsCentralSectorProjection A Q → Q * P = Q → Q = P

private theorem commute_adjoin_of_commutes (P : Superoperator (Fin 4))
    (S : Set (Superoperator (Fin 4))) (h : ∀ Y ∈ S, Commute P Y)
    (hstar : ∀ Y ∈ S, Commute (star P) Y) (Y : Superoperator (Fin 4))
    (hY : Y ∈ StarAlgebra.adjoin ℂ S) : Commute P Y := by
  have hle : StarAlgebra.adjoin ℂ S ≤ StarSubalgebra.centralizer ℂ {P} := by
    apply StarAlgebra.adjoin_le
    intro X hX
    apply (StarSubalgebra.mem_centralizer_iff (R := ℂ)).2
    intro Q hQ
    rw [Set.mem_singleton_iff.mp hQ]
    exact ⟨(h X hX).eq, (hstar X hX).eq⟩
  exact ((StarSubalgebra.mem_centralizer_iff (R := ℂ)).1 (hle hY) P (Set.mem_singleton P)).1

private theorem commute_adjoin_iff_of_selfadjoint (P : Superoperator (Fin 4))
    (hP : Pᴴ = P) (S : Set (Superoperator (Fin 4))) :
    (∀ Y ∈ StarAlgebra.adjoin ℂ S, Commute P Y) ↔ ∀ Y ∈ S, Commute P Y := by
  constructor
  · intro h Y hY
    exact h Y (StarAlgebra.mem_adjoin_of_mem ℂ hY)
  · intro h
    have hstar : star P = P := hP
    exact commute_adjoin_of_commutes P S h (by simpa only [hstar] using h)

section SignatureCorner

variable {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

theorem markedSignatureCorner_action_eq_iff
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (a : L × R) (Q : Superoperator (Fin 4)) :
    (∀ X : BoundaryMatrix, act Q X = PL.proj a.1 * X * PR.proj a.2) ↔
      Q = cornerProjection PL PR a.1 a.2 := by
  constructor
  · intro h
    apply act_ext
    intro X
    rw [h, cornerProjection_apply]
  · rintro rfl
    exact cornerProjection_apply PL PR a.1 a.2

/-- A marked complete corner equals a sector precisely when its actual
projector passes the nonzero, centrality and central minimality tests. The
corner must be one of the represented resolutions. -/
theorem markedSignatureCorner_sector_iff
    {ResolutionPair Plaquette : Type*}
    (PL : ResolutionPair → ProjectionResolution L (Fin 4))
    (PR : ResolutionPair → ProjectionResolution R (Fin 4))
    (W : Plaquette → Superoperator (Fin 4))
    (r : ResolutionPair) (hL : (PL r).support = 1) (hR : (PR r).support = 1)
    (mark : ResolutionPair) (a : L × R) :
    let A := signatureTransitionAlgebra PL PR W
    let P := cornerProjection (PL mark) (PR mark) a.1 a.2
    (∃ Q, IsMinimalCentralSectorProjection A Q ∧
      ∀ X : BoundaryMatrix, act Q X = (PL mark).proj a.1 * X * (PR mark).proj a.2) ↔
    P ≠ 0 ∧
      (∀ Y ∈ signatureCornerProjectors PL PR ∪ Set.range W, Commute P Y) ∧
      (∀ Q, IsCentralSectorProjection A Q → Q * P = Q → Q = P) := by
  intro A P
  have hmem : P ∈ A := by
    exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨mark, a, rfl⟩)
  have hself : Pᴴ = P := cornerProjection_selfadjoint _ _ _ _
  have hproj : P * P = P := by
    simpa [P] using cornerProjection_product_pair (PL mark) (PR mark) a a
  have hcentral : (∀ Y ∈ A, Commute P Y) ↔
      ∀ Y ∈ signatureCornerProjectors PL PR ∪ Set.range W, Commute P Y := by
    dsimp only [A]
    rw [signatureTransitionAlgebra_eq_adjoin PL PR W r hL hR]
    exact commute_adjoin_iff_of_selfadjoint P hself _
  constructor
  · rintro ⟨Q, ⟨hQ, hminimal⟩, hEq⟩
    have hQP : Q = P := (markedSignatureCorner_action_eq_iff _ _ a Q).1 hEq
    subst Q
    exact ⟨hQ.nonzero, hcentral.1 hQ.central, hminimal⟩
  · rintro ⟨hP, hgen, hminimal⟩
    exact ⟨P, ⟨⟨hmem, hself, hproj, hP, hcentral.2 hgen⟩, hminimal⟩,
      (markedSignatureCorner_action_eq_iff _ _ a P).2 rfl⟩

/-- The zero-extended left and right factors act after projecting the
argument onto the indicated corner. -/
def signatureCornerAction
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (Gleft : L → BoundaryMatrix) (Gright : R → BoundaryMatrix) (a : L × R) :
    Superoperator (Fin 4) :=
  twoSided (Gleft a.1) (Gright a.2)ᴴ * cornerProjection PL PR a.1 a.2

private theorem signatureCornerAction_apply
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (Gleft : L → BoundaryMatrix) (Gright : R → BoundaryMatrix) (a : L × R) (X : BoundaryMatrix) :
    act (signatureCornerAction PL PR Gleft Gright a) X =
      Gleft a.1 * (PL.proj a.1 * X * PR.proj a.2) * (Gright a.2)ᴴ := by
  rw [signatureCornerAction, act_comp, cornerProjection_apply, act_twoSided]

/-- Compatibility of the two corner actions with one represented defect
block is equivalent to the pointwise left/right action equation on its
source corner. Only support of the source action is needed for the identity. -/
theorem signatureDefectBlock_intertwining_iff
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (Gleft : L → BoundaryMatrix) (Gright : R → BoundaryMatrix)
    (D : Superoperator (Fin 4)) (target source : L × R)
    (hGL : PL.proj source.1 * Gleft source.1 = Gleft source.1)
    (hGR : (Gright source.2)ᴴ * PR.proj source.2 = (Gright source.2)ᴴ) :
    signatureCornerAction PL PR Gleft Gright target * signatureDefectBlock PL PR D target source =
      signatureDefectBlock PL PR D target source * signatureCornerAction PL PR Gleft Gright source ↔
    ∀ X : BoundaryMatrix, PL.proj source.1 * X * PR.proj source.2 = X →
      Gleft target.1 * PL.proj target.1 * act D X * PR.proj target.2 * (Gright target.2)ᴴ =
        PL.proj target.1 * act D (Gleft source.1 * X * (Gright source.2)ᴴ) * PR.proj target.2 := by
  have corner_idem (p : L × R) (X : BoundaryMatrix) :
      PL.proj p.1 * (PL.proj p.1 * X * PR.proj p.2) * PR.proj p.2 =
        PL.proj p.1 * X * PR.proj p.2 := by
    calc
      _ = (PL.proj p.1 * PL.proj p.1) * X * (PR.proj p.2 * PR.proj p.2) := by noncomm_ring
      _ = _ := by simp [PL.orthogonal, PR.orthogonal, mul_assoc]
  have source_action (X : BoundaryMatrix) :
      PL.proj source.1 * (Gleft source.1 * X * (Gright source.2)ᴴ) * PR.proj source.2 =
        Gleft source.1 * X * (Gright source.2)ᴴ := by
    calc
      _ = (PL.proj source.1 * Gleft source.1) * X *
          ((Gright source.2)ᴴ * PR.proj source.2) := by noncomm_ring
      _ = _ := by rw [hGL, hGR]
  have left_apply (X : BoundaryMatrix) :
      act (signatureCornerAction PL PR Gleft Gright target * signatureDefectBlock PL PR D target source) X =
        Gleft target.1 * PL.proj target.1 *
          act D (PL.proj source.1 * X * PR.proj source.2) *
          PR.proj target.2 * (Gright target.2)ᴴ := by
    rw [act_comp, signatureCornerAction_apply, signatureDefectBlock_apply, corner_idem]
    noncomm_ring
  have right_apply (X : BoundaryMatrix) :
      act (signatureDefectBlock PL PR D target source * signatureCornerAction PL PR Gleft Gright source) X =
        PL.proj target.1 * act D (Gleft source.1 * (PL.proj source.1 * X * PR.proj source.2) *
          (Gright source.2)ᴴ) * PR.proj target.2 := by
    rw [act_comp, signatureDefectBlock_apply, signatureCornerAction_apply, source_action]
  constructor
  · intro h X hX
    have hpoint := congrArg (fun M : Superoperator (Fin 4) => act M X) h
    simpa only [left_apply, right_apply, hX] using hpoint
  · intro h
    apply act_ext
    intro X
    rw [left_apply, right_apply]
    exact h _ (corner_idem source X)

theorem signatureDefectBlock_eq_zero_of_commute_source
    (PL : ProjectionResolution L (Fin 4)) (PR : ProjectionResolution R (Fin 4))
    (D : Superoperator (Fin 4)) (target source : L × R) (hne : target ≠ source)
    (h : Commute (cornerProjection PL PR source.1 source.2) D) :
    signatureDefectBlock PL PR D target source = 0 := by
  rw [signatureDefectBlock, mul_assoc, ← h.eq, ← mul_assoc, cornerProjection_product_pair,
    ite_eq_right hne, zero_mul]

end SignatureCorner

/-- The complete marked spatial-plus rectangle at the full stationary
parent fails the centrality test. There is a nonzero block out of it. -/
theorem rootedFullSpatialPlus_not_central :
    let W := stationaryPauliParentPlaquette stationaryFullParent 0
    ¬ Commute (cornerProjection rootedLeftResolution (rootedRightResolution 1) 1 1)
      (barredUnitary W - 1) := by
  intro W h
  have hzero := signatureDefectBlock_eq_zero_of_commute_source
    rootedLeftResolution (rootedRightResolution 1) (barredUnitary W - 1)
    (1, 0) (1, 1) (by decide) h
  have hentry := rootedSignature_fullParent_spatial_transition
  change act (signatureDefectBlock rootedLeftResolution (rootedRightResolution 1)
    (barredUnitary W - 1) (1, 0) (1, 1)) (E (1 : Fin 4) 0) 1 3 = (1 / 2 : ℂ) at hentry
  rw [hzero] at hentry
  norm_num [act] at hentry

/-- The crossed block excludes identification of the full-parent marked
rectangle with any minimal central projector of the rooted algebra. -/
theorem rootedFullSpatialPlus_not_sector :
    let PL := fun (_ : Fin 3) => rootedLeftResolution
    let PR := fun s : Fin 3 => rootedRightResolution s.succ
    let W := fun p => barredUnitary (stationaryPauliParentPlaquette stationaryFullParent p)
    ¬ ∃ Q, IsMinimalCentralSectorProjection (signatureTransitionAlgebra PL PR W) Q ∧
      ∀ X : BoundaryMatrix,
        act Q X = rootedLeftResolution.proj 1 * X * (rootedRightResolution 1).proj 1 := by
  intro PL PR W h
  have htests := (markedSignatureCorner_sector_iff PL PR W (0 : Fin 3) rfl rfl
    (0 : Fin 3) (1, 1)).1 h
  have hw := htests.2.1 (W 0) (Or.inr ⟨0, rfl⟩)
  exact rootedFullSpatialPlus_not_central (hw.sub_right (Commute.one_right _))

/-- For the rooted stationary swap, the window conjugations preserving
the complete signature and plaquette data are exactly those whose
window matrix is diagonal in the rooted Pauli coordinates. -/
theorem rootedSwap_boundaryAdjointStabilizer_iff_diagonal (G : BoundaryMatrix) :
    (∀ Y ∈ signatureTransitionAlgebra (fun (_ : Fin 3) => rootedLeftResolution)
      (fun s => rootedRightResolution s.succ)
      (fun p => barredUnitary (stationaryPauliParentPlaquette rootedSwapParent p)),
      Commute (barredUnitary G) Y) ↔
    ∀ i j, i ≠ j → G i j = 0 := by
  rw [rootedSwap_transitionAlgebra]
  constructor
  · intro h i j hij
    have hsupport := (rootedSwap_commute_iff (barredUnitary G)).1
      (fun g => h _ (StarAlgebra.mem_adjoin_of_mem ℂ ⟨g, rfl⟩))
    by_contra hG
    have hentry : barredUnitary G (i, i) (j, j) ≠ 0 := by
      change G i j * star (G i j) ≠ 0
      exact mul_ne_zero hG (by simpa using hG)
    have heq := congrArg (fun l : RootedSwapLabel => l.2.1) (hsupport (i, i) (j, j) hentry)
    exact hij heq
  · intro hG
    have hsupport (x y : Fin 4 × Fin 4) (h : barredUnitary G x y ≠ 0) :
        rootedSwapLabel x = rootedSwapLabel y := by
      rcases x with ⟨a, b⟩
      rcases y with ⟨c, d⟩
      change G a c * star (G b d) ≠ 0 at h
      have hac : a = c := by
        by_contra hne
        exact h (by rw [hG a c hne, zero_mul])
      have hbd : b = d := by
        by_contra hne
        exact h (by rw [hG b d hne, star_zero, mul_zero])
      rw [hac, hbd]
    have hstar (x y : Fin 4 × Fin 4) (h : (star (barredUnitary G)) x y ≠ 0) :
        rootedSwapLabel x = rootedSwapLabel y := by
      apply Eq.symm
      apply hsupport
      intro hz
      apply h
      change star (barredUnitary G y x) = 0
      rw [hz, star_zero]
    have hleft := (rootedSwap_commute_iff (barredUnitary G)).2 hsupport
    have hright := (rootedSwap_commute_iff (star (barredUnitary G))).2 hstar
    intro Y hY
    refine commute_adjoin_of_commutes _ _ ?_ ?_ Y hY
    · rintro X ⟨g, rfl⟩
      exact hleft g
    · rintro X ⟨g, rfl⟩
      exact hright g








end
end BoundaryV2
