module
public import CompanionChallenges.UniversalityAndUniqueness.Solution.PriorResults
@[expose] public section

namespace PalomarChallenge.Uniqueness.Joint
open Part8Draft Part9Draft Part10Draft GaugeStatements
open Part9Draft.ArcFamily Part9Draft.ExclusionChain
open GaugeStatements.Moving
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- The actual defect compression has the rectangular pairing. In any such coordinates
the action implementing the left and right transformations is unique. Its image is the
faithful group, with the six-element kernel measured on the special-unitary cover. -/
def MarkedRepresentation (D : Submodule ℂ WindowOperator) : Prop :=
  (∃ e : D ≃ₗ[ℂ] Matrix32, ∀ X Y, pairing X.val Y.val = pairing32 (e X) (e Y)) ∧
  ∀ e : D ≃ₗ[ℂ] Matrix32, ∃ ρ : Unit32 →* (D ≃ₗ[ℂ] D),
    (∀ G X, e (ρ G X) = action32 G (e X)) ∧
    (∀ σ : Unit32 →* (D ≃ₗ[ℂ] D), (∀ G X, e (σ G X) = action32 G (e X)) → σ = ρ) ∧
    ρ.ker = representation32.ker ∧
    Nonempty (ρ.range ≃* (SMProduct ⧸ smRepresentation.ker))

private theorem marked_representation (V : ParentDirections) (k : ℕ) (j : Word k)
    (s : Fin 4) (hs : s ≠ 0) (hc : MarkedComplete V k j s) :
    MarkedRepresentation (markedCompression (defectSpace V k j) s) := by
  refine ⟨marked_matrix_space V k j s hs hc, ?_⟩
  intro e
  have he := markedCoordinateAction_kernel e
  have ha (G X) : e (markedCoordinateAction e G X) = action32 G (e X) :=
    e.apply_symm_apply ((representation32 G) (e X))
  refine ⟨markedCoordinateAction e, ha, ?_, he, ?_⟩
  · intro σ hσ
    apply MonoidHom.ext
    intro G
    apply LinearEquiv.ext
    intro X
    exact e.injective ((hσ G X).trans (ha G X).symm)
  · obtain ⟨q⟩ := standard_group_form
    exact ⟨(QuotientGroup.quotientKerEquivRange (markedCoordinateAction e)).symm.trans
      ((QuotientGroup.quotientMulEquivOfEq he).trans q)⟩

/-- One group element acts in both orientations and on every recorded history.
The closed unitary uses the parent at that node. The same generator curve works
simultaneously at all nodes and for all three spatial marks. -/
def ActionsAlongHistories (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) : Prop :=
  (∀ (s : Fin 4) (hs : s ≠ 0) (G : Unit32),
    let T := (pairHom s hs G).val
    (∀ X, act (barred T) (linkUpper (markedMatrix s X)) =
      linkUpper (markedMatrix s (action32 G X))) ∧
    (∀ X, act (barred T) (linkLower (markedMatrix s X)ᴴ) =
      linkLower (markedMatrix s (action32 G X))ᴴ) ∧
    ∀ k j,
    let B := fun i => adjointAction T (doubleWindow (childWindow V k j i))
    let C := linkRecordInclusion (V k j)
    let S := applyRecord (V k j) (hV k j) s hs G
    S.val * C = C * barred T ∧
    (∀ d (l : Word d) n, GaugeHistory.RecordedMatch V hV k j S (barred T) (g.events d l n)) ∧
    (∀ X, S.val *ᵥ matrixRecord (V k j) s X = matrixRecord (V k j) s (action32 G X)) ∧
    ∀ μ ν X,
    C *ᵥ vec (act (plaquetteDefect (B μ) (B ν)) (linkUpper (markedMatrix s (action32 G X)))) =
    S.val *ᵥ (C *ᵥ vec (linkUpper (act (windowDefect V k j μ ν) (markedMatrix s X))))) ∧
  ∀ h : Generators32, ∃ γ : Multiplicative ℝ →* Unit32, ∀ k j
    (s : Fin 4) (hs : s ≠ 0) (X : Matrix32),
    HasDerivAt (fun t : ℝ =>
      (applyRecord (V k j) (hV k j) s hs (γ (Multiplicative.ofAdd t))).val *ᵥ
        matrixRecord (V k j) s X)
      (matrixRecord (V k j) s (generatorAction32 h X)) 0

private theorem recorded_actions (V : ParentDirections) (hV : UnitaryDirections V)
    (g : EventRepresentation) : ActionsAlongHistories V hV g := by
  constructor
  · intro s hs G
    exact ⟨pair_upper s hs G, pair_lower s hs G, fun k j =>
      ⟨closed_record (V k j) (hV k j) s hs G, recorded_history V hV k j s hs G g,
       record_action (V k j) (hV k j) s hs G, recorded_defect V hV k j s hs G⟩⟩
  · intro h
    obtain ⟨γ,hγ⟩ := generator_record h
    exact ⟨γ, fun k j => hγ (V k j) (hV k j)⟩

/-- The relative circle commutes with each recorded advance. Its Hermitian
generator resolves every sector. Adjunction reverses charge and takes a
sector to its unique conjugate with the same quadratic operator. -/
def ChargeAlongHistories (V : ParentDirections) : Prop :=
  (∀ k j u, relativeRecordAction u * linkRecordInclusion (V k j) =
      linkRecordInclusion (V k j) * relativeLinkAction u) ∧
  (∀ k j μ u, Commute (relativeLinkAction u) (linkStep V k j μ)) ∧
  (∀ k j u, IsNeutral V k j (relativeLinkAction u) ∧
    ∀ N, IsNeutral V k j N → Commute (relativeLinkAction u) N) ∧
  (∀ u X, act (relativeLinkAction u) (linkUpper X) = linkUpper ((u : ℂ) • X) ∧
    act (relativeLinkAction u) (linkLower Xᴴ) = linkLower (((u : ℂ) • X)ᴴ)) ∧
  HasDerivAt (fun t : ℝ => relativeLinkAction (GaugeStatements.phase t))
    (Complex.I • relativeLinkCharge) 0 ∧
  relativeLinkCharge.IsHermitian ∧
  ∀ k j (c : TypeAt V k j), Commute relativeLinkCharge (linkedType c.val) ∧
    (∀ y : ℝ, ∃! P : LinkAction, IsProjection P ∧ ∀ x : (LinkIndex × LinkIndex) → ℂ,
      P *ᵥ x = x ↔ linkedType c.val *ᵥ x = x ∧ relativeLinkCharge *ᵥ x = (y : ℂ) • x) ∧
    ∃! d : TypeAt V k j, d.val = conjugateProjection c.val ∧
      c.val = conjugateProjection d.val ∧ sectorQuadratic V k j d = sectorQuadratic V k j c ∧
      ∀ X (y : ℝ), act (linkedType c.val) X = X → act relativeLinkCharge X = (y : ℂ) • X →
        act (linkedType d.val) Xᴴ = Xᴴ ∧ act relativeLinkCharge Xᴴ = (-y : ℂ) • Xᴴ

private theorem retained_charge (V : ParentDirections) (hV : UnitaryDirections V)
    (hd : CanonicalDefectDecomposition V) : ChargeAlongHistories V := by
  refine ⟨relativeRecordAction_recording V hV, relativeLinkAction_transition V,
    fun k j u => ⟨relativeLinkAction_neutral V k j u, relativeLinkAction_neutral_center V k j u⟩,
    fun u X => ⟨relativeLinkAction_upper u X, relativeLinkAction_lower_adjoint u X⟩,
    relativeLinkCharge_generator, relativeLinkCharge_hermitian, ?_⟩
  intro k j c
  obtain ⟨d, ⟨hc, hq⟩, hu⟩ := ((hd k j).2 c).2.2
  refine ⟨relativeLinkCharge_linkedType c.val, linked_charge_resolution V k j relativeLinkCharge c,
    d, ⟨hc, by rw [hc, conjugateProjection_involutive], hq, ?_⟩,
    fun e he => hu e ⟨he.1, he.2.2.1⟩⟩
  intro X y hx hy
  exact ⟨by rw [hc, linked_conjugation, Matrix.conjTranspose_conjTranspose, hx],
    relativeLinkCharge_conjugate_charge X y hy⟩

/-- The same parent table supplies the complete marked spaces, group image,
8 + 3 + 1 generators, detected kernels, canonical sectors, spectra and conjugates.
All claims refer to the recovered records, including at the root. -/
def ParticlePackage (P : (k : ℕ) → Word k → Arc) : Prop :=
  let V := rowParents P
  CanonicalDefectDecomposition V ∧ Matched.DetectsAction V ∧ DetectsGenerators V ∧
  (∀ k j, defectSpace V k j = ⊤ ∧ ∀ s : Fin 4, s ≠ 0 →
    MarkedComplete V k j s ∧ MarkedRepresentation (markedCompression (defectSpace V k j) s)) ∧
  Nonempty (Faithful32 ≃* (SMProduct ⧸ smRepresentation.ker)) ∧
  Nonempty (smRepresentation.ker ≃* Multiplicative (ZMod 6)) ∧
  Module.finrank ℝ (hermitianTrace (ι := Fin 3)).ker = 8 ∧
  Module.finrank ℝ (hermitianTrace (ι := Fin 2)).ker = 3 ∧
  Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1 ∧
  ChargeAlongHistories V ∧
  ∃ hV : UnitaryDirections V, ActionsAlongHistories V hV (rowGeometry P)

private theorem local_space (V W : ParentDirections) (k : ℕ) (j : Word k)
    (e : V k j = W k j) : defectSpace V k j = defectSpace W k j := by
  have hd : windowDefect V k j = windowDefect W k j := by
    funext μ ν
    simp only [windowDefect, childWindow, e]
  rw [defectSpace, defectSpace, defectSeed, defectSeed, hd]

private theorem complete_rows (P : (k : ℕ) → Word k → Arc) :
    ∀ k j, defectSpace (rowParents P) k j = ⊤ ∧ ∀ s : Fin 4, s ≠ 0 →
      MarkedComplete (rowParents P) k j s ∧
      MarkedRepresentation (markedCompression (defectSpace (rowParents P) k j) s) := by
  intro k j
  have full : defectSpace (rowParents P) k j = ⊤ :=
    (local_space (rowParents P) (parent (P k j)) k j rfl).trans
      (ArcFamily.swap_defectSpace (P k j) k j)
  have hc (s : Fin 4) : MarkedComplete (rowParents P) k j s :=
    (congrArg (fun D => markedCompression D s) full).trans
      (Submodule.map_top (linearAct (twoSided spatialProjection (plusProjection s))))
  exact And.intro full (fun s hs =>
    And.intro (hc s) (marked_representation (rowParents P) k j s hs (hc s)))

/-- Transfer G017, G030, G031, G033 and G034 to the very histories supplying
the field law. The earlier arc result about the defect space is local in the
parent, so applying it here requires no stationarity of the whole table. -/
theorem particles_of_coupled (P : (k : ℕ) → Word k → Arc) (h : Coupled P) :
    ParticlePackage P := by
  obtain ⟨hl,_,hd,ha,hg,_⟩ := h
  have hV : UnitaryDirections (rowParents P) := (fit_from_loop P hl).unitary
  unfold ParticlePackage
  dsimp only
  exact ⟨hd, ha, hg, complete_rows P, standard_group_form, six_element_kernel,
    generator_counts.1, generator_counts.2.1, generator_counts.2.2,
    retained_charge (rowParents P) hV hd, hV, recorded_actions (rowParents P) hV (rowGeometry P)⟩

end
end PalomarChallenge.Uniqueness.Joint
