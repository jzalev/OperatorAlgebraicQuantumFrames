module
public import Solution.WindowSectors
@[expose] public section

/-!
# Marked action for the spatial-swap family

The same parent that gives the field identity also gives the full marked
action on the recorded defects. The temporal and spatial components of the
identity fix its two coefficients.
-/

namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements SpatialDefectSource
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable (p : Arc)

theorem realized_curvature_nonzero : ∃ k j μ ν, μ < ν ∧ ∃ v : EventPoint,
    tangentCurvature (geometry p) k j μ ν *ᵥ v ≠ 0 :=
  ⟨0, (), 1, 2, by decide, Pi.single 1 1, curvature_nonzero p⟩

theorem coefficients (a κ : ℝ) :
    (∀ k j L η, leafRicci (geometry p) k j L η -
      (a * leafScalar (geometry p) k j L η) • leafMetric (geometry p) k j L η =
      κ • leafSource (parent p) (geometry p) k j L η) ↔ a = 1/2 ∧ κ = 1 := by
  constructor
  · intro h
    have he := (realizes_geometry p).nondegenerate 0 () 0 ()
    have hb : eventBasis (geometry p) 0 () 0 () = 1 := rooted_basis_origin _ _ _ _
    have eq := h 0 () 0 ()
    rw [leafRicci_intrinsic _ 0 () 0 () he, scalar p 0 () 0 ()] at eq
    unfold leafMetric leafSource intrinsicSource sourceCoefficients at eq
    have hr (k : ℕ) (j : Word k) := intrinsicRicci_value p (geometry p) k j rfl
    erw [source_value p, hb, hr] at eq
    simp only [inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one] at eq
    have h11 := congrArg (fun M : EventMatrix => M 1 1) eq
    have h00 := congrArg (fun M : EventMatrix => M 0 0) eq
    norm_num [minkowskiForm,Matrix.diagonal_apply,Matrix.smul_apply] at h11 h00
    have ha : a = 1/2 := by
      apply mul_right_cancel₀ (rpos p).ne'
      linarith
    refine ⟨ha, ?_⟩
    rw [ha] at h00
    apply mul_right_cancel₀ (rpos p).ne'
    linarith
  · rintro ⟨rfl, rfl⟩ k j L η
    simpa only [leafEinstein, sourceNormalization_eq_one, one_div, inv_mul_eq_div] using
      (field p).2 k j L η

end
end PalomarChallenge.Part9Draft.ArcFamily

namespace PalomarChallenge.GaugeStatements.Matched.ArcProof
open Part8Draft Part9Draft Part10Draft ArcFamily
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
variable (p : Arc)

private def markedInclusion (s : Fin 4) : Matrix32 →ₗ[ℂ] WindowOperator where
  toFun := markedMatrix s
  map_add' X Y := by simp only [markedMatrix, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [markedMatrix, RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

private def omitEntry (r : Fin 3) : Matrix32 →ₗ[ℂ] Matrix32 where
  toFun X := X - Matrix.single r 1 (X r 1)
  map_add' X Y := by rw [Matrix.add_apply, Matrix.single_add]; abel
  map_smul' c X := by rw [Matrix.smul_apply, RingHom.id_apply, smul_sub, Matrix.smul_single]

private theorem omitEntry_apply (r : Fin 3) (X : Matrix32) :
    omitEntry r X = X - Matrix.single r 1 (X r 1) := rfl

private theorem retained_single (k : ℕ) (j : Word k) (r i : Fin 3) (b : Fin 2) :
    act (typeSupport (parent p) k j) (markedMatrix r.succ (Matrix.single i b 1)) =
      markedMatrix r.succ (omitEntry r (Matrix.single i b 1)) := by
  rw [omitEntry_apply]
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · have he : (Matrix.single i 0 1 : Matrix32) r 1 = 0 := by simp
    rw [he, Matrix.single_zero, sub_zero, marked_unit]
    exact swap_active_offdiagonal p _ _ _ _ (Fin.succ_ne_zero i)
  · by_cases h : i = r
    · subst i
      have he : (Matrix.single r 1 1 : Matrix32) r 1 = 1 := by simp
      rw [he, sub_self, marked_diagonal, swap_kills_diagonal]
      simp [markedMatrix]
    · have hn : i.succ ≠ r.succ := fun e => h (Fin.succ_injective _ e)
      have he : (Matrix.single i 1 1 : Matrix32) r 1 = 0 := by
        simp [h]
      rw [he, Matrix.single_zero, sub_zero, marked_unit]
      exact swap_active_offdiagonal p _ _ _ _ hn

/-- The full marked bimodule has six coordinates. The active projection
omits exactly the overlap of the marked spatial row and the second column. -/
theorem swap_five_entries (k : ℕ) (j : Word k) (r : Fin 3) (X : Matrix32) :
    act (typeSupport (parent p) k j) (markedMatrix r.succ X) =
      markedMatrix r.succ (X - Matrix.single r 1 (X r 1)) := by
  have he : (linearAct (typeSupport (parent p) k j)).comp (markedInclusion r.succ) =
      (markedInclusion r.succ).comp (omitEntry r) := by
    apply (Matrix.stdBasis ℂ (Fin 3) (Fin 2)).ext
    rintro ⟨i,b⟩
    rw [Matrix.stdBasis_eq_single]
    exact retained_single p k j r i b
  exact LinearMap.congr_fun he X

theorem swap_marked_fixed_iff (k : ℕ) (j : Word k) (r : Fin 3) (X : Matrix32) :
    act (typeSupport (parent p) k j) (markedMatrix r.succ X) = markedMatrix r.succ X ↔
      X r 1 = 0 := by
  rw [swap_five_entries]
  constructor
  · intro h
    have recover (Y : Matrix32) :
        spatialEmbeddingᴴ * markedMatrix r.succ Y * markedRight r.succ = Y := by
      rw [markedMatrix, ← Matrix.mul_assoc, ← Matrix.mul_assoc, spatialEmbedding_spec.1,
        Matrix.one_mul, Matrix.mul_assoc, markedRight_gram _ (Fin.succ_ne_zero r), Matrix.mul_one]
    have e := congrArg (fun Y => spatialEmbeddingᴴ * Y * markedRight r.succ) h
    rw [recover, recover] at e
    have he := congrArg (fun Y : Matrix32 => Y r 1) e
    simpa using he.symm
  · intro h
    rw [h, Matrix.single_zero, sub_zero]

theorem swap_detects : DetectsAction (parent p) := by
  intro k j s hs G
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hs
  simp only [swap_marked_fixed_iff]
  exact five_entries_kernel_iff r G
open Moving
theorem swap_detects_generators : DetectsGenerators (parent p) := by
  intro k j s hs h
  obtain ⟨r, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hs
  have hi := matrixRecord_injective _ (parent_unitary p k j) r.succ (Fin.succ_ne_zero r)
  simp only [swap_marked_fixed_iff,map_eq_zero_iff _ hi]
  exact five_generator r h
end
end PalomarChallenge.GaugeStatements.Matched.ArcProof

namespace PalomarChallenge.GaugeStatements.Moving.ArcProof
open Part8Draft Part9Draft Part10Draft Matched ArcFamily
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (p : Arc)

theorem recorded_realization (I : Type) [Infinite I] :
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k))
      (V : ParentDirections) (g : EventRepresentation) (hV : UnitaryDirections V),
      V = parent p ∧ g = geometry p ∧ RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧
      AllRecordUnitaries I S ∧ (∀ k j, defectSpace V k j = ⊤) ∧ DetectsAction V ∧
      OrderedActions V hV g ∧ DetectsGenerators V ∧
      Module.finrank ℝ (Generators32 ⧸ commonScalarGenerators) = 8 + 3 + 1 ∧
      (∀ h : Generators32, ∃ γ : Multiplicative ℝ →* Unit32, ∀ k j
        (s : Fin 4) (hs : s ≠ 0) (X : Matrix32),
        HasDerivAt (fun t : ℝ =>
          (applyRecord (V k j) (hV k j) s hs (γ (Multiplicative.ofAdd t))).val *ᵥ
            matrixRecord (V k j) s X)
          (matrixRecord (V k j) s (generatorAction32 h X)) 0) ∧
      ∀ (s : Fin 4) (hs : s ≠ 0), ∃ (M : MarkedComparison V s) (Y : RetainedComparison M),
        DilationMatch V hV g M Y ∧
        ∀ G X, act (barred (pairHom s hs G).val) (linkUpper (markedMatrix s X)) =
          act (M.action G).val (linkUpper (markedMatrix s X)) ∧
          act (barred (pairHom s hs G).val) (linkLower (markedMatrix s X)ᴴ) =
          act (M.action G).val (linkLower (markedMatrix s X)ᴴ) := by
  let V := parent p
  have hV : UnitaryDirections V := parent_unitary p
  refine ⟨realizedSupports I, realizedAdvances I, V, geometry p, hV, rfl, rfl,
    ?_, canonical_defect_decomposition _, ambient I, swap_defectSpace p, Matched.ArcProof.swap_detects p,
    recorded_everywhere V hV (fun _ _ => rfl) _, Matched.ArcProof.swap_detects_generators p,
    twelve_generators, ?_, ?_⟩
  · exact ⟨realizedSupports_zero I, realizedSupports_next I, realizedSupports_frame_coordinates I,
      hV, ambient_window_realization I V hV, realizes_geometry p, field p,
      path_snapshot_contract _ hV _, coefficients p, realized_curvature_nonzero p,
      window_defect_curvature_same_range _ hV⟩
  · intro h
    obtain ⟨γ,hγ⟩ := generator_record h
    exact ⟨γ, fun k j => hγ (V k j) (hV k j)⟩
  · intro s hs
    let M := comparisonFor V hV (fun _ _ => rfl) s hs
      (fun k j => swap_marked_complete p k j s)
    refine ⟨M, retainedFor hV M, dilation_match V hV _ M _,?_⟩
    intro G X
    exact ⟨(pair_upper s hs G X).trans (M.matrix_action G X).symm,
      (pair_lower s hs G X).trans (M.matrix_adjoint G X).symm⟩
end
end PalomarChallenge.GaugeStatements.Moving.ArcProof

namespace PalomarChallenge.GaugeStatements
open Part8Draft Part9Draft Part10Draft ArcFamily
open scoped Matrix
noncomputable section
set_option maxHeartbeats 3000000

theorem phase_challenge (p : Arc) : ∀ (I : Type) [Infinite I], ¬ FiniteDimensional ℂ (positionHilbert I) ∧
    ∃ (S : ℕ → FiniteSupport I) (r : ∀ k, SupportAdvance (S k)) (V : ParentDirections) (g : EventRepresentation),
      V = parent p ∧ g = geometry p ∧ RealizesStartingRules I S r V g ∧ CanonicalDefectDecomposition V ∧ Matched.AllRecordUnitaries I S ∧
      (∀ k j, defectSpace V k j = ⊤) ∧ Matched.DetectsAction V ∧
      ∀ s : Fin 4, s ≠ 0 → ∃ M : Matched.MarkedComparison V s, Nonempty (Matched.RetainedComparison M) ∧ Matched.Recorded M := by
  intro I hI
  refine ⟨ambient_infinite_dimension I, ?_⟩
  obtain ⟨S,r,V,g,hV,hVp,hgp,hr,hdec,ha,hd,hfaith,hordered,hgen,_,hder,hmarks⟩ :=
    Moving.ArcProof.recorded_realization p I
  refine ⟨S,r,V,g,hVp,hgp,hr,hdec,ha,hd,hfaith,?_⟩
  intro s hs
  obtain ⟨M,Y,_,hM⟩ := hmarks s hs
  refine ⟨M,⟨Y⟩,Moving.pairHom s hs,Moving.closedPair (V 0 ()) (hV 0 ()) s hs,?_⟩
  dsimp only
  have same (G : Unit32) (k : ℕ) (j : Word k) :
      barred (Moving.closedPair (V 0 ()) (hV 0 ()) s hs G).val =
      barred (Moving.closedPair (V k j) (hV k j) s hs G).val := by
    obtain ⟨U,hU⟩ := hordered s hs G
    exact congrArg Subtype.val ((hU 0 ()).1.symm.trans (hU k j).1)
  refine ⟨?_,fun k j => hgen k j s hs,?_⟩
  · intro h
    obtain ⟨γ,hγ⟩ := hder h
    refine ⟨γ,?_⟩
    intro k j X
    simp only [same _ k j]
    exact hγ k j s hs X
  · intro G
    have recG (k : ℕ) (j : Word k) :
        barred (Moving.closedPair (V 0 ()) (hV 0 ()) s hs G).val * linkRecordInclusion (V k j) =
          linkRecordInclusion (V k j) * barred (Moving.pairHom s hs G).val := by
      rw [same G k j]
      exact Moving.closed_record _ (hV k j) s hs G
    refine ⟨Matched.records V hV _ _ recG,fun X => (hM G X).1,fun X => (hM G X).2,?_⟩
    intro k j
    refine ⟨recG k j,?_⟩
    rw [same G k j]
    exact Moving.recorded_defect V hV k j s hs G

end
end PalomarChallenge.GaugeStatements
