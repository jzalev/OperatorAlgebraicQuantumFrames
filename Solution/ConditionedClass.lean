module
public import FiveSeven
public import Solution.GramRecovery
@[expose] public section

/-!
# The class singled out by conditioning in S.IV.4(viii)(c)
The branch is fixed before both tests. The finite profile records the
unmarked shape and the cardinality of the class hit by that branch.
No class or spatial partner is given as an additional argument.
-/
namespace PalomarChallenge.Part9Draft.ConditionedClass
open MarkedSignatures Part8Draft
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 12000

variable {α β : Type}

def picked (f : Line → α) (μ : Line) : Set Line := {ν | f ν = f μ}

def IsSelected (f : Line → α) (μ : Line) (D : Set Line) : Prop :=
  μ ∈ D ∧ ∃ c : α, D = {ν | f ν = c}

theorem selected_iff (f : Line → α) (μ : Line) (D : Set Line) :
    IsSelected f μ D ↔ D = picked f μ := by
  constructor
  · rintro ⟨h,c,rfl⟩
    change f μ = c at h
    subst c
    rfl
  · rintro rfl
    exact ⟨rfl, f μ, rfl⟩

theorem unique_class (f : Line → α) (μ : Line) :
    ∃! D : Set Line, IsSelected f μ D :=
  ⟨picked f μ, (selected_iff _ _ _).mpr rfl, fun D => (selected_iff f μ D).mp⟩

theorem common_branch (f : Line → α) (g : Line → β) (μ : Line) :
    ∃! D : Set Line × Set Line, IsSelected f μ D.1 ∧ IsSelected g μ D.2 := by
  refine ⟨(picked f μ, picked g μ), ⟨(selected_iff _ _ _).mpr rfl,
    (selected_iff _ _ _).mpr rfl⟩, ?_⟩
  rintro ⟨A,B⟩ ⟨ha,hb⟩
  exact Prod.ext ((selected_iff f μ A).mp ha) ((selected_iff g μ B).mp hb)

/-- The existing fifteen codes capture the selected classes simultaneously
for every possible branch and for an arbitrary space of branch values. -/
theorem simultaneous_code (f : Line → α) :
    ∃! p : MarkedSignatures.Part, ∀ μ, picked f μ = picked (row p) μ := by
  obtain ⟨p,hp,hu⟩ := MarkedSignatures.encode f
  refine ⟨p,fun μ => Set.ext (fun ν => hp ν μ),?_⟩
  intro q hq
  apply hu
  intro i j
  change i ∈ picked f j ↔ i ∈ picked (row q) j
  rw [hq j]

def profile (c : MarkedSignatures.Part × Line) : Fin 5 × ℕ :=
  (unmarkedShape c.1, (Finset.univ.filter fun ν : Line => row c.1 ν = row c.1 c.2).card)

/-- Exhaust the 15 labelled equivalence relations and all four conditionings. -/
theorem seven_profiles :
    ((Finset.univ : Finset (MarkedSignatures.Part × Line)).image profile).card = 7 ∧
    (List.finRange 5).map (fun s =>
      (((Finset.univ : Finset (MarkedSignatures.Part × Line)).image profile).filter
        (fun z => z.1 = s)).card) = [1,2,1,2,1] := by
  decide +kernel

/-- At the temporal branch this agrees with the existing seven labels. -/
theorem profile_iff_shape : ∀ p q : MarkedSignatures.Part,
    profile (p,0) = profile (q,0) ↔ shape p = shape q := by
  intro p
  fin_cases p <;> decide +kernel

def signature (V : ParentDirections) (k : ℕ) (j : Word k) (s : Line) : Fin 6 → ℝ :=
  fun n => let f := (BoundaryV2.orientedPlaquetteEquiv n).val
           (GramRecovery.gram V k j f.1 f.2 s s).re

theorem signature_selected (V : ParentDirections) (k : ℕ) (j : Word k) (s : Line) :
    s ∈ picked (signature V k j) 0 ↔ GramRecovery.MatchesTemporal V k j s := by
  change signature V k j s = signature V k j 0 ↔ _
  exact ⟨fun h n => congrFun h n, fun h => funext h⟩

/-- Specialization to the actual arc requires the six-face computation.
The count of profiles alone cannot give this result. -/
theorem actual_temporal_class (p : ArcFamily.Arc) (k : ℕ) (j : Word k) :
    picked (signature (ArcFamily.parent p) k j) 0 = {0,3} := by
  apply Set.ext
  intro s
  rw [signature_selected, GramRecovery.temporal_profile]
  simp

end
end PalomarChallenge.Part9Draft.ConditionedClass
