module
public import ChallengeIV.CentralResolution
public import ChallengeIV.IV6Neutral
public import ChallengeIV.IV3Curvature
@[expose] public section

namespace ChallengeIV
noncomputable section
set_option autoImplicit false
open BoundaryV2
open scoped Matrix BigOperators ComplexOrder

/-- The central-sector resolution is produced from the algebra of the actual
six plaquettes and their quadratic spectral corners. It is not supplied. -/
theorem actual_sector_resolution (V : U4) :
    ∃ sectors : Finset EndM,
      (∀ P, P ∈ sectors ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) ∧
      (∑ P ∈ sectors, P = 1) ∧
      (∀ P ∈ sectors, ∀ Q ∈ sectors, P ≠ Q → P*Q=0) :=
  centralSectorResolution (actualSectorAlgebra V)

/-- Every sector in that derived finite resolution has the positive three-root
quadratic required by IV.3. No proposed mass table supplies its eigenvalues. -/
theorem actual_sector_resolution_and_roots (V : U4) :
    ∃ sectors : Finset EndM,
      (∀ P, P ∈ sectors ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) ∧
      (∑ P ∈ sectors, P = 1) ∧
      (∀ P ∈ sectors, ∀ Q ∈ sectors, P ≠ Q → P*Q=0) ∧
      (∀ P ∈ sectors, (spatialQuadratic V P).PosSemidef ∧
        (spatialQuadratic V P).charpoly.roots.card=3 ∧
        ∀ g : Fin 3, 0 ≤ (spatialQuadratic_pos V P).isHermitian.eigenvalues g) := by
  obtain ⟨s,hs,h1,ho⟩ := actual_sector_resolution V
  exact ⟨s,hs,h1,ho,fun P _ =>
    ⟨spatialQuadratic_pos V P,actual_root_count V P,actual_roots_nonnegative V P⟩⟩

theorem actual_sector_preserves_defect (V : U4) (P : EndM)
    (hP : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) (p : Face) :
    Commute P (defect V p.val.1 p.val.2) := by
  have hW : barredUnitary (plaquette V p.val.1 p.val.2) ∈ actualSectorAlgebra V :=
    StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p,rfl⟩)
  exact (hP.1.central _ hW).sub_right (Commute.one_right P)

theorem actual_selected_sample (V : U4) (P : EndM)
    (hP : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (p : Face) (X : M) :
    act P (act (defect V p.val.1 p.val.2) X) =
      act (defect V p.val.1 p.val.2) (act P X) := by
  rw [← act_composition,← act_composition,
    (actual_sector_preserves_defect V P hP p).eq]

theorem actual_selected_sample_ranges (V : U4) (P : EndM)
    (hP : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (p : Face) (X : M) :
    act P (act (defect V p.val.1 p.val.2) X) ∈
      Set.range (act P) ∩ Set.range (act (defect V p.val.1 p.val.2)) := by
  exact ⟨⟨_,rfl⟩,⟨act P X,(actual_selected_sample V P hP p X).symm⟩⟩

end
end ChallengeIV
