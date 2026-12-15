module
public import ParentDerivedProductCopies
@[expose] public section
/-! The full algebra on the sixteen-dimensional record space is
four identical copies of the two by two adjoint-action algebra. -/
namespace ParentDerivedProduct
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

def reduced (u : B) : StarSubalgebra ℂ M :=
  StarAlgebra.adjoin ℂ (Set.range fun p : Face => barredUnitary (small u p))

variable {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v)

theorem fourfold (Y : EndM) :
    Y ∈ actualSectorAlgebra (direction hu hv) ↔ ∃ X ∈ reduced u, Y = copies X := by
  constructor
  · intro hy
    rw [induced] at hy
    induction hy using StarAlgebra.adjoin_induction with
    | mem A hA =>
      obtain ⟨p,rfl⟩ := hA
      exact ⟨_,StarAlgebra.mem_adjoin_of_mem ℂ ⟨p,rfl⟩,by simp only [faces,copies_bar]⟩
    | algebraMap r =>
      exact ⟨r • (1:M),(reduced u).smul_mem (reduced u).one_mem _,
        by rw [Algebra.algebraMap_eq_smul_one,copies_smul,copies_one]⟩
    | add A C _ _ hA hC =>
      obtain ⟨X,hX,rfl⟩ := hA
      obtain ⟨Z,hZ,rfl⟩ := hC
      exact ⟨_,(reduced u).add_mem hX hZ,(copies_add _ _).symm⟩
    | mul A C _ _ hA hC =>
      obtain ⟨X,hX,rfl⟩ := hA
      obtain ⟨Z,hZ,rfl⟩ := hC
      exact ⟨_,(reduced u).mul_mem hX hZ,(copies_mul _ _).symm⟩
    | star A _ hA =>
      obtain ⟨X,hX,rfl⟩ := hA
      exact ⟨_,star_mem hX,copies_star X⟩
  · rintro ⟨X,hX,rfl⟩
    unfold reduced at hX
    let A := actualSectorAlgebra (direction hu hv)
    induction hX using StarAlgebra.adjoin_induction with
    | mem D hD =>
      obtain ⟨p,rfl⟩ := hD
      rw [copies_bar,← faces hu hv p]
      exact w_mem _ _
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one,copies_smul,copies_one]
      exact A.smul_mem A.one_mem _
    | add D C _ _ hD hC => rw [copies_add];exact A.add_mem hD hC
    | mul D C _ _ hD hC => rw [copies_mul];exact A.mul_mem hD hC
    | star D _ hD => rw [Matrix.star_eq_conjTranspose,← copies_star];exact star_mem hD

theorem independent {w : B} (hw : IsMatrixUnitary w) :
    actualSectorAlgebra (direction hu hv) = actualSectorAlgebra (direction hu hw) := by
  ext Y
  rw [fourfold,fourfold]

theorem rank_divides {P : EndM} (hP : P ∈ actualSectorAlgebra (direction hu hv))
    (hi : P * P = P) : 4 ∣ P.rank := by
  obtain ⟨X,_,rfl⟩ := (fourfold hu hv P).mp hP
  exact ⟨X.rank,copies_rank (copies_inj ((copies_mul X X).trans hi))⟩

theorem four_divides {P : EndM}
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra (direction hu hv)) P) :
    4 ∣ multiplicity (direction hu hv) P := by
  obtain ⟨_,s,_,hr,_⟩ := represented hp
  have hO := (s.atom ⟨s.O,s.origin⟩).1
  rw [← hr]
  exact rank_divides hu hv hO.mem hO.idempotent





end
end ParentDerivedProduct

