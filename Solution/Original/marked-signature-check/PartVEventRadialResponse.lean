module
public import PartVParticleEventUpdate
@[expose] public section

/-! One hop of change of the temporal event displacement in IV.3(vii).
All three event positions are expressed relative to the same local frame.
The two labels may differ: each occurrence has its own temporal direction.
The Fourier inversion result below audits the scope of the supplied coordinate
arrays. It does not assert that independently prescribed arrays arise from the
coupled geometry. -/
namespace PartVEventRadialResponse
open BoundaryV2
open PartVRegionalCount
open ChallengeIV PartVOccurrenceProducts PartVRegionalResponse
open scoped BigOperators Kronecker Matrix
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Restriction of the next-horizon event observable to one final symbol. -/
def finalSymbol (n : ℕ) (a : PauliFourierAmplitude (n+1)) (μ : Fin 4) :
    PauliFourierAmplitude n :=
  fun i s => ∑ v : Fin 4, a i (s, v) * pauliFourierCharacter v μ

theorem position_finalSymbol (n : ℕ) (a : PauliFourierAmplitude (n+1))
    (η : Word n) (μ i : Fin 4) :
    pauliFourierEventPosition (n+1) a (η, μ) i =
      pauliFourierEventPosition n (finalSymbol n a μ) η i := by
  unfold pauliFourierEventPosition
  change (∑ q : Word n × Fin 4, _) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  simp only [finalSymbol, Finset.sum_mul, pauliFourierKernel]
  apply Finset.sum_congr rfl
  intro v _
  ring

/-- Difference of successive displacements expressed in the same event basis. -/
def acceleration (n : ℕ) (a₀ : PauliFourierAmplitude n)
    (a₁ : PauliFourierAmplitude (n+1)) (a₂ : PauliFourierAmplitude (n+2))
    (η : Word n) (μ ν : Fin 4) : EventPoint :=
  fun i => pauliFourierEventPosition (n+2) a₂ ((η, μ), ν) i
    - 2 * pauliFourierEventPosition (n+1) a₁ (η, μ) i
    + pauliFourierEventPosition n a₀ η i

theorem acceleration_fourier (n : ℕ) (a₀ : PauliFourierAmplitude n)
    (a₁ : PauliFourierAmplitude (n+1)) (a₂ : PauliFourierAmplitude (n+2))
    (η : Word n) (μ ν i : Fin 4) :
    acceleration n a₀ a₁ a₂ η μ ν i =
      ∑ s : Word n,
        (finalSymbol n (finalSymbol (n+1) a₂ ν) μ i s
          - 2 * finalSymbol n a₁ μ i s + a₀ i s) * pauliFourierKernel n s η := by
  unfold acceleration
  rw [position_finalSymbol (n+1) a₂ (η, μ) ν i,
    position_finalSymbol n (finalSymbol (n+1) a₂ ν) η μ i,
    position_finalSymbol n a₁ η μ i]
  simp only [pauliFourierEventPosition, add_mul, sub_mul, mul_assoc,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

/-- This is the finite difference of the two IV.3(vii) expressions at
one fixed spectral level, with a unit hop. -/
theorem fixed_level_force (n : ℕ) (a₀ : PauliFourierAmplitude n)
    (a₁ : PauliFourierAmplitude (n+1)) (a₂ : PauliFourierAmplitude (n+2))
    (η : Word n) (μ ν i : Fin 4) (lam : ℝ) :
    Real.sqrt lam * (pauliFourierEventPosition (n+2) a₂ ((η, μ), ν) i -
      pauliFourierEventPosition (n+1) a₁ (η, μ) i) -
    Real.sqrt lam * (pauliFourierEventPosition (n+1) a₁ (η, μ) i -
      pauliFourierEventPosition n a₀ η i) =
    Real.sqrt lam * acceleration n a₀ a₁ a₂ η μ ν i := by
  unfold acceleration
  ring

/-- With the first two event arrays fixed, every final array of second
differences has Fourier coefficients. This concerns the inversion theorem's
domain; realization from the actual branch windows is a separate assertion. -/
theorem acceleration_range_of_fourier_data (n : ℕ) (a₀ : PauliFourierAmplitude n)
    (a₁ : PauliFourierAmplitude (n+1)) (f : Word (n+2) → EventPoint) :
    ∃ a₂ : PauliFourierAmplitude (n+2), ∀ (η : Word n) (μ ν i : Fin 4),
      acceleration n a₀ a₁ a₂ η μ ν i = f ((η, μ), ν) i := by
  let positions : Word (n+2) → EventPoint := fun q i =>
    f q i + 2 * pauliFourierEventPosition (n+1) a₁ q.1 i -
      pauliFourierEventPosition n a₀ q.1.1 i
  refine ⟨pauliFourierCoefficient (n+2) positions, ?_⟩
  intro η μ ν i
  unfold acceleration
  rw [pauliFourier_inversion (n+2) positions ((η, μ), ν) i]
  dsimp only [positions]
  ring

/-- In the untransported hop-count chart, continuing in one common coordinate
direction gives zero acceleration, at every grade and spatial position. -/
theorem rooted_same_direction_acceleration (n : ℕ) (η : Word n) (μ i : Fin 4) :
    acceleration n (pauliFourierCoefficient n (historyEventPosition n))
      (pauliFourierCoefficient (n+1) (historyEventPosition (n+1)))
      (pauliFourierCoefficient (n+2) (historyEventPosition (n+2))) η μ μ i = 0 := by
  unfold acceleration
  rw [pauliFourier_inversion (n+2) _ ((η, μ), μ) i,
    pauliFourier_inversion (n+1) _ (η, μ) i, pauliFourier_inversion n _ η i]
  change ((historyEventPosition n η i + _) + _) - 2 * (historyEventPosition n η i + _) +
    historyEventPosition n η i = 0
  ring

/-- V.4's regional operator selects one event coordinate on the common
record. Two tests of that same coordinate in disjoint regions have zero
product, for any represented occurrence-count operators A and B. -/
theorem same_event_disjoint_product {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (x : ι → EventPoint) (A B : ι → Operator κ)
    (M N : Set EventPoint) (h : Disjoint M N) :
    regional x A M * regional x B N = 0 := by
  unfold regional
  rw [record_mul]
  ext ⟨η,u⟩ ⟨ξ,v⟩
  by_cases hm : x η ∈ M
  · have hn : x η ∉ N := fun hN => Set.disjoint_left.mp h hm hN
    simp [recordOperator, eventIndicator_not_mem hn]
  · simp [recordOperator, eventIndicator_not_mem hm]

/-- Multiplication of one resolved occurrence observable by a constant
commutes with evaluation on any region in the given joint state. -/
private theorem value_scale {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (R : Operator (ι × κ)) (x : ι → EventPoint) (A : ι → Operator κ)
    (M : Set EventPoint) (b : ℂ) :
    value R x (fun η => b • A η) M = b * value R x A M := by
  simp only [value_leaf_sum, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro η _
  ring

local instance sourceCopiesEq (m : ℕ) : DecidableEq (Copies Source m) :=
  copiesDecidableEq _ m

/-- D062(f)/V.4(iii) on the actual selected-branch comparison. Pulling
a record observable back leaves it unchanged because the same closed
unitary acts on the occurrence factors and as identity on the record factor. -/
theorem receiving_record_pullback (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (ξ : Fin 4) (X : Operator (Word L)) :
    adjointAction (childComparison W k j L m ξ :
      Operator (Word L × Copies Source m))ᴴ (X ⊗ₖ (1 : Operator (Copies Source m))) =
        X ⊗ₖ (1 : Operator (Copies Source m)) := by
  let V := PartVActualCarrierAdvance.nextComparison W k 0 j () ξ
  let C := copyMap (V : Operator Source) m
  have h : IsMatrixUnitary C := copy_unitary V m
  change ((1 : Operator (Word L)) ⊗ₖ C)ᴴ * (X ⊗ₖ 1) *
    (((1 : Operator (Word L)) ⊗ₖ C)ᴴ)ᴴ = X ⊗ₖ 1
  rw [Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one, Matrix.mul_one, h.1]

/-- Keep the actual generated receiving state, represented type, region,
current event coordinates, and the previous coordinates fixed. If the next
coefficients are quantified freely, every constant acceleration field b
can occur in the type-weighted expectation, simultaneously for all regions
and all choices of forward incidence. This is a result about the scope of
the Fourier/observable identities, not realization by a physical geometry. -/
theorem generated_type_response_range (W : WindowUnitaryFamily) (k n m : ℕ)
    (j : Word k) (ξ : Fin 4) (A : StarSubalgebra ℂ EndM)
    (c : PartVTypeCounts.Sector A (PartVPropagation.parent W (k+1) (j,ξ)))
    (a₀ : PauliFourierAmplitude n) (a₁ : PauliFourierAmplitude (n+1))
    (b : EventPoint) :
    let R := adjointAction
      (childComparison W k j (n+1) m ξ : Operator (Word (n+1) × Copies Source m))
      (incomingSource W k j (n+1) m ξ)
    let x := pauliFourierEventPosition (n+1) a₁
    ∃ a₂ : PauliFourierAmplitude (n+2), ∀ (M : Set EventPoint)
        (next : Word (n+1) → Fin 4) (i : Fin 4),
      value R x (fun q =>
        (acceleration n a₀ a₁ a₂ q.1 q.2 (next q) i : ℂ) •
          PartVTypeCounts.count c m) M =
        (b i : ℂ) * value R x (fun _ => PartVTypeCounts.count c m) M := by
  dsimp only
  obtain ⟨a₂, h⟩ := acceleration_range_of_fourier_data n a₀ a₁ (fun _ => b)
  refine ⟨a₂, ?_⟩
  intro M next i
  simp only [h]
  exact value_scale _ _ (fun _ => PartVTypeCounts.count c m) M _

/-- Spatial components are expressed on a single simultaneous slice of the
observer's three Pauli directions. For an initially comoving pair, a is the
relative event acceleration and the next separation is r + a in unit hops. -/
def spatialPairing (r a : Fin 3 → ℝ) : ℝ := ∑ i, r i * a i

theorem closer_from_relative_rest_iff (r a : Fin 3 → ℝ) :
    spatialPairing (r+a) (r+a) < spatialPairing r r ↔
      2 * spatialPairing r a + spatialPairing a a < 0 := by
  have h : spatialPairing (r+a) (r+a) =
      spatialPairing r r + 2 * spatialPairing r a + spatialPairing a a := by
    unfold spatialPairing
    simp only [Fin.sum_univ_three, Pi.add_apply]
    ring
  rw [h]
  constructor <;> intro hlt <;> linarith









end
end PartVEventRadialResponse
