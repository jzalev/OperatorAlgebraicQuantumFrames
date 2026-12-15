module
public import ParentDerivedProductFull
@[expose] public section
/-! The full product-parent rank test. The alternatives here are
necessary. This theorem alone does not assert that every row occurs. -/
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

variable {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v)
def entries : Finset (ℕ × ℕ) := {(1,4),(2,4),(3,4)}

theorem condensed (hf : hull (direction hu hv) = ⊤) :
    activeCount (direction hu hv) 1 4 + 2 * activeCount (direction hu hv) 2 4 +
    3 * activeCount (direction hu hv) 3 4 = 3 := by
  let V := direction hu hv
  have hs : entries ⊆ candidates := by
    intro p hp
    simp only [entries,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl <;> simp [candidates]
  have he : (∑ r ∈ entries, r.1 * r.2 * activeCount V r.1 r.2) = 12 := by
    rw [← (full_rank hu hv hf).2,← exhaustion]
    apply Finset.sum_subset hs
    rintro ⟨d,m⟩ _ hn
    have hz : activeCount V d m = 0 := by
      by_contra h
      obtain ⟨hh,rfl⟩ := full_selected hu hv hf d m h
      rcases hh with rfl|rfl|rfl <;> simp [entries] at hn
    change _ * activeCount V d m = 0
    rw [hz,mul_zero]
  simp only [entries,Finset.sum_insert (by decide : ((1,4) : ℕ × ℕ) ∉ ({(2,4),(3,4)} : Finset _)),
    Finset.sum_insert (by decide : ((2,4) : ℕ × ℕ) ∉ ({(3,4)} : Finset _)),Finset.sum_singleton,V] at he
  omega

theorem full_cases (hf : hull (direction hu hv) = ⊤) :
    let V := direction hu hv
    (∀ d m : ℕ, (d,m) ∉ entries → activeCount V d m = 0) ∧
    ((activeCount V 1 4, activeCount V 2 4, activeCount V 3 4) = (3,0,0) ∨
     (activeCount V 1 4, activeCount V 2 4, activeCount V 3 4) = (1,1,0) ∨
     (activeCount V 1 4, activeCount V 2 4, activeCount V 3 4) = (0,0,1)) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro d m hm
    by_contra hn
    obtain ⟨hh,rfl⟩ := full_selected hu hv hf d m hn
    rcases hh with rfl|rfl|rfl <;> simp [entries] at hm
  · have h := condensed hu hv hf
    simp only [Prod.mk.injEq]
    omega



end
end ParentDerivedProduct

