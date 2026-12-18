module
public import Solution.RootVariation
@[expose] public section

/-!
# Two-step event fibres for one fixed parent

The domains in the two counts are the very same sixteen records. We count
joint spectral values, including records of zero weight. Coordinates are
checked against integer tuples in units of 1/20 before finite enumeration.
-/

namespace PalomarChallenge.Part9Draft.RootVariation
open Part8Draft
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def countArc : ArcFamily.Arc :=
  ⟨4/5, 3/5, by norm_num, by norm_num, by norm_num⟩

private theorem transport_self_inv (μ : Fin 4) :
    (ArcFamily.transport countArc μ)⁻¹ = ArcFamily.transport countArc μ := by
  apply Matrix.inv_eq_left_inv
  ext i j
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    norm_num [ArcFamily.transport, countArc, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.one_apply]

private abbrev Code := ℤ × ℤ × ℤ × ℤ

private def decode (v : Code) : EventPoint :=
  ![(v.1 : ℝ)/20, (v.2.1 : ℝ)/20, (v.2.2.1 : ℝ)/20, (v.2.2.2 : ℝ)/20]

private theorem decode_injective : Function.Injective decode := by
  have cancel (a b : ℤ) (h : (a : ℝ)/20 = (b : ℝ)/20) : a = b := by
    have eq : (a : ℝ) = (b : ℝ) := by linarith
    exact_mod_cast eq
  intro u v h
  exact Prod.ext (cancel u.1 v.1 (congrFun h 0))
    (Prod.ext (cancel u.2.1 v.2.1 (congrFun h 1))
      (Prod.ext (cancel u.2.2.1 v.2.2.1 (congrFun h 2))
        (cancel u.2.2.2 v.2.2.2 (congrFun h 3))))

private def scaledTransport : Fin 4 → Matrix (Fin 4) (Fin 4) ℤ :=
  let id20 : Matrix (Fin 4) (Fin 4) ℤ :=
    !![20,0,0,0; 0,20,0,0; 0,0,20,0; 0,0,0,20]
  ![id20,
    !![25,0,0,-15; 0,-16,-12,0; 0,-12,16,0; 15,0,0,-25],
    !![25,0,0,-15; 0,-16,12,0; 0,12,16,0; 15,0,0,-25],
    id20]

private def encode (c : ℤ) (w : Word 2) : Code :=
  let v : (Unit × Fin 4) × Fin 4 := w
  let μ := v.1.2
  let ν := v.2
  let coord := fun i : Fin 4 => (if i = μ then c else 0) + scaledTransport μ i ν
  (coord 0, coord 1, coord 2, coord 3)

private theorem original_code :
    (ArcFamily.geometry countArc).events 0 () 2 = decode ∘ encode 20 := by
  funext w
  rcases w with ⟨⟨u,μ⟩,ν⟩
  cases u
  rw [two_original, transport_self_inv, Matrix.mulVec_single_one]
  funext i
  change (Pi.single μ 1 : EventPoint) i + ArcFamily.transport countArc μ i ν =
    decode (encode 20 (((),μ),ν)) i
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;>
    norm_num [decode, encode, scaledTransport, Pi.single_apply, ArcFamily.transport,
      countArc, Matrix.one_apply]

private theorem changed_code :
    (changed countArc).events 0 () 2 = decode ∘ encode 40 := by
  funext w
  rcases w with ⟨⟨u,μ⟩,ν⟩
  cases u
  rw [two_changed, transport_self_inv, Matrix.mulVec_single_one]
  funext i
  change ((Pi.single μ 1 : EventPoint) i + ArcFamily.transport countArc μ i ν) +
    (Pi.single μ 1 : EventPoint) i = decode (encode 40 (((),μ),ν)) i
  fin_cases μ <;> fin_cases ν <;> fin_cases i <;>
    norm_num [decode, encode, scaledTransport, Pi.single_apply, ArcFamily.transport,
      countArc, Matrix.one_apply]

private theorem integer_counts :
    (Finset.univ.image (encode 20)).card = 15 ∧
    (Finset.univ.image (encode 40)).card = 16 := by
  decide

open scoped Classical

/-- The number of blocks of the event equivalence relation at depth two. -/
def twoHopCount (g : EventRepresentation) : ℕ :=
  (Finset.univ.image (g.events 0 () 2)).card

private theorem count_eq (g : EventRepresentation) (c : ℤ)
    (h : g.events 0 () 2 = decode ∘ encode c) :
    twoHopCount g = (Finset.univ.image (encode c)).card := by
  unfold twoHopCount
  rw [h, ← Finset.image_image]
  exact Finset.card_image_of_injective _ decode_injective

/-- A change in the number of joint spectral values excludes any bijective
renaming of the events, even if the sixteen input labels are also permuted. -/
theorem two_hop_counts :
    twoHopCount (ArcFamily.geometry countArc) = 15 ∧
    twoHopCount (changed countArc) = 16 := by
  exact ⟨(count_eq _ 20 original_code).trans integer_counts.1,
    (count_eq _ 40 changed_code).trans integer_counts.2⟩

/-- Even a noninvertible function on event points cannot split the original
fifteen points into sixteen after an arbitrary permutation of the records. -/
theorem no_relabelling (σ : Equiv.Perm (Word 2)) (u : EventPoint → EventPoint) :
    ¬ ∀ w : Word 2, (changed countArc).events 0 () 2 (σ w) =
      u ((ArcFamily.geometry countArc).events 0 () 2 w) := by
  intro h
  let f := (ArcFamily.geometry countArc).events 0 () 2
  let g := (changed countArc).events 0 () 2
  have hσ : Finset.univ.image σ = (Finset.univ : Finset (Word 2)) := by
    apply Finset.ext
    intro w
    exact ⟨fun _ => Finset.mem_univ _, fun _ =>
      Finset.mem_image.mpr ⟨σ.symm w, Finset.mem_univ _, σ.apply_symm_apply w⟩⟩
  have comp : u ∘ f = g ∘ σ := funext fun w => (h w).symm
  have eq : (Finset.univ.image f).image u = Finset.univ.image g := by
    rw [Finset.image_image, comp, ← Finset.image_image, hσ]
  have le : twoHopCount (changed countArc) ≤ twoHopCount (ArcFamily.geometry countArc) := by
    change (Finset.univ.image g).card ≤ (Finset.univ.image f).card
    rw [← eq]
    exact Finset.card_image_le
  rw [two_hop_counts.2, two_hop_counts.1] at le
  exact (by decide : ¬ (16 : ℕ) ≤ 15) le

end
end PalomarChallenge.Part9Draft.RootVariation
