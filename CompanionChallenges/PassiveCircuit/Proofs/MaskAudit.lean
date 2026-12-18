module
public import ObserverInduction
@[expose] public section

/-!
# The history projector and the address select different data

The original zero extension retains the earlier span and adds the current
line. At any parent this span is the same for the t and z children, although
their definite addresses and one-step windows are distinguished exactly.
-/
namespace PalomarChallenge.MaskAudit
open ObserverInduction
open scoped Matrix Kronecker BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem q_in_history (k : ℕ) (j : Word k) : Q k j ∈ prefixHistory k j := by
  cases k with
  | zero => exact Submodule.mem_span_singleton_self _
  | succ k =>
    rcases j with ⟨j,μ⟩
    rw [prefixHistory]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)

private theorem same_extension {E : Type} [AddCommGroup E] [Module ℂ E]
    (S : Submodule ℂ E) (u v : E) (h : u + v ∈ S) :
    S ⊔ ℂ ∙ u = S ⊔ ℂ ∙ v := by
  have aux (a b : E) (h' : a+b ∈ S) : S ⊔ ℂ ∙ a ≤ S ⊔ ℂ ∙ b := by
    apply sup_le le_sup_left
    rw [Submodule.span_singleton_le_iff_mem]
    have hs : a + b ∈ S ⊔ ℂ ∙ b := Submodule.mem_sup_left h'
    have hb : b ∈ S ⊔ ℂ ∙ b := Submodule.mem_sup_right
      (Submodule.mem_span_singleton_self _)
    simpa using (S ⊔ ℂ ∙ b).sub_mem hs hb
  exact le_antisymm (aux u v h) (aux v u (by rw [add_comm]; exact h))

theorem history_t_eq_z (k : ℕ) (j : Word k) :
    prefixHistory (k+1) (j,0) = prefixHistory (k+1) (j,3) := by
  rw [prefixHistory, prefixHistory]
  apply same_extension
  refine ⟨(2 : ℂ) • Q k j,(prefixHistory k j).smul_mem _ (q_in_history k j),?_⟩
  change ((2:ℂ) • Q k j) ⊗ₖ E 0 0 = Q k j ⊗ₖ pauli 0 + Q k j ⊗ₖ pauli 3
  ext ⟨a,i⟩ ⟨b,l⟩
  fin_cases i <;> fin_cases l <;>
    norm_num [Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
      pauli, E, Matrix.single_apply]; ring

theorem projector_t_eq_z (k : ℕ) (j : Word k) :
    piHistory (k+1) (j,0) = piHistory (k+1) (j,3) :=
  congrArg opProjection (history_t_eq_z k j)

theorem address_response (k : ℕ) (j i : Word k) :
    Matrix.trace (frameCorner k i * frameCorner k j) =
      if i = j then 1 else 0 := by
  rw [leaf_product]
  split <;> simp [leaf_trace]

theorem address_injective (k : ℕ) : Function.Injective (frameCorner k) := by
  intro i j h
  by_contra hne
  have e := address_response k i j
  rw [ite_eq_right (Ne.symm hne), h, address_response, ite_eq_left rfl] at e
  exact one_ne_zero e

theorem prefix_window (k : ℕ) (j : Word k) :
    prefixTest k 1 j = boundarySupport k j := by
  unfold prefixTest boundarySupport
  change (∑ η : Unit × Fin 4, frameCorner (k+1) (j,η.2)) = _
  rw [Fintype.sum_prod_type]
  simp

theorem prefix_tensor (k : ℕ) (j : Word k) :
    tensorCoordinates k (prefixTest k 1 j) = frameCorner k j ⊗ₖ (1 : WindowOperator) := by
  rw [prefix_window]
  exact (boundary_window k j).2.2.1

theorem window_response (k : ℕ) (j i : Word k) (μ : Fin 4) :
    Matrix.trace (boundarySupport k i * frameCorner (k+1) (j,μ)) =
      if i = j then 1 else 0 := by
  rw [← prefix_window]
  exact prefix_certainty k 1 i j ((),μ)

theorem positive_address (k : ℕ) (j : Word k) (w : ℝ) (hw : 0 < w) :
    ∃! i : Word k, 0 < (Matrix.trace (frameCorner k i *
      ((w : ℂ) • frameCorner k j))).re := by
  simp only [Matrix.mul_smul, Matrix.trace_smul, address_response, smul_eq_mul]
  refine ⟨j, by simp [hw], ?_⟩
  intro i hi
  by_contra h
  simp [h] at hi

theorem no_decoder (k : ℕ) (j : Word k) :
    ¬ ∃ D : Superoperator (FrameIndex (k+1)) → Superoperator (FrameIndex (k+1)),
       ∀ μ : Fin 4, D (piHistory (k+1) (j,μ)) = frameCorner (k+1) (j,μ) := by
  rintro ⟨D, h⟩
  have e := congrArg D (projector_t_eq_z k j)
  rw [h 0,h 3] at e
  exact (show (0:Fin 4) ≠ 3 from by decide)
    ((word_child_eq k j 0 3).mp (address_injective (k+1) e))

theorem witness :
    piHistory 1 ((),0) = piHistory 1 ((),3) ∧
    frameCorner 1 ((),0) ≠ frameCorner 1 ((),3) :=
  ⟨projector_t_eq_z 0 (), fun h => (show (0:Fin 4) ≠ 3 from by decide)
    ((word_child_eq 0 () 0 3).mp (address_injective 1 h))⟩

end
end PalomarChallenge.MaskAudit

#print axioms PalomarChallenge.MaskAudit.history_t_eq_z
#print axioms PalomarChallenge.MaskAudit.projector_t_eq_z
#print axioms PalomarChallenge.MaskAudit.address_response
#print axioms PalomarChallenge.MaskAudit.address_injective
#print axioms PalomarChallenge.MaskAudit.prefix_window
#print axioms PalomarChallenge.MaskAudit.prefix_tensor
#print axioms PalomarChallenge.MaskAudit.window_response
#print axioms PalomarChallenge.MaskAudit.witness
#print axioms PalomarChallenge.MaskAudit.positive_address
#print axioms PalomarChallenge.MaskAudit.no_decoder
