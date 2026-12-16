module
public import PartIVAntiparticleBridgeV2
public import BoetteSequence
@[expose] public section

/-!
# Age along a local ray and the size of its shell

In J. Zalev's poster §§4 and 11, one forward measurement is one Planck hop.
The age along the ray counts those hops from the root. At shell radius
R = k ℓP the hop count is R / ℓP = k. The proposed present depth is of
order 10^61, giving 4^(10^61) histories at that representative depth.

The ray follows Solution S.II.1(iii), with its successive frame changes.
The shell and the compatible continuations use S.I and S.V.6(i)(b).
For the distinction between shell and suffix counts see also Technical
Review §2, https://doi.org/10.6084/m9.figshare.32900999.v2.
-/

namespace RayAge
noncomputable section
open BoundaryV2
set_option autoImplicit false

/-- Count the edges of the unique path from the root to the local frame. -/
def hops (k : ℕ) (j : Word k) : ℕ :=
  treeEdgeDistance [] (wordToBranchWord k j)

/-- Ordered product of the first n frame changes along the ray to j. -/
def ray (k : ℕ) (j : Word k) (n : ℕ) :=
  cumulativeUnitary (frameTransition (prefixAlignedFrames k j)) n

abbrev Axis (k : ℕ) := FrameIndex k × FrameIndex k

/-- The Boette–Rossignoli sequence for the prefix frames. Its first k
terms are the ordered transitions in Solution S.II.1(iii)–(iv). -/
def boette (k : ℕ) (j : Word k) : BoetteSequence.Sequence (Axis k) :=
  fun n => ⟨frameTransition (prefixAlignedFrames k j) n,
    Matrix.mem_unitaryGroup_iff'.mpr
      (frameTransition_unitary _ (prefixAlignedFrames_unitary k j) n).1⟩

/-- The nth power of one block shift carries the initial block to the
nth block with exactly the cumulative ray action. The closing block
completes the unitary and contributes no further Planck hop. -/
theorem boette_ray_sample (k : ℕ) (j : Word k) (n : ℕ) (hn : n ≤ k) :
    (BoetteSequence.transition (boette k j) k :
      Matrix (Fin (k+1) × Axis k) (Fin (k+1) × Axis k) ℂ) ^ n *
        BoetteSequence.inclusion (ι := Axis k) (0 : Fin (k+1)) =
      BoetteSequence.inclusion (⟨n, Nat.lt_succ_iff.mpr hn⟩ : Fin (k+1)) * ray k j n := by
  exact BoetteSequence.transition_integer_sample (boette k j) k n hn

/-- Each measurement extends the path by exactly one edge. -/
theorem next_hop (k : ℕ) (j : Word k) (μ : Fin 4) :
    treeEdgeDistance (wordToBranchWord k j) (wordToBranchWord (k+1) (j, μ)) = 1 ∧
    hops (k+1) (j, μ) = hops k j + 1 := by
  refine ⟨parent_child_tree_distance _ μ, ?_⟩
  simp [hops, wordToBranchWord]

/-- The root has age zero. A history of length k has age k in Planck hops. -/
theorem hops_eq_depth (k : ℕ) (j : Word k) : hops k j = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨j, μ⟩ := j
    rw [(next_hop k j μ).2, ih]

/-- At hop n the cumulative action reaches the nth rank-one corner.
The initial corner is included at n = 0. -/
theorem ray_corner (k : ℕ) (j : Word k) (n : ℕ) (hn : n ≤ k) :
    IsMatrixUnitary (ray k j n) ∧
    adjointAction (ray k j n) (historyCorner k j 0) =
      historyCorner k j ⟨n, Nat.lt_succ_iff.mpr hn⟩ ∧
    (historyCorner k j ⟨n, Nat.lt_succ_iff.mpr hn⟩).rank = 1 := by
  refine ⟨cumulative_frameTransition_unitary _ (prefixAlignedFrames_unitary k j) n,
    ?_, historyCorner_rank k j _⟩
  unfold ray
  rw [← successiveCorner_eq_cumulative]
  exact prefixHistory_successiveCorner k j n hn

/-- One history spans k+1 dimensions including the root. The entire
shell at the same hop count contains 4^k distinct histories. -/
theorem history_and_shell (k : ℕ) (j : Word k) :
    Module.finrank ℂ (historyCoordinateSubspace k j) = hops k j + 1 ∧
    Fintype.card (Word k) = 4 ^ hops k j := by
  rw [hops_eq_depth]
  exact ⟨historyCoordinateSubspace_finrank k j, futureLabel_card k⟩

/-- With the prefix j fixed, only the additional d outcomes vary.
Splitting the full word recovers the suffix uniquely. -/
theorem compatible_leaves (k d : ℕ) (j : Word k) :
    Nat.card (Set.range (futureLeaf k d j)) = 4 ^ d := by
  have inj : Function.Injective (futureLeaf k d j) := by
    intro a b hab
    have h := congrArg (splitWord k d) hab
    simpa only [splitWord_futureLeaf, Prod.mk.injEq, true_and] using h
  rw [Nat.card_congr (Equiv.ofInjective _ inj).symm, Nat.card_eq_fintype_card]
  exact futureLabel_card d

/-- At a fixed final grade, recording μ selects one quarter of the
previously compatible leaves. The other three branches are excluded. -/
theorem branch_refinement (k d : ℕ) (j : Word k) (μ : Fin 4) :
    Nat.card (Set.range (futureLeaf k (d+1) j)) =
      4 * Nat.card (Set.range (futureLeaf (k+1) d (j, μ))) ∧
    Nat.card (Set.range (futureLeaf k (d+1) j)) -
      Nat.card (Set.range (futureLeaf (k+1) d (j, μ))) = 3 * 4 ^ d := by
  rw [compatible_leaves k (d+1) j, compatible_leaves (k+1) d (j, μ), pow_succ, Nat.mul_comm _ 4]
  omega

/-- Poster §11. With one Planck length per forward hop, the radius in
Planck units equals the hop count. The same depth indexes the shell. -/
theorem radius_in_planck_units (k : ℕ) (j : Word k) (ℓP : ℝ) (hP : 0 < ℓP) :
    (k : ℝ) * ℓP / ℓP = (hops k j : ℝ) ∧
    Fintype.card (Word k) = 4 ^ hops k j := by
  exact ⟨by rw [hops_eq_depth, mul_div_cancel_right₀ _ hP.ne'], (history_and_shell k j).2⟩

/-- The count at the poster's representative depth stays symbolic. -/
theorem poster_shell (k : ℕ) (j : Word k) (hk : hops k j = 10 ^ 61) :
    Fintype.card (Word k) = 4 ^ (10 ^ 61 : ℕ) := by
  exact (history_and_shell k j).2.trans (congrArg (fun n : ℕ => 4 ^ n) hk)

end
end RayAge
