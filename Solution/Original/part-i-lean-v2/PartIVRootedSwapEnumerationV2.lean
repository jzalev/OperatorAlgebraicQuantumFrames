module
public import PartIVSignatureMultiplicityV2
public import PartIVRestMassV2
@[expose] public section

/-! # Exact sector enumeration at the stationary spatial-swap parent

The three rooted resolutions and the six actual plaquette actions are diagonal
on the boundary matrix units. Their joint eigenspaces are indexed by the
distinct tuples of eigenvalues computed here.
-/

namespace BoundaryV2

set_option autoImplicit false
open scoped Matrix BigOperators Kronecker

def swapPhase : unitary ℂ :=
  ⟨Complex.I, by
    constructor <;> simp [Complex.I_mul_I]⟩

noncomputable def rootedSwapParent : BoundaryMatrix := spatialSwapParent swapPhase

theorem rootedSwapParent_unitary : IsMatrixUnitary rootedSwapParent :=
  spatialSwapParent_unitary swapPhase

def spatialBit (a : Fin 4) : Fin 2 := if a = 0 then 0 else 1

private def rightBit (s : Fin 3) (b : Fin 4) : Fin 2 :=
  if b = 0 ∨ b = s.succ then 1 else 0

def swapNegative (a : Fin 4) : Bool := decide (a = 1 ∨ a = 2)

/-- A joint eigenvalue tuple, encoded by the left mark, right column, and
whether the two nontrivial plaquette actions act by minus one. -/
abbrev RootedSwapLabel := Fin 2 × Fin 4 × Bool

def rootedSwapLabel (a : Fin 4 × Fin 4) : RootedSwapLabel :=
  (spatialBit a.1, a.2, decide (swapNegative a.1 ≠ swapNegative a.2))

abbrev Generator := (Fin 3 × Fin 2 × Fin 2) ⊕ Fin 6

private def generatorBit (g : Generator) (a : Fin 4 × Fin 4) : Bool :=
  match g with
  | .inl (s, i, n) => decide (spatialBit a.1 = i ∧ rightBit s a.2 = n)
  | .inr p => decide (p = 2 ∨ p = 3) && (rootedSwapLabel a).2.2

private def swapEntry (p : Fin 6) (a : Fin 4) : ℂ :=
  if p = 2 then (if swapNegative a then -1 else 1)
  else if p = 3 then (if swapNegative a then 1 else -1) else 1

private theorem rootedSwapPlaquette_eq (p : Fin 6) :
    stationaryPauliParentPlaquette rootedSwapParent p = Matrix.diagonal (swapEntry p) := by
  change stationaryPauliParentPlaquette (spatialSwapParent swapPhase) p = _
  rw [spatialSwapParent_plaquette]
  have hz : (swapPhase : ℂ)^2 = -1 := Complex.I_sq
  have hz' : (star (swapPhase : ℂ))^2 = -1 := by
    simpa only [star_pow, star_neg, star_one] using congrArg star hz
  simp only [spatialSwapPlaquetteInPauli, hz, hz']
  ext a b
  fin_cases p <;> fin_cases a <;> fin_cases b <;>
    norm_num [swapEntry, swapNegative, Matrix.one_apply, Matrix.diagonal_apply]

private lemma diagonalLeft (i : Fin 2) :
    rootedLeftResolution.proj i =
      Matrix.diagonal (fun a => if spatialBit a = i then 1 else 0) := by
  change (if i = 0 then 1 - rootedSpatialProjector else rootedSpatialProjector) = _
  ext a b
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    norm_num [rootedSpatialProjector, spatialBit, Matrix.diagonal_apply, Matrix.one_apply]

private lemma diagonalRight (s : Fin 3) (n : Fin 2) :
    (rootedRightResolution s.succ).proj n =
      Matrix.diagonal (fun b => if rightBit s b = n then 1 else 0) := by
  change (if n = 0 then 1 - pauliCharacterPlusProjector s.succ else
    pauliCharacterPlusProjector s.succ) = _
  ext a b
  fin_cases s <;> fin_cases n <;> fin_cases a <;> fin_cases b <;>
    norm_num [pauliCharacterPlusProjector, pauliFourierCharacter, rightBit,
      Matrix.diagonal_apply, Matrix.one_apply, Fin.succ]

noncomputable def swapGenerator (g : Generator) : Superoperator (Fin 4) :=
  match g with
  | .inl (s, i, n) => cornerProjection rootedLeftResolution (rootedRightResolution s.succ) i n
  | .inr p => (1 / 2 : ℂ) • (1 - barredUnitary (stationaryPauliParentPlaquette rootedSwapParent p))

private theorem swapGenerator_eq (g : Generator) :
    swapGenerator g = Matrix.diagonal (fun a => if generatorBit g a then 1 else 0) := by
  rcases g with ⟨s, i, n⟩ | p
  · simp only [swapGenerator, cornerProjection, twoSided, diagonalLeft, diagonalRight,
      Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
    congr 1
    ext a
    by_cases h₁ : spatialBit a.1 = i <;> by_cases h₂ : rightBit s a.2 = n <;>
      simp [generatorBit, h₁, h₂]
  · simp only [swapGenerator, rootedSwapPlaquette_eq, barredUnitary, twoSided,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_transpose, Matrix.diagonal_kronecker_diagonal]
    rw [← Matrix.diagonal_one' (n := Fin 4 × Fin 4) (α := ℂ), Matrix.diagonal_sub,
      ← Matrix.diagonal_smul]
    apply congrArg Matrix.diagonal
    funext a
    change (1 / 2 : ℂ) * (1 - swapEntry p a.1 * star (swapEntry p a.2)) =
      if generatorBit (.inr p) a then 1 else 0
    rcases a with ⟨a, b⟩
    by_cases h₂ : p = 2 <;> by_cases h₃ : p = 3 <;>
      cases ha : swapNegative a <;> cases hb : swapNegative b <;>
      norm_num [swapEntry, generatorBit, rootedSwapLabel, h₂, h₃, ha, hb]

private theorem rootedSwapLabels_eq_iff :
    ∀ x y : Fin 4 × Fin 4,
      rootedSwapLabel x = rootedSwapLabel y ↔ ∀ g, generatorBit g x = generatorBit g y := by
  decide

/-- Two matrix units are in the same sector exactly when all the rooted
corners and all six plaquettes give the same eigenvalues. -/
theorem rootedSwap_joint_eigenvalues (x y : Fin 4 × Fin 4) :
    rootedSwapLabel x = rootedSwapLabel y ↔
      ∀ g, swapGenerator g x x = swapGenerator g y y := by
  rw [rootedSwapLabels_eq_iff]
  simp only [swapGenerator_eq, Matrix.diagonal_apply_eq]
  constructor
  · intro h g
    rw [h g]
  · intro h g
    have hg := h g
    cases hx : generatorBit g x <;> cases hy : generatorBit g y <;>
      simp_all

/-- The Boolean spectral tests generate the actual transition algebra.
Each plaquette action is recovered from its minus-one projector. -/
theorem rootedSwap_transitionAlgebra :
    signatureTransitionAlgebra (fun (_ : Fin 3) => rootedLeftResolution)
      (fun s => rootedRightResolution s.succ)
      (fun p => barredUnitary (stationaryPauliParentPlaquette rootedSwapParent p)) =
      StarAlgebra.adjoin ℂ (Set.range swapGenerator) := by
  classical
  rw [signatureTransitionAlgebra_eq_adjoin _ _ _ (0 : Fin 3) rfl rfl]
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    rintro G (⟨s, ⟨i, n⟩, rfl⟩ | ⟨p, rfl⟩)
    · exact StarAlgebra.mem_adjoin_of_mem ℂ ⟨Sum.inl (s, i, n), rfl⟩
    · let A := StarAlgebra.adjoin ℂ (Set.range swapGenerator)
      have hg : swapGenerator (.inr p) ∈ A :=
        StarAlgebra.mem_adjoin_of_mem ℂ ⟨Sum.inr p, rfl⟩
      have h : 1 - (2 : ℂ) • swapGenerator (.inr p) ∈ A :=
        sub_mem (one_mem _) (A.smul_mem hg _)
      simpa [swapGenerator, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num] using h
  · apply StarAlgebra.adjoin_le
    rintro G ⟨⟨s, i, n⟩ | p, rfl⟩
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨s, (i, n), rfl⟩)
    · have hp : barredUnitary (stationaryPauliParentPlaquette rootedSwapParent p) ∈
          StarAlgebra.adjoin ℂ
            (signatureCornerProjectors (fun (_ : Fin 3) => rootedLeftResolution)
              (fun s => rootedRightResolution s.succ) ∪
              Set.range (fun q => barredUnitary (stationaryPauliParentPlaquette rootedSwapParent q))) :=
        StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨p, rfl⟩)
      exact (StarAlgebra.adjoin ℂ _).smul_mem (sub_mem (one_mem _) hp) _

/-- The commutant consists of matrices supported within the joint sectors. -/
theorem rootedSwap_commute_iff (Y : Superoperator (Fin 4)) :
    (∀ g, Commute Y (swapGenerator g)) ↔
      ∀ x y, Y x y ≠ 0 → rootedSwapLabel x = rootedSwapLabel y := by
  constructor
  · intro h x y hxy
    apply (rootedSwap_joint_eigenvalues x y).2
    intro g
    have hentry := congrArg (fun M => M x y) (h g).eq
    rw [swapGenerator_eq g] at hentry ⊢
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.diagonal_apply_eq] at hentry ⊢
    exact mul_right_cancel₀ hxy ((mul_comm _ _).trans hentry).symm
  · intro h g
    change Y * swapGenerator g = swapGenerator g * Y
    rw [swapGenerator_eq g]
    ext x y
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hxy : Y x y = 0
    · simp [hxy]
    · have hbit := (rootedSwapLabels_eq_iff x y).1 (h x y hxy) g
      rw [hbit, mul_comm]

def rootedSwapSectors : Finset RootedSwapLabel :=
  Finset.univ.image rootedSwapLabel

def rootedSwapDefectSectors : Finset RootedSwapLabel :=
  rootedSwapSectors.filter (fun l => l.2.2 = true)

def rootedSwapMultiplicity (l : RootedSwapLabel) : ℕ :=
  (Finset.univ.filter (fun a => rootedSwapLabel a = l)).card

/-- The joint eigenspace is spanned by the matrix units with this label. -/
noncomputable def rootedSwapSectorProjection (l : RootedSwapLabel) : Superoperator (Fin 4) :=
  Matrix.diagonal fun a => if rootedSwapLabel a = l then 1 else 0

private noncomputable def matchingGenerator (x : Fin 4 × Fin 4) (g : Generator) :
    Superoperator (Fin 4) :=
  if generatorBit g x then swapGenerator g else 1 - swapGenerator g

private theorem matchingGenerator_eq (x : Fin 4 × Fin 4) (g : Generator) :
    matchingGenerator x g =
      Matrix.diagonal (fun a => if generatorBit g a = generatorBit g x then 1 else 0) := by
  cases hx : generatorBit g x
  · simp only [matchingGenerator, hx, Bool.false_eq_true, ite_false, swapGenerator_eq]
    rw [← Matrix.diagonal_one' (n := Fin 4 × Fin 4) (α := ℂ), Matrix.diagonal_sub]
    apply congrArg Matrix.diagonal
    funext a
    cases generatorBit g a <;> simp
  · simp [matchingGenerator, hx, swapGenerator_eq]

private theorem matchingProduct_eq (x : Fin 4 × Fin 4) (gs : List Generator) :
    (gs.map (matchingGenerator x)).prod = Matrix.diagonal
      (fun a => if ∀ g ∈ gs, generatorBit g a = generatorBit g x then 1 else 0) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    rw [List.map_cons, List.prod_cons, matchingGenerator_eq, ih, Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext a
    by_cases hg : generatorBit g a = generatorBit g x
    · by_cases hgs : ∀ h ∈ gs, generatorBit h a = generatorBit h x
      · have hcons : ∀ h ∈ g :: gs, generatorBit h a = generatorBit h x :=
          List.forall_mem_cons.mpr ⟨hg, hgs⟩
        rw [ite_eq_left hg, ite_eq_left hgs, ite_eq_left hcons, one_mul]
      · have hcons : ¬∀ h ∈ g :: gs, generatorBit h a = generatorBit h x :=
          fun h => hgs (List.forall_mem_cons.mp h).2
        rw [ite_eq_left hg, ite_eq_right hgs, ite_eq_right hcons, one_mul]
    · have hcons : ¬∀ h ∈ g :: gs, generatorBit h a = generatorBit h x :=
        fun h => hg (List.forall_mem_cons.mp h).1
      rw [ite_eq_right hg, ite_eq_right hcons, zero_mul]

theorem rootedSwapSectorProjection_mem (x : Fin 4 × Fin 4) :
    rootedSwapSectorProjection (rootedSwapLabel x) ∈ StarAlgebra.adjoin ℂ (Set.range swapGenerator) := by
  classical
  let A := StarAlgebra.adjoin ℂ (Set.range swapGenerator)
  have hg (g : Generator) : matchingGenerator x g ∈ A := by
    have h : swapGenerator g ∈ A := StarAlgebra.mem_adjoin_of_mem ℂ ⟨g, rfl⟩
    simp only [matchingGenerator]
    split <;> first | exact h | exact sub_mem (one_mem _) h
  let gs := (Finset.univ : Finset Generator).toList
  have hprod : (gs.map (matchingGenerator x)).prod ∈ A :=
    list_prod_mem (fun g hgmem => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.1 hgmem
      exact hg g)
  rw [matchingProduct_eq] at hprod
  simpa [gs, rootedSwapSectorProjection, rootedSwapLabels_eq_iff] using hprod

theorem rootedSwapSectorProjection_rank (l : RootedSwapLabel) :
    (rootedSwapSectorProjection l).rank = rootedSwapMultiplicity l := by
  classical
  rw [rootedSwapSectorProjection, Matrix.rank_diagonal, rootedSwapMultiplicity,
    ← Fintype.card_subtype]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro a
  by_cases h : rootedSwapLabel a = l <;> simp [h]

theorem rootedSwapSectorCount :
    rootedSwapSectors.card = 12 ∧ rootedSwapDefectSectors.card = 6 := by
  decide

theorem rootedSwapDefectMultiplicities :
    rootedSwapDefectSectors.val.map rootedSwapMultiplicity = ({1, 1, 1, 1, 2, 2} : Multiset ℕ) := by
  decide

def branchName (a : Fin 4) : String := #["t", "x", "y", "z"][a.val]!

def rootedSwapDefectTable : List ((String × String) × List (String × String) × ℕ) :=
  (List.finRange 2).flatMap fun i =>
    (List.finRange 4).filterMap fun b =>
      let l : RootedSwapLabel := (i, b, true)
      if l ∈ rootedSwapDefectSectors then
        let units := (List.finRange 4).flatMap fun row =>
          (List.finRange 4).filterMap fun col =>
            if rootedSwapLabel (row, col) = l then
              some (branchName row, branchName col)
            else none
        some ((if i = 0 then "temporal" else "spatial", branchName b),
          units, rootedSwapMultiplicity l)
      else none

theorem rootedSwapDefectTable_eq :
    rootedSwapDefectTable =
      [(("temporal", "x"), [("t", "x")], 1),
       (("temporal", "y"), [("t", "y")], 1),
       (("spatial", "t"), [("x", "t"), ("y", "t")], 2),
       (("spatial", "x"), [("z", "x")], 1),
       (("spatial", "y"), [("z", "y")], 1),
       (("spatial", "z"), [("x", "z"), ("y", "z")], 2)] := by
  decide

/-- The two nonidentity plaquettes have zero trace, while the other
four have trace four. These are the six actions of the same parent. -/
theorem rootedSwapPlaquette_trace_re (p : Fin 6) :
    (Matrix.trace (stationaryPauliParentPlaquette rootedSwapParent p)).re =
      if p = 2 ∨ p = 3 then 0 else 4 := by
  rw [rootedSwapPlaquette_eq, Matrix.trace_diagonal]
  fin_cases p <;> norm_num [Fin.sum_univ_four, swapEntry, swapNegative]

/-- The archived closed-positive rule takes the sign of the normalized
real trace. All six signs are positive on this parent, although the
represented plaquette defect at index 2 is nonzero. -/
theorem rootedSwap_closedPositiveTrace_misses_defect :
    (∀ p : Fin 6,
      (if 0 ≤ (Matrix.trace (stationaryPauliParentPlaquette rootedSwapParent p)).re / 4
        then (1 : ℤ) else -1) = 1) ∧
    barredUnitary (stationaryPauliParentPlaquette rootedSwapParent 2) - 1 ≠ 0 := by
  constructor
  · intro p
    rw [rootedSwapPlaquette_trace_re]
    by_cases hp : p = 2 ∨ p = 3 <;> norm_num [hp]
  · intro hdefect
    have hclosed := sub_eq_zero.mp hdefect
    have hzero : swapGenerator (.inr (2 : Fin 6)) = 0 := by
      simp [swapGenerator, hclosed]
    have hmatrix := swapGenerator_eq (.inr (2 : Fin 6))
    rw [hzero] at hmatrix
    have hentry := congrArg (fun A : Superoperator (Fin 4) => A (0, 1) (0, 1)) hmatrix
    norm_num [generatorBit, rootedSwapLabel, swapNegative] at hentry













end BoundaryV2
