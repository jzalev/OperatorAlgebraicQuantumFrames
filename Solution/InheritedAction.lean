module
public import BoundaryV2.WholeFrame
@[expose] public section

/-!
# Testing inheritance with a finite record algebra

At a finite grade choose any orthonormal basis of the old support. Test its
disjoint one-dimensional records and one additional positive rank-one
operator on the sum of those vectors. Its unscaled convention avoids any
choice of a phase or a unit for each matrix unit separately.

When the old support and its translates generate the surrounding space,
existence of the representation is itself characterized by the orbit
tests below. Their equivalent formulation by scalar return compressions
does not require a choice of basis. The surrounding space may be infinite.
-/

namespace BoundaryV2.InheritedAction
noncomputable section
open scoped InnerProductSpace BigOperators
open InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

section Units
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The unscaled coherent test associated to the chosen basis. -/
def common (b : OrthonormalBasis ι ℂ E) : E →L[ℂ] E :=
  rankOne ℂ (∑ i, b i) (∑ i, b i)

def line (b : OrthonormalBasis ι ℂ E) (i : ι) : E →L[ℂ] E :=
  rankOne ℂ (b i) (b i)

theorem units (b : OrthonormalBasis ι ℂ E) (i j : ι) :
    line b i * common b * line b j = rankOne ℂ (b i) (b j) := by
  classical
  simp only [line, common, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
    inner_sum, sum_inner, b.inner_eq_ite, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, one_smul]

theorem corner (b : OrthonormalBasis ι ℂ E) (A : E →L[ℂ] E) (i j : ι) :
    line b i * A * line b j = inner ℂ (b i) (A (b j)) • rankOne ℂ (b i) (b j) := by
  rw [mul_assoc]
  simp only [line, ContinuousLinearMap.mul_def, comp_rankOne, rankOne_apply, map_smul, smul_apply]

/-- A reconstruction formula using the chosen independent tests only. -/
theorem reconstruct (b : OrthonormalBasis ι ℂ E) (A : E →L[ℂ] E) :
    (∑ i, ∑ j, inner ℂ (b i) (A (b j)) • (line b i * common b * line b j)) = A := by
  have h : ∑ i, line b i = (1 : E →L[ℂ] E) := b.sum_rankOne_eq_id
  simp only [units, ← corner, ← Finset.mul_sum, h, mul_one, ← Finset.sum_mul, one_mul]

end Units

section Inherit
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Submodule ℂ H} [FiniteDimensional ℂ S] {V : H ≃ₗᵢ[ℂ] H}
variable {ρ : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H)}

/-- At one test, old responses agree and transport commutes with the action. -/
def Carries (ρ : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H)) (V : H ≃ₗᵢ[ℂ] H)
    (A : S →L[ℂ] S) : Prop :=
  (∀ x : S, ρ A (x : H) = (A x : H)) ∧ (∀ x : H, V (ρ A x) = ρ A (V x))

theorem Carries.mul {A B : S →L[ℂ] S} (ha : Carries ρ V A) (hb : Carries ρ V B) :
    Carries ρ V (A * B) := by
  constructor <;> intro x <;>
    simp only [map_mul, mul_apply_eq_comp, hb.1, ha.1, ha.2, hb.2]

theorem Carries.smul {A : S →L[ℂ] S} (ha : Carries ρ V A) (c : ℂ) :
    Carries ρ V (c • A) := by
  constructor <;> intro x <;>
    simp only [map_smul, smul_apply, ha.1, ha.2, Submodule.coe_smul_of_tower]

theorem Carries.sum [Fintype ι] {A : ι → (S →L[ℂ] S)} (h : ∀ i, Carries ρ V (A i)) :
    Carries ρ V (∑ i, A i) := by
  constructor <;> intro x
  · simp only [map_sum, sum_apply, Submodule.coe_sum, fun i => (h i).1 x]
  · simp only [map_sum, sum_apply, fun i => (h i).2 x]

variable [Fintype ι]

/-- The finite criterion is both necessary and sufficient for carrying
all operators of the old support, in the specified representation. -/
theorem test_iff (b : OrthonormalBasis ι ℂ S) :
    ((∀ i, Carries ρ V (line b i)) ∧ Carries ρ V (common b)) ↔
    ∀ A, Carries ρ V A := by
  constructor
  · rintro ⟨hl,hc⟩ A
    rw [← reconstruct b A]
    exact Carries.sum fun i => Carries.sum fun j =>
      (((hl i).mul hc).mul (hl j)).smul _
  · exact fun h => ⟨fun i => h _, h _⟩

def step (b : OrthonormalBasis ι ℂ S)
    (hl : ∀ i, Carries ρ V (line b i)) (hc : Carries ρ V (common b)) : WholeFrameStep S V where
  inherit := ρ
  onOld A := ContinuousLinearMap.ext (((test_iff b).mp ⟨hl,hc⟩ A).1)
  transport A := ContinuousLinearMap.ext (((test_iff b).mp ⟨hl,hc⟩ A).2)

/-- The existing whole-frame growth theorem now applies to this finite criterion. -/
theorem test_doubles (b : OrthonormalBasis ι ℂ S)
    (hl : ∀ i, Carries ρ V (line b i)) (hc : Carries ρ V (common b))
    (grows : continuousInnovation S V ≠ 0) :
    Module.finrank ℂ (forwardSupport S V) = 2 * Module.finrank ℂ S :=
  (step b hl hc).doubles grows

end Inherit

/-! ### Constructing the inherited action from individual tests

The old support and its unitary translates may generate a proper reducing
subspace. Work on the part they generate. On it an ambient test commuting
with transport is determined by its response on the old support.
-/
section Build
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Submodule ℂ H} [FiniteDimensional ℂ S] {V : H ≃ₗᵢ[ℂ] H}

/-- There is no proper closed subspace containing the old support and
invariant under both the advance and its inverse. -/
def Generated (S : Submodule ℂ H) (V : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ K : Submodule ℂ H, IsClosed (K : Set H) → S ≤ K →
    (∀ x ∈ K, V x ∈ K) → (∀ x ∈ K, V.symm x ∈ K) → K = ⊤

/-- A single ambient operator agrees on the old support and commutes
with the move. No lifting of any other operator is given. -/
def Matches (V : H ≃ₗᵢ[ℂ] H) (A : S →L[ℂ] S) (X : H →L[ℂ] H) : Prop :=
  (∀ x : S, X (x : H) = (A x : H)) ∧ (∀ x : H, V (X x) = X (V x))

variable {A B : S →L[ℂ] S} {X Y : H →L[ℂ] H}

omit [CompleteSpace H] [FiniteDimensional ℂ S] in
theorem Matches.unique (hg : Generated S V) (hx : Matches V A X) (hy : Matches V A Y) :
    X = Y := by
  let K := (X - Y).ker
  have mem (x : H) : x ∈ K ↔ X x = Y x := by
    change (X - Y) x = 0 ↔ _
    exact sub_eq_zero
  have top : K = ⊤ := by
    apply hg K (X - Y).isClosed_ker
    · exact fun x h => (mem x).mpr ((hx.1 ⟨x,h⟩).trans (hy.1 ⟨x,h⟩).symm)
    · intro x h
      apply (mem _).mpr
      rw [← hx.2, ← hy.2, (mem x).mp h]
    · intro x h
      apply (mem _).mpr
      apply V.injective
      rw [hx.2, hy.2, V.apply_symm_apply]
      exact (mem x).mp h
  exact ContinuousLinearMap.ext fun x => (mem x).mp (by rw [top]; trivial)

omit [CompleteSpace H] [FiniteDimensional ℂ S] in
theorem Matches.mul (ha : Matches V A X) (hb : Matches V B Y) :
    Matches V (A * B) (X * Y) := by
  constructor <;> intro x <;> simp only [mul_apply_eq_comp, hb.1, ha.1, ha.2, hb.2]

omit [CompleteSpace H] [FiniteDimensional ℂ S] in
theorem Matches.add (ha : Matches V A X) (hb : Matches V B Y) :
    Matches V (A + B) (X + Y) := by
  constructor <;> intro x <;>
    simp only [add_apply, map_add, Submodule.coe_add, ha.1, hb.1, ha.2, hb.2]

omit [CompleteSpace H] [FiniteDimensional ℂ S] in
theorem Matches.smul (ha : Matches V A X) (c : ℂ) :
    Matches V (c • A) (c • X) := by
  constructor <;> intro x <;>
    simp only [map_smul, smul_apply, ha.1, ha.2, Submodule.coe_smul_of_tower]

omit [CompleteSpace H] [FiniteDimensional ℂ S] in
theorem Matches.sum [Fintype ι] {f : ι → (S →L[ℂ] S)} {g : ι → (H →L[ℂ] H)}
    (h : ∀ i, Matches V (f i) (g i)) : Matches V (∑ i, f i) (∑ i, g i) := by
  constructor <;> intro x
  · simp only [sum_apply, Submodule.coe_sum, fun i => (h i).1 x]
  · simp only [map_sum, sum_apply, fun i => (h i).2 x]

/-- The two identities need only be checked for one test and its adjoint. -/
def Available (V : H ≃ₗᵢ[ℂ] H) (A : S →L[ℂ] S) : Prop :=
  ∃ X, Matches V A X ∧ Matches V (star A) (star X)

theorem Available.mul (ha : Available V A) (hb : Available V B) :
    Available V (A * B) := by
  obtain ⟨X,hx,sx⟩ := ha
  obtain ⟨Y,hy,sy⟩ := hb
  exact ⟨X * Y, hx.mul hy, by erw [star_mul A B, star_mul X Y]; exact sy.mul sx⟩

theorem Available.smul (ha : Available V A) (c : ℂ) : Available V (c • A) := by
  obtain ⟨X,hx,sx⟩ := ha
  exact ⟨c • X, hx.smul c, by rw [star_smul, star_smul]; exact sx.smul _⟩

theorem Available.sum [Fintype ι] {f : ι → (S →L[ℂ] S)}
    (h : ∀ i, Available V (f i)) : Available V (∑ i, f i) := by
  choose g hg sg using h
  exact ⟨∑ i, g i, Matches.sum hg, by erw [star_sum _ f, star_sum _ g]; exact Matches.sum sg⟩

variable [Fintype ι]

theorem available_all (b : OrthonormalBasis ι ℂ S)
    (hl : ∀ i, Available V (line b i)) (hc : Available V (common b)) :
    ∀ A : S →L[ℂ] S, Available V A := by
  intro A
  rw [← reconstruct b A]
  exact Available.sum fun i => Available.sum fun j =>
    (((hl i).mul hc).mul (hl j)).smul _

/-- On the generated space the finite tests force a unique unital
star-algebra homomorphism. Its laws follow by uniqueness of each lift. -/
theorem unique_representation (b : OrthonormalBasis ι ℂ S) (hg : Generated S V)
    (hl : ∀ i, Available V (line b i)) (hc : Available V (common b)) :
    ∃! ρ : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ A, Carries ρ V A := by
  choose f hf sf using available_all b hl hc
  have one : Matches V (1 : S →L[ℂ] S) 1 := ⟨fun x => rfl, fun x => rfl⟩
  let ρ : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := f
      map_zero' := (hf 0).unique hg ⟨fun x => rfl, fun x => V.map_zero⟩
      map_one' := (hf 1).unique hg one
      map_add' := fun A B => (hf _).unique hg ((hf A).add (hf B))
      map_mul' := fun A B => (hf _).unique hg ((hf A).mul (hf B))
      commutes' := fun c => (hf _).unique hg (by
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
        exact one.smul c)
      map_star' := fun A => (hf _).unique hg (sf A) }
  refine ⟨ρ, hf, ?_⟩
  intro σ hs
  exact DFunLike.ext σ ρ (fun A => Matches.unique hg (hs A) (hf A))

end Build

/-! ### Testing with orbit inner products alone

The old vectors need not be matrix units in any surrounding space. For
each chosen old line, check that every translate stays orthogonal to the
old vectors orthogonal to that line. This condition involves only S and V.
The ambient test is constructed by projection onto the closed orbit span.
-/

section Orbits
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {S : Submodule ℂ H} {V : H ≃ₗᵢ[ℂ] H}

/-- The part orthogonal to every integer translate of w. -/
def unseen (V : H ≃ₗᵢ[ℂ] H) (w : H) : Submodule ℂ H where
  carrier := {x | ∀ n : ℤ, inner ℂ ((V ^ n) w) x = 0}
  zero_mem' := fun _ => inner_zero_right _
  add_mem' := fun hx hy n => by rw [inner_add_right, hx n, hy n, add_zero]
  smul_mem' := fun c x hx n => by rw [inner_smul_right, hx n, mul_zero]

/-- No inherited representation appears here. The powers are integer
iterates of the same unitary in the same space. -/
def Separated (V : H ≃ₗᵢ[ℂ] H) (w : S) : Prop :=
  ∀ x : S, inner ℂ w x = 0 → ∀ n : ℤ, inner ℂ ((V ^ n) (w : H)) (x : H) = 0

private theorem forward {w x : H} (h : x ∈ unseen V w) : V x ∈ unseen V w := by
  intro n
  have he : (V ^ n) w = V ((V ^ (n-1)) w) := by
    change _ = (V * V ^ (n-1)) w
    have hpow := zpow_add V (1 : ℤ) (n-1)
    rw [show 1 + (n-1) = n by omega, zpow_one] at hpow
    rw [hpow]
  rw [he, V.inner_map_map]
  exact h (n-1)

private theorem backward {w x : H} (h : x ∈ unseen V w) : V.symm x ∈ unseen V w := by
  intro n
  rw [← V.inner_map_eq_flip]
  have he : V ((V ^ n) w) = (V ^ (n+1)) w := by
    change (V * V ^ n) w = _
    rw [add_comm, zpow_add, zpow_one]
  rw [he]
  exact h (n+1)

variable [CompleteSpace H] [FiniteDimensional ℂ S]

private theorem projection_commutes (w x : H) :
    V ((unseen V w)ᗮ.starProjection x) = (unseen V w)ᗮ.starProjection (V x) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · intro y hy
    have flip := V.symm.inner_map_eq_flip y ((unseen V w)ᗮ.starProjection x)
    rw [V.symm_symm] at flip
    rw [← flip]
    exact (unseen V w)ᗮ.starProjection_apply_mem x _ (backward hy)
  · intro y hy
    rw [← map_sub, V.inner_map_eq_flip]
    apply Submodule.starProjection_inner_eq_zero
    intro z hz
    rw [← V.inner_map_eq_flip]
    exact hy _ (forward hz)

/-- Construct the test as the old squared norm times a projection. -/
theorem lift_line {w : S} (h : Separated V w) : Available V (rankOne ℂ w w) := by
  let K := (unseen V (w : H))ᗮ
  have hw : (w : H) ∈ K := by
    intro x hx
    rw [inner_eq_zero_symm]
    simpa only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq] using hx 0
  let X := inner ℂ w w • K.starProjection
  have hm : Matches V (rankOne ℂ w w) X := by
    constructor
    · intro x
      change inner ℂ w w • K.starProjection (x : H) = ((inner ℂ w x • w : S) : H)
      rw [← map_smul]
      apply Submodule.eq_starProjection_of_mem_orthogonal
      · exact K.smul_mem _ hw
      · apply (unseen V (w : H)).le_orthogonal_orthogonal
        change ((inner ℂ w w • x - inner ℂ w x • w : S) : H) ∈ unseen V (w : H)
        apply h
        rw [inner_sub_right, inner_smul_right, inner_smul_right, mul_comm, sub_self]
    · intro x
      change V (inner ℂ w w • K.starProjection x) = inner ℂ w w • K.starProjection (V x)
      rw [map_smul]
      exact congrArg (fun y : H => inner ℂ w w • y) (projection_commutes (V := V) (w : H) x)
  have hx : star X = X := by
    unfold X
    rw [star_smul, show star K.starProjection = K.starProjection from isSelfAdjoint_starProjection K,
      show star (inner ℂ w w) = inner ℂ w w from inner_conj_symm _ _]
  exact ⟨X, hm, by rw [hx, ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]; exact hm⟩

omit [CompleteSpace H] in
private theorem commutes_zpow {X : H →L[ℂ] H} (h : ∀ x : H, V (X x) = X (V x))
    (n : ℤ) (x : H) : (V ^ n) (X x) = X ((V ^ n) x) := by
  apply zpow_induction_left (g := V) (P := fun U => U (X x) = X (U x)) _ _ _ n
  · rfl
  · intro U ih
    change V (U (X x)) = X (V (U x))
    rw [ih, h]
  · intro U ih
    change V.symm (U (X x)) = X (V.symm (U x))
    apply V.injective
    rw [V.apply_symm_apply, h, V.apply_symm_apply, ih]

/-- Every such lift must pass the orbit test. -/
theorem separated_iff {w : S} : Separated V w ↔ Available V (rankOne ℂ w w) := by
  refine ⟨lift_line, ?_⟩
  rintro ⟨X,hx,hs⟩ x h n
  by_cases hw : w = 0
  · simp [hw]
  have hww : inner ℂ w w ≠ 0 := inner_self_ne_zero.mpr hw
  have old : X (x : H) = 0 := by rw [hx.1, rankOne_apply, h, zero_smul]; rfl
  rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne,
    ContinuousLinearMap.star_eq_adjoint] at hs
  have moved : X.adjoint ((V ^ n) (w : H)) = inner ℂ w w • ((V ^ n) (w : H)) := by
    rw [← commutes_zpow hs.2, hs.1, rankOne_apply, Submodule.coe_smul_of_tower, map_smul]
  have hz := X.adjoint_inner_left (x : H) ((V ^ n) (w : H))
  rw [old, inner_zero_right, moved, inner_smul_left] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by simpa using hww)

variable [Fintype ι]

/-- Only d+1 vectors are tested, each over all integer translates. -/
def OrbitTests (b : OrthonormalBasis ι ℂ S) (V : H ≃ₗᵢ[ℂ] H) : Prop :=
  (∀ i, Separated V (b i)) ∧ Separated V (∑ i, b i)

theorem representation_of_orbits (b : OrthonormalBasis ι ℂ S)
    (hg : Generated S V) (h : OrbitTests b V) :
    ∃! ρ : (S →L[ℂ] S) →⋆ₐ[ℂ] (H →L[ℂ] H), ∀ A, Carries ρ V A :=
  unique_representation b hg (fun i => lift_line (h.1 i)) (lift_line h.2)

/-- Every old line passes if the whole action is carried. -/
theorem separated_of_step (m : WholeFrameStep S V) (w : S) : Separated V w := by
  have matchA (A : S →L[ℂ] S) : Matches V A (m.inherit A) := by
    constructor
    · exact fun x => congrArg (fun L : S →L[ℂ] H => L x) (m.onOld A)
    · exact fun x => congrArg (fun L : H →L[ℂ] H => L x) (m.transport A)
  apply separated_iff.mpr
  exact ⟨_, matchA _, by rw [← map_star m.inherit]; exact matchA _⟩

/-- On the generated space these scalar tests characterize whole-frame
inheritance. The representation and its algebra laws are conclusions. -/
theorem orbit_iff_step (b : OrthonormalBasis ι ℂ S) (hg : Generated S V) :
    OrbitTests b V ↔ Nonempty (WholeFrameStep S V) := by
  constructor
  · intro h
    obtain ⟨ρ,hρ,_⟩ := representation_of_orbits b hg h
    exact ⟨step b (fun i => hρ (line b i)) (hρ (common b))⟩
  · rintro ⟨m⟩
    exact ⟨fun i => separated_of_step m _, separated_of_step m _⟩

theorem orbits_double (b : OrthonormalBasis ι ℂ S) (hg : Generated S V)
    (h : OrbitTests b V) (grows : continuousInnovation S V ≠ 0) :
    Module.finrank ℂ (forwardSupport S V) = 2 * Module.finrank ℂ S :=
  ((orbit_iff_step b hg).mp h).some.doubles grows

end Orbits

section Returns
variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {S : Submodule ℂ H} [FiniteDimensional ℂ S] {V : H ≃ₗᵢ[ℂ] H}

/-- Each compression of an integer power to S is scalar on S. The scalar
depends on the integer. It may vanish even for a nonzero old support. -/
def ScalarReturns (S : Submodule ℂ H) [FiniteDimensional ℂ S] (V : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ n : ℤ, ∃ c : ℂ, ∀ x : S, S.orthogonalProjectionOnto ((V ^ n) (x : H)) = c • x

omit [CompleteSpace H] in
theorem ScalarReturns.separated (h : ScalarReturns S V) (w : S) : Separated V w := by
  intro x hx n
  obtain ⟨c,hc⟩ := h n
  rw [← S.inner_orthogonalProjectionOnto_eq_of_mem_right x, hc, inner_smul_left,
    hx, mul_zero]

private theorem return_commutes {A : S →L[ℂ] S} (h : Available V A) (n : ℤ) (x : S) :
    S.orthogonalProjectionOnto ((V ^ n) (A x : H)) =
      A (S.orthogonalProjectionOnto ((V ^ n) (x : H))) := by
  obtain ⟨X,hx,hs⟩ := h
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.star_eq_adjoint] at hs
  apply ext_inner_left ℂ
  intro y
  rw [S.inner_orthogonalProjectionOnto_eq_of_mem_left, ← hx.1,
    commutes_zpow hx.2, ← X.adjoint_inner_left, hs.1, ← A.adjoint_inner_left,
    S.inner_orthogonalProjectionOnto_eq_of_mem_left]

/-- The basis-free criterion is equivalent to testing the d+1 record
vectors. In this equivalence no cyclicity of the ambient space is needed. -/
theorem orbit_iff_scalar [Fintype ι] (b : OrthonormalBasis ι ℂ S) :
    OrbitTests b V ↔ ScalarReturns S V := by
  constructor
  · intro h n
    have all := available_all b (fun i => lift_line (h.1 i)) (lift_line h.2)
    cases isEmpty_or_nonempty ι with
    | inl empty =>
      refine ⟨0, fun x => ?_⟩
      have hx : x = 0 := by simpa using (b.sum_repr' x).symm
      simp [hx]
    | inr nonempty =>
      obtain ⟨i⟩ := nonempty
      refine ⟨inner ℂ (b i) (S.orthogonalProjectionOnto ((V ^ n) (b i : H))), ?_⟩
      intro x
      have h' := return_commutes (all (rankOne ℂ x (b i))) n (b i)
      simpa only [rankOne_apply, inner_self_eq_norm_sq_to_K, b.norm_eq_one,
        RCLike.ofReal_one, one_pow, one_smul] using h'
  · exact fun h => ⟨fun i => h.separated (b i), h.separated _⟩

/-- A formulation purely in terms of old-support compressions and V. -/
theorem scalar_iff_step (hg : Generated S V) :
    ScalarReturns S V ↔ Nonempty (WholeFrameStep S V) :=
  (orbit_iff_scalar (stdOrthonormalBasis ℂ S)).symm.trans
    (orbit_iff_step (stdOrthonormalBasis ℂ S) hg)

omit [CompleteSpace H] in
/-- Pairwise responses of all translated vectors separate into one
function of the relative advance and the original inner product. -/
theorem scalar_iff_overlap :
    ScalarReturns S V ↔ ∃ c : ℤ → ℂ, ∀ (m n : ℤ) (x y : S),
      inner ℂ ((V ^ m) (x : H)) ((V ^ n) (y : H)) = c (n-m) * inner ℂ x y := by
  constructor
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    intro m n x y
    have he : (V ^ n) (y : H) = (V ^ m) ((V ^ (n-m)) (y : H)) := by
      change _ = (V ^ m * V ^ (n-m)) (y : H)
      rw [← zpow_add, show m + (n-m) = n by omega]
    rw [he, LinearIsometryEquiv.inner_map_map, ← S.inner_orthogonalProjectionOnto_eq_of_mem_left x,
      hc, inner_smul_right]
  · rintro ⟨c,h⟩ n
    refine ⟨c n, ?_⟩
    intro y
    apply ext_inner_left ℂ
    intro x
    rw [S.inner_orthogonalProjectionOnto_eq_of_mem_left, inner_smul_right]
    simpa only [zpow_zero, LinearIsometryEquiv.coe_one, id_eq, sub_zero] using h 0 n x y

end Returns
end
end BoundaryV2.InheritedAction
