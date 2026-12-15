module
public import PartVFullWindowForceResponse
public import PartVMomentumSpectralApplication
public import ChallengeIV.IV5Forces
public import PartVParticleEventUpdate
public import PartVSourceDistanceResponse
public import PartVEventRadialResponse
@[expose] public section

/-! Finite, fixed-observable symmetry response of a rectangular arrival amplitude.
The input and receiving indices may differ. Each event shell, factor, type,
and continuation is supplied by the framework when applying the tests. -/
namespace PartV6RangeCheck
open BoundaryV2
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

variable {ι κ σ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype σ] [DecidableEq σ]

def response (p H : Operator κ) (g : ℝ) : Operator κ :=
  ChallengeIV.symmetryMomentumVelocity p ((g : ℂ) • H)

def pull (T : Matrix κ ι ℂ) (X : Operator κ) : Operator ι := Tᴴ * X * T

def effect (T : Matrix κ ι ℂ) : Operator ι := Tᴴ * T

theorem response_hermitian (p H : Operator κ) (g : ℝ)
    (hp : p.IsHermitian) (hH : H.IsHermitian) : (response p H g).IsHermitian :=
  ChallengeIV.symmetryMomentumVelocity_hermitian hp (hH.smul (by simp [IsSelfAdjoint]))

theorem effect_positive (T : Matrix κ ι ℂ) : (effect T).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self T

theorem pull_hermitian (T : Matrix κ ι ℂ) {X : Operator κ} (hX : X.IsHermitian) :
    (pull T X).IsHermitian := by
  change (pull T X)ᴴ = pull T X
  simp only [pull, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

theorem trace_pull (T : Matrix κ ι ℂ) (ρ : Operator ι) (X : Operator κ) :
    ((T * ρ * Tᴴ) * X).trace = (ρ * pull T X).trace := by
  rw [Matrix.mul_assoc (T * ρ), Matrix.mul_assoc T,
    Matrix.trace_mul_comm T, pull]
  simp only [Matrix.mul_assoc]

theorem arrival_weight (T : Matrix κ ι ℂ) (ρ : Operator ι) :
    (T * ρ * Tᴴ).trace = (ρ * effect T).trace := by
  simpa only [pull, effect, Matrix.mul_one] using trace_pull T ρ 1

theorem weight_nonneg (T : Matrix κ ι ℂ) {ρ : Operator ι} (hρ : ρ.PosSemidef) :
    0 ≤ (ρ * effect T).trace := by
  rw [← arrival_weight]
  exact (hρ.mul_mul_conjTranspose_same T).trace_nonneg

theorem real_pairing {A ρ : Operator ι} (hA : A.IsHermitian) (hρ : ρ.IsHermitian) :
    star (ρ * A).trace = (ρ * A).trace := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.eq,
    Matrix.trace_mul_comm]

theorem no_arrival {T : Matrix κ ι ℂ} {ρ : Operator ι} (hρ : ρ.PosSemidef)
    (hw : (ρ * effect T).trace = 0) (X : Operator κ) :
    T * ρ * Tᴴ = 0 ∧ (ρ * pull T X).trace = 0 := by
  have hz := (hρ.mul_mul_conjTranspose_same T).trace_eq_zero_iff.mp
    ((arrival_weight T ρ).trans hw)
  exact ⟨hz, by rw [← trace_pull, hz, Matrix.zero_mul, Matrix.trace_zero]⟩

/-- The positive source cone detects the sign of a Hermitian observable. -/
theorem positive_source_sign {D : Operator ι} (hD : D.IsHermitian) :
    (∀ ρ : Operator ι, ρ.PosSemidef → 0 ≤ (ρ * D).trace) ↔ D.PosSemidef := by
  constructor
  · intro h
    apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hD
    intro x
    have hx := h _ (Matrix.posSemidef_vecMulVec_self_star x)
    rw [Matrix.trace_mul_comm, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at hx
    exact hx
  · intro hd ρ hρ
    obtain ⟨S, hs⟩ := PartVPositiveTensor.positive_gram hd
    rw [← hs]
    exact weight_nonneg S hρ

/-- These two semidefinite inequalities test a proposed band on the
normalized response for all positive sources after multiplying by its
arrival weight. Vanishing event weights also have vanishing numerators. -/
theorem response_band (T : Matrix κ ι ℂ) {X : Operator κ} (hX : X.IsHermitian) (lo hi : ℝ) :
    (∀ ρ : Operator ι, ρ.PosSemidef →
      (lo : ℂ) * (ρ * effect T).trace ≤ (ρ * pull T X).trace ∧
      (ρ * pull T X).trace ≤ (hi : ℂ) * (ρ * effect T).trace) ↔
      (pull T X - (lo : ℂ) • effect T).PosSemidef ∧
      ((hi : ℂ) • effect T - pull T X).PosSemidef := by
  have hE := (effect_positive T).isHermitian
  have hA := pull_hermitian T hX
  rw [← positive_source_sign (hA.sub (hE.smul (by simp [IsSelfAdjoint]))),
      ← positive_source_sign ((hE.smul (by simp [IsSelfAdjoint])).sub hA)]
  simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, sub_nonneg]
  constructor
  · intro h
    exact ⟨fun ρ hp => (h ρ hp).1, fun ρ hp => (h ρ hp).2⟩
  · rintro ⟨hl, hu⟩ ρ hp
    exact ⟨hl ρ hp, hu ρ hp⟩

/-- Trace separation for all positive sources. The two Gram tests recover
the Hilbert--Schmidt square of the self-adjoint difference. -/
theorem positive_sources_separate {D : Operator ι} (hD : D.IsHermitian)
    (hz : ∀ ρ : Operator ι, ρ.PosSemidef → (ρ * D).trace = 0) : D = 0 := by
  have hm := hz _ (Matrix.posSemidef_conjTranspose_mul_self (D - 1))
  have hp := hz _ (Matrix.posSemidef_conjTranspose_mul_self (D + 1))
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    hD.eq, Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.trace_add, Matrix.trace_sub] at hm hp
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  rw [hD.eq]
  linear_combination (hp - hm) / 4

/-- E may be singular. The identity supplies a positive-density reference
of nonzero weight for an arbitrary nonzero positive effect. -/
theorem uniform_iff {A E : Operator ι} (hA : A.IsHermitian) (hE : E.PosSemidef)
    (hne : E ≠ 0) (c : ℝ) :
    (∀ ρ : Operator ι, ρ.PosSemidef → (ρ * E).trace ≠ 0 →
      (ρ * A).trace / (ρ * E).trace = (c : ℂ)) ↔ A = (c : ℂ) • E := by
  constructor
  · intro h
    have test (ρ : Operator ι) (hρ : ρ.PosSemidef) (hw : (ρ * E).trace ≠ 0) :
        (ρ * A).trace = (c : ℂ) * (ρ * E).trace := (div_eq_iff hw).mp (h ρ hρ hw)
    have htr : E.trace ≠ 0 := fun hh => hne (hE.trace_eq_zero_iff.mp hh)
    have hi : A.trace = (c : ℂ) * E.trace := by
      simpa only [Matrix.one_mul] using test 1 Matrix.PosSemidef.one (by simpa using htr)
    apply sub_eq_zero.mp
    apply positive_sources_separate (hA.sub (hE.isHermitian.smul (by simp [IsSelfAdjoint])))
    intro ρ hρ
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul,
      smul_eq_mul, sub_eq_zero]
    by_cases hw : (ρ * E).trace = 0
    · have hh := test (ρ + 1) (hρ.add Matrix.PosSemidef.one)
          (by simpa only [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, hw, zero_add] using htr)
      simp only [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, hw, zero_add] at hh
      rw [hw, mul_zero]
      linear_combination hh - hi
    · exact test ρ hρ hw
  · rintro rfl ρ _ hw
    exact (div_eq_iff hw).mpr (by simp [Matrix.trace_smul])

theorem conditional_response_iff (T : Matrix κ ι ℂ) (p H : Operator κ) (g c : ℝ)
    (hp : p.IsHermitian) (hH : H.IsHermitian) (hT : effect T ≠ 0) :
    (∀ ρ : Operator ι, ρ.PosSemidef → (T * ρ * Tᴴ).trace ≠ 0 →
      ((T * ρ * Tᴴ) * response p H g).trace / (T * ρ * Tᴴ).trace = (c : ℂ)) ↔
      pull T (response p H g) = (c : ℂ) • effect T := by
  simp only [trace_pull, arrival_weight]
  exact uniform_iff (pull_hermitian T (response_hermitian p H g hp hH))
    (effect_positive T) hT c

/-- A finite scalar relative character is central on one represented sector. -/
theorem scalar_sector (p : Operator κ) (q g : ℝ) :
    response p ((q : ℂ) • (1 : Operator κ)) g = 0 := by
  simp [response, ChallengeIV.symmetryMomentumVelocity]

/-- IV.5's actual relative generator is scalar on the whole rectangular
sector, even when the arrival has arbitrary coherence inside that sector. -/
theorem rectangular_relative_response (T : Matrix (κ × σ) ι ℂ)
    (p : Operator (κ × σ)) (HL : Operator κ) (HR : Operator σ) (g : ℝ) :
    pull T (response p (ChallengeIV.rectangularRelativeGenerator HL HR) g) = 0 := by
  simp [pull, response, ChallengeIV.symmetryMomentumVelocity,
    ChallengeIV.rectangularRelativeGenerator]

/-- In a sector-adapted basis the exact entries contain both momentum
and relative-character differences. Repeated characters cancel as well. -/
theorem character_entry (p : Operator κ) (q : κ → ℝ) (g : ℝ) (i j : κ) :
    response p (Matrix.diagonal fun k => (q k : ℂ)) g i j =
      Complex.I * (g : ℂ) * ((q j : ℂ) - (q i : ℂ)) * p i j := by
  simp [response, ChallengeIV.symmetryMomentumVelocity, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.smul_apply]
  ring

theorem character_trace (p ρ : Operator κ) (q : κ → ℝ) (g : ℝ) :
    (ρ * response p (Matrix.diagonal fun k => (q k : ℂ)) g).trace =
      ∑ i, ∑ j, ρ i j * (Complex.I * (g : ℂ) * ((q i : ℂ) - (q j : ℂ)) * p j i) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, character_entry]

theorem pull_comp (T : Matrix κ ι ℂ) (B : Matrix ι σ ℂ) (X : Operator κ) :
    pull (T * B) X = pull B (pull T X) := by
  simp only [pull, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- A single exterior compression tests arbitrary coherent superpositions
in that exterior. B may in particular include the full exterior subspace. -/
theorem exterior_cutoff (T : Matrix κ ι ℂ) (B : Matrix ι σ ℂ)
    {X : Operator κ} (hX : X.IsHermitian) :
    (∀ ρ : Operator σ, ρ.PosSemidef →
      (((T * B) * ρ * (T * B)ᴴ) * X).trace = 0) ↔ pull B (pull T X) = 0 := by
  simp only [trace_pull, pull_comp]
  constructor
  · exact positive_sources_separate (pull_hermitian B (pull_hermitian T hX))
  · intro h ρ _
    rw [h, Matrix.mul_zero, Matrix.trace_zero]

/-- Normalizing a positive source loses no uniform-response tests. -/
theorem normalized_uniform_iff {A E : Operator ι} (hA : A.IsHermitian)
    (hE : E.PosSemidef) (hne : E ≠ 0) (c : ℝ) :
    (∀ ρ : Operator ι, ρ.PosSemidef → ρ.trace = 1 → (ρ * E).trace ≠ 0 →
      (ρ * A).trace / (ρ * E).trace = (c : ℂ)) ↔ A = (c : ℂ) • E := by
  rw [← uniform_iff hA hE hne c]
  constructor
  · intro h ρ hρ hw
    have ht : ρ.trace ≠ 0 := by
      intro hz
      apply hw
      rw [hρ.trace_eq_zero_iff.mp hz, Matrix.zero_mul, Matrix.trace_zero]
    let z := ρ.trace⁻¹
    have hzn : z ≠ 0 := inv_ne_zero ht
    have hp : (z • ρ).PosSemidef := hρ.smul (inv_nonneg.mpr hρ.trace_nonneg)
    have hn : (z • ρ).trace = 1 := by simp [z, Matrix.trace_smul, ht]
    have hs (X : Operator ι) : ((z • ρ) * X).trace = z * (ρ * X).trace := by
      simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    have htest := h (z • ρ) hp hn (by rw [hs]; exact mul_ne_zero hzn hw)
    rwa [hs, hs, mul_div_mul_left _ _ hzn] at htest
  · intro h ρ hρ _ hw
    exact h ρ hρ hw

section SelectedOccurrence
open ChallengeIV PartVOccurrenceProducts PartVRegionalResponse PartVRegionalFourier
open PartVSourceDistanceResponse PartVEventStep

local instance (m : ℕ) : DecidableEq (Copies Source m) := copiesDecidableEq _ m

private theorem record_projection_tensor (x : ι → EventPoint) (y : EventPoint) :
    (projection x y : Operator (ι × κ)) = eventProjector x {y} ⊗ₖ (1 : Operator κ) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases hij : i = j <;> by_cases hab : a = b <;>
    simp [projection, eventProjector, Matrix.kroneckerMap_apply, hij, hab]

/-- In V.4's selected comparison U acts as identity on the record index.
Hence the actual shell-to-origin effect is the indicator of the joint record
condition. The incoming and receiving Fourier observations can differ. -/
theorem selected_shell_effect (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (μ : Fin 4) (aParent : PauliFourierAmplitude (1+L))
    (aChild : PauliFourierAmplitude L) (r : ℝ) :
    let U := (childComparison W k j L m μ).val
    let x := fun s : Word L × Copies Source m => incomingPosition L aParent μ s.1
    let y := pauliFourierEventPosition L aChild
    let Q := sourceShell x r
    let P : Operator (Word L × Copies Source m) := projection y 0
    effect (P * U * Q) = Matrix.diagonal (fun s =>
      if PartVDistanceResponse.spatialDistance (x s) 0 = r ∧ y s.1 = 0 then 1 else 0) := by
  intro U x y Q P
  have hP : Pᴴ = P := projection_star y 0
  have hPP : P * P = P := eventProjector_idempotent _ _
  have hQ : Qᴴ = Q := sourceShell_star x r
  have hU : Uᴴ * P * U = P := by
    change Uᴴ * projection y 0 * U = projection y 0
    rw [record_projection_tensor]
    simpa only [adjointAction, Matrix.conjTranspose_conjTranspose] using
      PartVEventRadialResponse.receiving_record_pullback W k L m j μ (eventProjector y {0})
  calc
    effect (P * U * Q) = Q * (Uᴴ * (P * P) * U) * Q := by
      simp only [effect, Matrix.conjTranspose_mul, hQ, hP, Matrix.mul_assoc]
    _ = Q * P * Q := by rw [hPP, hU]
    _ = _ := by
      dsimp only [Q, P, sourceShell, projection, eventProjector]
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext s
      by_cases hr : PartVDistanceResponse.spatialDistance (x s) 0 = r <;>
        by_cases hy : y s.1 = 0 <;> simp [hr, hy, eventIndicator]

/-- The shell-to-origin amplitude uses the parent/child Fourier positions
and the selected comparison of the same closed step. The incoming state
is its generated, generally unnormalized, correlated occurrence block. -/
theorem generated_shell_response (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (μ : Fin 4) (aParent : PauliFourierAmplitude (1+L))
    (aChild : PauliFourierAmplitude L) (r g : ℝ)
    (p H : Operator (Word L × Copies Source m)) :
    let ρ := incomingSource W k j L m μ
    let U := (childComparison W k j L m μ).val
    let x := fun s : Word L × Copies Source m => incomingPosition L aParent μ s.1
    let Q := sourceShell x r
    let P : Operator (Word L × Copies Source m) := projection (pauliFourierEventPosition L aChild) 0
    let T := P * U * Q
    (transfer U P (response p H g) ρ x r r = (ρ * pull T (response p H g)).trace) ∧
      ((T * ρ * Tᴴ).trace = (ρ * effect T).trace) ∧ 0 ≤ (ρ * effect T).trace := by
  dsimp only
  refine ⟨?_, arrival_weight _ _, weight_nonneg _ (incomingSource_positive W k j L m μ)⟩
  rw [← trace_pull]
  simp only [transfer, Matrix.conjTranspose_mul, sourceShell_star, projection_star,
    Matrix.mul_assoc]

/-- The actual hop-zero response to the joint source includes every
ordered shell pair, even when the same-shell numerators all vanish. -/
theorem generated_cross_shell_sum (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (μ : Fin 4) (aParent : PauliFourierAmplitude (1+L))
    (aChild : PauliFourierAmplitude L) (g : ℝ) (p H : Operator (Word L × Copies Source m)) :
    let ρ := incomingSource W k j L m μ
    let U := (childComparison W k j L m μ).val
    let x := fun s : Word L × Copies Source m => incomingPosition L aParent μ s.1
    let P : Operator (Word L × Copies Source m) := projection (pauliFourierEventPosition L aChild) 0
    (∑ r ∈ sourceDistances x, ∑ s ∈ sourceDistances x,
      transfer U P (response p H g) ρ x r s) =
      (ρ * pull (P * U) (response p H g)).trace := by
  dsimp only
  rw [full_source_distance_response, ← trace_pull]
  simp only [Matrix.conjTranspose_mul, projection_star, Matrix.mul_assoc]
end SelectedOccurrence

section Momentum
open ChallengeIV PartVMomentumSpectralApplication
variable {ν : Type} [Fintype ν] [DecidableEq ν]

/-- This test quantifies over all positive densities on the matched support.
The endpoint sums retain the independently specified local and incident roles. -/
theorem all_source_balance_iff_spectral_blocks (U : Matrix.unitaryGroup ν ℂ)
    (lm im lp ip : Operator ν) (hm : (lm + im).IsHermitian) (hp : (lp + ip).IsHermitian) :
    (∀ ρ : Operator ν, ρ.PosSemidef →
      ((U.val * ρ * U.valᴴ) * (lp + ip)).trace = (ρ * (lm + im)).trace) ↔
    ∀ a : Level hm, ∀ b : Level hp, a.val ≠ b.val →
      hermitianSpectralProjector hp b.val * U.val *
        hermitianSpectralProjector hm a.val = 0 := by
  rw [← total_balance_iff_spectral_blocks U lm im lp ip hm hp]
  have hres : adjointAction U.valᴴ lp - lm + (adjointAction U.valᴴ ip - im) =
      pull U.val (lp + ip) - (lm + im) := by
    simp only [adjointAction, pull, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hres]
  simp only [trace_pull]
  constructor
  · intro h
    apply positive_sources_separate ((pull_hermitian U.val hp).sub hm)
    intro ρ hρ
    rw [Matrix.mul_sub, Matrix.trace_sub, h ρ hρ, sub_self]
  · intro h ρ _
    rw [sub_eq_zero.mp h]
end Momentum

























end
end PartV6RangeCheck
