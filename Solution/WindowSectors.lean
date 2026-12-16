module
public import Solution.WindowGeometry
@[expose] public section

/-!
# Active summands and the curvature parameter

In the stationary Pauli representation, the two opposite orientations within
each of the pairs (t,z) and (x,y) share a sector exactly at scalar curvature 4.
The twelve off-diagonal units still generate the entire window algebra.
The scalar parameter selects a continuous half-arc of distinct parent operators.
-/

namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements SpatialDefectSource
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000
variable (p : Arc)

open BoundaryV2

theorem gap : 4 - 2 * r p = 4 * (p.A - p.B)^2 := by
  unfold r
  nlinarith [p.circle]

theorem peak : 2 * r p = 4 ↔ p.A = p.B := by
  rw [eq_comm, ← sub_eq_zero, gap]
  simp [sub_eq_zero]

theorem nontrivial : ((phase p)^2)^2 ≠ 1 := by
  intro e
  have w := congrArg (fun z : unitary ℂ => (z : ℂ)) e
  simp only [SubmonoidClass.coe_pow,OneMemClass.coe_one] at w
  have a := norm_phase p
  rw [w,sub_self,norm_zero] at a
  exact (rpos p).ne a

theorem resonance : (phase p ^ 2) ^ 4 = 1 ↔ 2 * r p = 4 := by
  constructor
  · intro e
    let w := ((phase p : ℂ)^2)^2
    have h : w^2 = 1 := by
      have a := congrArg (fun z : unitary ℂ => (z : ℂ)) e
      simp only [SubmonoidClass.coe_pow,OneMemClass.coe_one] at a
      simpa only [w,← pow_mul] using a
    have hn : w ≠ 1 := by
      intro hw
      exact nontrivial p (Subtype.ext (by simpa only [SubmonoidClass.coe_pow,OneMemClass.coe_one] using hw))
    have hw : w = -1 := (sq_eq_one_iff.mp h).resolve_left hn
    have e' : ‖w - 1‖ = r p := norm_phase p
    rw [hw,show (-1:ℂ) - 1 = -2 by ring] at e'
    norm_num at e'
    linarith
  · intro h
    have he := (peak p).mp h
    have hc := p.circle
    rw [he] at hc
    have h2 : (phase p : ℂ)^2 = Complex.I := by
      apply Complex.ext <;> norm_num [phase,pow_two,he]
      nlinarith [hc]
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow, OneMemClass.coe_one, h2]
    norm_num [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Complex.I_sq]

theorem projectors_injective : Function.Injective swapPhaseCellProjector := by
  intro C D h
  ext a
  have eq := congrArg (fun M : BoundaryDefect => M a a) h
  by_cases hc : a ∈ C <;> by_cases hd : a ∈ D <;>
    simp [swapPhaseCellProjector,hc,hd] at eq ⊢

def activeRows := stationaryGramDiagonalDefectSectors (spatialSwapParent (phase p))

theorem rows_spec (P : BoundaryDefect) :
    P ∈ activeRows p ↔
    IsMinimalCentralSectorProjection (stationaryGramSectorAlgebra (spatialSwapParent (phase p))) P ∧
    ∃ f, P * stationaryOrientedDefect (spatialSwapParent (phase p)) f ≠ 0 :=
  stationaryGramDiagonalDefectSectors_exhaustive _ (spatialSwapParent_unitary (phase p))
    (spatialSwapPlaquette_isDiagonal (phase p)) P

theorem rows (b : Bool) (h : 2 * r p = 4 ↔ b = true) :
    activeRows p = (swapPhaseRetainedRows b).image swapPhaseCellProjector :=
  swapPhaseRetainedRows_exact _ (nontrivial p) b ((resonance p).trans h)

theorem count :
    (activeRows p).card = if 2 * r p = 4 then 10 else 12 := by
  split
  · rename_i h
    rw [rows p true (by simp [h]), Finset.card_image_of_injective _ projectors_injective]
    exact swapPhaseRetainedRows_count.2
  · rename_i h
    rw [rows p false (by simp [h]), Finset.card_image_of_injective _ projectors_injective]
    exact swapPhaseRetainedRows_count.1

end
end PalomarChallenge.Part9Draft.ArcFamily

namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements SpatialDefectSource
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable (p : Arc)

open BoundaryV2

def paired (a : SwapTableCell) : Finset SwapTableCell :=
  if a = (0,3) ∨ a = (3,0) then {(0,3),(3,0)}
  else if a = (1,2) ∨ a = (2,1) then {(1,2),(2,1)}
  else {a}

theorem classes (a : SwapTableCell) (ha : a.1 ≠ a.2) :
    swapPhaseSectorCells false a = {a} ∧ swapPhaseSectorCells true a = paired a := by
  rcases a with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> first | exact False.elim (ha rfl) | decide

theorem generic_rank (h : 2 * r p ≠ 4) (P : BoundaryDefect) (hP : P ∈ activeRows p) :
    P.rank = 1 := by
  rw [rows p false (by simp [h])] at hP
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
  rw [swapPhaseCellProjector_rank, (classes a (Finset.mem_filter.mp ha).2).1,Finset.card_singleton]

theorem doublets (h : 2 * r p = 4) (P : BoundaryDefect) (hP : P ∈ activeRows p) :
    P.rank = 1 ∨ (P.rank = 2 ∧
      (P = swapPhaseCellProjector {(0,3),(3,0)} ∨ P = swapPhaseCellProjector {(1,2),(2,1)})) := by
  rw [rows p true (by simp [h])] at hP
  obtain ⟨C,hC,rfl⟩ := Finset.mem_image.mp hP
  obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hC
  rw [swapPhaseCellProjector_rank, (classes a (Finset.mem_filter.mp ha).2).2]
  unfold paired
  split
  · exact Or.inr ⟨by decide, Or.inl rfl⟩
  · split
    · exact Or.inr ⟨by decide, Or.inr rfl⟩
    · exact Or.inl (Finset.card_singleton _)

theorem at_peak (h : 2 * r p = 4) (a : SwapTableCell) (ha : a.1 ≠ a.2) :
    swapPhaseCellProjector (paired a) ∈ activeRows p := by
  rw [rows p true (by simp [h]), ← (classes a ha).2]
  exact Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩))

end
end PalomarChallenge.Part9Draft.ArcFamily

namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements SpatialDefectSource
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
variable (p : Arc)

abbrev Level := Set.Ioc (0 : ℝ) 4

def plusRoot (c : Level) := Real.sqrt (1 + c.val / 4)
def minusRoot (c : Level) := Real.sqrt (1 - c.val / 4)

theorem root_squares (c : Level) :
    (plusRoot c)^2 = 1 + c.val/4 ∧ (minusRoot c)^2 = 1 - c.val/4 :=
  ⟨Real.sq_sqrt (by linarith [c.property.1]),Real.sq_sqrt (by linarith [c.property.2])⟩

def atLevel (c : Level) : Arc where
  A := (plusRoot c + minusRoot c)/2
  B := (plusRoot c - minusRoot c)/2
  ha := by
    have hp : 0 < plusRoot c := Real.sqrt_pos.mpr (by linarith [c.property.1])
    have hm : 0 ≤ minusRoot c := Real.sqrt_nonneg _
    linarith
  hb := by
    have hp : 0 ≤ plusRoot c := Real.sqrt_nonneg _
    obtain ⟨h₁,h₂⟩ := root_squares c
    nlinarith [c.property.1, Real.sqrt_nonneg (1 - c.val / 4)]
  circle := by
    obtain ⟨h₁,h₂⟩ := root_squares c
    nlinarith

theorem parameter (c : Level) : 2 * r (atLevel c) = c.val := by
  obtain ⟨h₁,h₂⟩ := root_squares c
  unfold r atLevel
  dsimp
  nlinarith

theorem continuous_parameter :
    Continuous (fun c : Level => ((phase (atLevel c)) : ℂ)) := by
  change Continuous (fun c : Level => ((((plusRoot c + minusRoot c) / 2 : ℝ) : ℂ) +
    (((plusRoot c - minusRoot c) / 2 : ℝ) : ℂ) * Complex.I))
  unfold plusRoot minusRoot
  fun_prop

theorem continuous_transport (μ i j : Fin 4) :
    Continuous (fun c : Level => transport (atLevel c) μ i j) := by
  have ha : ∀ c : Level, (plusRoot c + minusRoot c) / 2 ≠ 0 :=
    fun c => (atLevel c).ha.ne'
  have hb : ∀ c : Level, plusRoot c + minusRoot c ≠ 0 := by
    intro c hc
    exact ha c (by rw [hc,zero_div])
  have hp : Continuous plusRoot := by unfold plusRoot; fun_prop
  have hm : Continuous minusRoot := by unfold minusRoot; fun_prop
  fin_cases μ <;> fin_cases i <;> fin_cases j <;>
    simp [transport,atLevel] <;> fun_prop (disch := first | exact ha | exact hb | norm_num)

theorem invariant (c : Level) (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (geometry (atLevel c)) k j L η = c.val :=
  (scalar _ k j L η).trans (parameter c)

theorem distinct_geometry : Function.Injective (fun c : Level => geometry (atLevel c)) := by
  intro a b h
  dsimp only at h
  apply Subtype.ext
  rw [← invariant a 0 () 0 (), ← invariant b 0 () 0 (), h]

theorem distinct_parent : Function.Injective (fun c : Level => parent (atLevel c)) := by
  intro a b h
  dsimp only at h
  have h₁ := source_value (atLevel a) 0 ()
  rw [h] at h₁
  have h₂ := (source_value (atLevel b) 0 ()).symm.trans h₁
  have e := congrArg (fun M : EventMatrix => M 3 3) h₂
  norm_num at e
  apply Subtype.ext
  rw [← parameter a,← parameter b,e]

theorem family (c : Level) :
    UnitaryDirections (parent (atLevel c)) ∧
    RealizesGeometry (parent (atLevel c)) (geometry (atLevel c)) ∧
    FieldIdentity (parent (atLevel c)) (geometry (atLevel c)) ∧
    (∀ k j L η, leafScalar (geometry (atLevel c)) k j L η = c.val) ∧
    (activeRows (atLevel c)).card = if c.val = 4 then 10 else 12 :=
  ⟨parent_unitary _, realizes_geometry _, field _, invariant c, by rw [count,parameter]⟩

end
end PalomarChallenge.Part9Draft.ArcFamily

namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft Part10Draft GaugeStatements
open ParentDerivedGeneral ParentDerivedFullCarrier
open scoped Matrix
noncomputable section
set_option autoImplicit false
variable (u : Arc)
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

theorem pauli_face (k : ℕ) (j : Word k) (p : ChallengeIV.Face) :
    markedPauliCoordinates (W (sourceParent (parent u) (parent_unitary u) k j) p) =
    BoundaryV2.stationaryPauliParentPlaquette (BoundaryV2.spatialSwapParent (phase u))
      (BoundaryV2.orientedPlaquetteEquiv.symm p) := by
  let φ := markedPauliCoordinates
  have hu (a : Fin 4) : φ (childWindow (parent u) k j a) = (swapChild u) a := by
    change BoundaryV2.boundaryInPauliCoordinates (windowBoundaryCoordinates (childWindow (parent u) k j a)) = _
    rw [childWindow_boundary, parent, StarAlgEquiv.apply_symm_apply]
    rfl
  change φ (childWindow (parent u) k j p.val.1 * childWindow (parent u) k j p.val.2 *
    (childWindow (parent u) k j p.val.1)ᴴ * (childWindow (parent u) k j p.val.2)ᴴ) = _
  simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, hu,
    BoundaryV2.stationaryPauliParentPlaquette, Equiv.apply_symm_apply]
  rfl

theorem all_faces_commute (k : ℕ) (j : Word k) (p q : ChallengeIV.Face) :
    Commute (W (sourceParent (parent u) (parent_unitary u) k j) p)
      (W (sourceParent (parent u) (parent_unitary u) k j) q) := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (W (sourceParent (parent u) (parent_unitary u) k j) p *
    W (sourceParent (parent u) (parent_unitary u) k j) q) =
    markedPauliCoordinates (W (sourceParent (parent u) (parent_unitary u) k j) q * W (sourceParent (parent u) (parent_unitary u) k j) p)
  simp only [map_mul, pauli_face]
  rw [BoundaryV2.spatialSwapPlaquette_isDiagonal (phase u) (BoundaryV2.orientedPlaquetteEquiv.symm p),
    BoundaryV2.spatialSwapPlaquette_isDiagonal (phase u) (BoundaryV2.orientedPlaquetteEquiv.symm q),
    Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
  exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)

theorem face_fixes_pauli (k : ℕ) (j : Word k) (p : ChallengeIV.Face) (s : Fin 4) :
    act (faceD (sourceParent (parent u) (parent_unitary u) k j) p) (pauliLine s) = 0 := by
  let U := W (sourceParent (parent u) (parent_unitary u) k j) p
  have hP : markedPauliCoordinates (pauliLine s) = BoundaryV2.boundaryMatrixUnit s s :=
    BoundaryV2.boundaryInPauliCoordinates_pauliLine s
  have hc : Commute U (pauliLine s) := by
    apply markedPauliCoordinates.injective
    change markedPauliCoordinates (U * pauliLine s) = markedPauliCoordinates (pauliLine s * U)
    simp only [map_mul, hP, U, pauli_face]
    rw [BoundaryV2.spatialSwapPlaquette_isDiagonal (phase u) (BoundaryV2.orientedPlaquetteEquiv.symm p)]
    have hdiag : BoundaryV2.boundaryMatrixUnit s s = Matrix.diagonal (Pi.single s (1 : ℂ)) := by
      ext a b
      by_cases ha : a = s <;> by_cases hb : b = s <;> by_cases hab : a = b <;>
        simp_all [BoundaryV2.boundaryMatrixUnit, Matrix.single_apply] <;> exact Ne.symm (by assumption)
    rw [hdiag, Matrix.diagonal_mul_diagonal', Matrix.diagonal_mul_diagonal']
    exact congrArg Matrix.diagonal (funext fun i => mul_comm _ _)
  change act (barred U - 1) (pauliLine s) = 0
  rw [act_subtract, act_one, barred_apply, adjointAction, hc.eq,
    Matrix.mul_assoc, (w_unitary (sourceParent (parent u) (parent_unitary u) k j) p).2, Matrix.mul_one, sub_self]
end
end PalomarChallenge.Part9Draft.ArcFamily
namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements
open scoped Matrix
noncomputable section
set_option autoImplicit false
variable (u : Arc)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

/-- In Pauli coordinates the two nontrivial faces separate every pair of lines. -/
private theorem separating_face (a b : Fin 4) (hab : a ≠ b) :
    ∃ (n : Fin 6) (w : Fin 4 → ℂ),
      BoundaryV2.spatialSwapPlaquetteInPauli (phase u) n = Matrix.diagonal w ∧
      w a * star (w b) - 1 ≠ 0 := by
  have h2 : BoundaryV2.spatialSwapPlaquetteInPauli (phase u) 2 =
      Matrix.diagonal ![1, star ((phase u) : ℂ) ^ 2, ((phase u) : ℂ) ^ 2, 1] := rfl
  have h3 : BoundaryV2.spatialSwapPlaquetteInPauli (phase u) 3 =
      Matrix.diagonal ![star ((phase u) : ℂ) ^ 2, 1, 1, ((phase u) : ℂ) ^ 2] := rfl
  have h4 : ((phase u : ℂ)^2)^2 ≠ 1 := by
    intro h
    apply nontrivial u
    apply Subtype.ext
    simpa only [SubmonoidClass.coe_pow,OneMemClass.coe_one] using h
  have hsq : (phase u : ℂ)^2 ≠ 1 := fun e => h4 (by rw [e, one_pow])
  have h4s : (star (phase u : ℂ)^2)^2 ≠ 1 := by
    intro e
    apply h4
    simpa only [star_pow,star_star,star_one] using congrArg star e
  have hs : star (phase u : ℂ)^2 ≠ 1 := fun e => h4s (by rw [e, one_pow])
  fin_cases a <;> fin_cases b
  · exact False.elim (hab rfl)
  · refine ⟨3, _, h3, ?_⟩
    change star (phase u : ℂ)^2 * star (1) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using hs
  · refine ⟨3, _, h3, ?_⟩
    change star (phase u : ℂ)^2 * star (1) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using hs
  · refine ⟨3, _, h3, ?_⟩
    change star (phase u : ℂ)^2 * star ((phase u : ℂ)^2) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using h4s
  · refine ⟨2, _, h2, ?_⟩
    change star (phase u : ℂ)^2 * star (1) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using hs
  · exact False.elim (hab rfl)
  · refine ⟨2, _, h2, ?_⟩
    change star (phase u : ℂ)^2 * star ((phase u : ℂ)^2) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using h4s
  · refine ⟨2, _, h2, ?_⟩
    change star (phase u : ℂ)^2 * star (1) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using hs
  · refine ⟨2, _, h2, ?_⟩
    change (phase u : ℂ)^2 * star (1) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using hsq
  · refine ⟨2, _, h2, ?_⟩
    change (phase u : ℂ)^2 * star (star (phase u : ℂ)^2) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using h4
  · exact False.elim (hab rfl)
  · refine ⟨2, _, h2, ?_⟩
    change (phase u : ℂ)^2 * star (1) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using hsq
  · refine ⟨3, _, h3, ?_⟩
    change (phase u : ℂ)^2 * star (star (phase u : ℂ)^2) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using h4
  · refine ⟨3, _, h3, ?_⟩
    change (phase u : ℂ)^2 * star (1) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using hsq
  · refine ⟨3, _, h3, ?_⟩
    change (phase u : ℂ)^2 * star (1) - 1 ≠ 0
    simpa only [sub_ne_zero, star_one, star_pow, star_star, mul_one, one_mul, ← sq] using hsq
  · exact False.elim (hab rfl)

private theorem face_in_pauli (k : ℕ) (j : Word k) (n : Fin 6) (X : BoundaryV2.BoundaryMatrix) :
    let f := (BoundaryV2.orientedPlaquetteEquiv n).val
    markedPauliCoordinates (act (windowDefect (parent u) k j f.1 f.2)
      (markedPauliCoordinates.symm X)) =
      BoundaryV2.adjointAction (BoundaryV2.spatialSwapPlaquetteInPauli (phase u) n) X - X := by
  dsimp only
  unfold windowDefect plaquetteDefect
  rw [act_sub, act_one, barred_apply]
  have hc (μ : Fin 4) : markedPauliCoordinates (childWindow (parent u) k j μ) = (swapChild u) μ := by
    change BoundaryV2.boundaryInPauliCoordinates (windowBoundaryCoordinates (childWindow (parent u) k j μ)) = _
    rw [childWindow_boundary, parent, StarAlgEquiv.apply_symm_apply]
    rfl
  have hw : markedPauliCoordinates (plaquette
    (childWindow (parent u) k j (BoundaryV2.orientedPlaquetteEquiv n).val.1)
    (childWindow (parent u) k j (BoundaryV2.orientedPlaquetteEquiv n).val.2)) =
    BoundaryV2.spatialSwapPlaquetteInPauli (phase u) n := by
    simp only [plaquette, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hc]
    exact BoundaryV2.spatialSwapParent_plaquette _ _
  simp only [adjointAction, map_sub, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hw,
    StarAlgEquiv.apply_symm_apply, BoundaryV2.adjointAction]

private theorem recover_unit (D : Superoperator WindowIndex) (X : BoundaryV2.BoundaryMatrix)
    (c : ℂ) (hc : c ≠ 0)
    (he : markedPauliCoordinates (act D (markedPauliCoordinates.symm X)) = c • X) :
    ∃ Y : WindowOperator, act D Y = markedPauliCoordinates.symm X := by
  refine ⟨c⁻¹ • markedPauliCoordinates.symm X, ?_⟩
  have hmul (U : WindowOperator) : act D (c⁻¹ • U) = c⁻¹ • act D U :=
    (linearAct D).map_smul _ _
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (act D (c⁻¹ • markedPauliCoordinates.symm X)) =
    markedPauliCoordinates (markedPauliCoordinates.symm X)
  have hφ (U : WindowOperator) : markedPauliCoordinates (c⁻¹ • U) =
      c⁻¹ • markedPauliCoordinates U := markedPauliCoordinates.toAlgEquiv.toLinearMap.map_smul _ _
  rw [hmul, hφ, he, StarAlgEquiv.apply_symm_apply, inv_smul_smul₀ hc]

/-- Every off-diagonal Pauli matrix unit is already in one actual defect image. -/
theorem swap_offdiagonal_image (k : ℕ) (j : Word k) (a b : Fin 4) (hab : a ≠ b) :
    ∃ (μ ν : Fin 4), μ < ν ∧ ∃ X : WindowOperator,
      act (windowDefect (parent u) k j μ ν) X =
        markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit a b) := by
  obtain ⟨n,w,hw,hne⟩ := (separating_face u) a b hab
  let f := BoundaryV2.orientedPlaquetteEquiv n
  let X := BoundaryV2.boundaryMatrixUnit a b
  let c := w a * star (w b) - 1
  have h : markedPauliCoordinates (act (windowDefect (parent u) k j f.val.1 f.val.2)
      (markedPauliCoordinates.symm X)) = c • X := by
    rw [(face_in_pauli u) k j n X, hw, BoundaryV2.adjointAction_diagonal_boundaryMatrixUnit]
    simp only [c, X, sub_smul, one_smul]
  exact ⟨f.val.1, f.val.2, f.property,
    recover_unit (windowDefect (parent u) k j f.val.1 f.val.2) X c hne h⟩

theorem swap_active_offdiagonal (k : ℕ) (j : Word k) (a b : Fin 4) (hab : a ≠ b) :
    act (typeSupport (parent u) k j) (markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit a b)) =
      markedPauliCoordinates.symm (BoundaryV2.boundaryMatrixUnit a b) := by
  obtain ⟨μ,ν,hμν,X,hX⟩ := (swap_offdiagonal_image u) k j a b hab
  rw [← hX]
  exact (derived_type_resolution (parent u) (parent_unitary u) k j).2.2.2.2 μ ν hμν X

theorem swap_kills_diagonal (k : ℕ) (j : Word k) (s : Fin 4) :
    act (typeSupport (parent u) k j) (pauliLine s) = 0 := by
  apply typeSupport_kills_common_fixed (parent u) (parent_unitary u) k j (pauliLine s)
  · exact CommutingWindowFaces.faceD_central _ ((all_faces_commute u) k j)
  · exact fun p => (face_fixes_pauli u) k j p s

/-- The swap family at the same phase as the source and geometry generates
all matrix units in the ternary hull, at every history. -/
theorem swap_defectSpace (k : ℕ) (j : Word k) :
    defectSpace (parent u) k j = ⊤ := by
  let φ := markedPauliCoordinates
  let D := (defectSpace (parent u) k j).map φ.toAlgEquiv.toLinearEquiv.toLinearMap
  have hoff (a b : Fin 4) (hab : a ≠ b) : BoundaryV2.boundaryMatrixUnit a b ∈ D := by
    obtain ⟨μ,ν,_,X,hX⟩ := (swap_offdiagonal_image u) k j a b hab
    refine ⟨act (windowDefect (parent u) k j μ ν) X,
      windowDefect_image_mem (parent u) (parent_unitary u) k j μ ν X, ?_⟩
    change markedPauliCoordinates (act (windowDefect (parent u) k j μ ν) X) = _
    rw [hX, StarAlgEquiv.apply_symm_apply]
  have hclosed : BoundaryV2.IsTernaryClosed D := by
    rintro X Y Z ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ ⟨z,hz,rfl⟩
    refine ⟨x*yᴴ*z, defectSpace_closed (parent u) (parent_unitary u) k j x hx y hy z hz, ?_⟩
    change φ (x*yᴴ*z) = φ x * (φ y)ᴴ * φ z
    simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star]
  have hall : D = ⊤ := (BoundaryV2.ternaryHull_eq_self hclosed).symm.trans
    (BoundaryV2.ternaryHull_eq_top_of_offDiagonalMatrixUnits D hoff)
  apply top_unique
  intro X _
  have hm : φ X ∈ D := by rw [hall]; exact Submodule.mem_top
  obtain ⟨Y,hY,hYX⟩ := hm
  have heq : Y = X := φ.injective hYX
  exact heq ▸ hY

theorem swap_marked_complete (k : ℕ) (j : Word k) (s : Fin 4) :
    MarkedComplete (parent u) k j s := by
  change (defectSpace (parent u) k j).map
    (linearAct (twoSided spatialProjection (plusProjection s))) = _
  rw [swap_defectSpace, Submodule.map_top]
  rfl
end
end PalomarChallenge.Part9Draft.ArcFamily
