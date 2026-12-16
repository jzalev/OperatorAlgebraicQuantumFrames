module
public import Solution.JointBase
@[expose] public section

/-!
# The geometry and source of a spatial swap

The parent exchanges the two spatial lines x and y with phase A + iB, where
A and B are positive and A² + B² = 1. Its four children act on one tangent
subspace. The scalar curvature is 8AB and the spatial defect amplitude is 4AB.
The field identity holds at every finite horizon with the original normalization.
-/

namespace PalomarChallenge.Part9Draft.ArcFamily
open Part8Draft GaugeStatements
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

structure Arc where
  A : ℝ
  B : ℝ
  ha : 0 < A
  hb : 0 < B
  circle : A^2 + B^2 = 1

variable (p : Arc)

def phase : unitary ℂ :=
  ⟨(p.A : ℂ) + p.B * Complex.I, by
    constructor <;> apply Complex.ext <;>
      norm_num [Complex.star_def] <;> nlinarith [p.circle]⟩

def r : ℝ := 4 * p.A * p.B

theorem rpos : 0 < r p := mul_pos (mul_pos (by norm_num) p.ha) p.hb

private def phaseSwapPauli : BoundaryV2.BoundaryMatrix :=
  !![1,0,0,0; 0,0,1,0; 0,((phase p) : ℂ),0,0; 0,0,0,1]

def swapChild (μ : Fin 4) : BoundaryV2.BoundaryMatrix :=
  BoundaryV2.stationaryPauliFourWindow (BoundaryV2.spatialSwapParent (phase p)) μ

private theorem swapChild_formula (μ : Fin 4) : (swapChild p) μ =
    BoundaryV2.adjointAction (BoundaryV2.leftPauliInPauliBasis μ) (phaseSwapPauli p) := by
  rw [← BoundaryV2.boundaryWindowBranch_inPauliBasis]
  change BoundaryV2.adjointAction BoundaryV2.windowPauliFrameᴴ
    (BoundaryV2.adjointAction (BoundaryV2.boundaryWindowBranch μ)
      (BoundaryV2.adjointAction BoundaryV2.windowPauliFrame (phaseSwapPauli p))) = _
  rw [BoundaryV2.adjointAction_comp, BoundaryV2.adjointAction_comp]
  simp only [BoundaryV2.boundaryInPauliCoordinates, BoundaryV2.adjointAction,
    Matrix.conjTranspose_conjTranspose]

private def twoChildren (q : Fin 2) : BoundaryV2.BoundaryMatrix :=
  ![!![0,0,0,-Complex.I; 0,1,0,0; 0,0,1,0; Complex.I * ((phase p) : ℂ),0,0,0],
    !![0,0,0,Complex.I * ((phase p) : ℂ); 0,1,0,0; 0,0,1,0; -Complex.I,0,0,0]] q

private theorem twoChildren_eq (q : Fin 2) : (swapChild p) (![1,2] q) = (twoChildren p) q := by
  rw [(swapChild_formula p)]
  ext a b
  fin_cases q <;> fin_cases a <;> fin_cases b <;>
    norm_num [twoChildren, BoundaryV2.adjointAction, BoundaryV2.leftPauliInPauliBasis,
      phaseSwapPauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
  ring

def tangentX : BoundaryV2.BoundaryMatrix := !![0,0,0,1; 0,0,0,0; 0,0,0,0; 1,0,0,0]
def tangentY : BoundaryV2.BoundaryMatrix :=
  !![0,0,0,-Complex.I; 0,0,0,0; 0,0,0,0; Complex.I,0,0,0]

def transport : Fin 4 → EventMatrix := ![1,
  !![1/p.A,0,0,-p.B/p.A; 0,-p.A,-p.B,0; 0,-p.B,p.A,0; p.B/p.A,0,0,-1/p.A],
  !![1/p.A,0,0,-p.B/p.A; 0,-p.A,p.B,0; 0,p.B,p.A,0; p.B/p.A,0,0,-1/p.A], 1]

theorem transport_lorentz (μ : Fin 4) :
    ((transport p) μ)ᵀ * minkowskiForm * (transport p) μ = minkowskiForm := by
  have ha := p.ha.ne'
  have hc := p.circle
  ext a b
  fin_cases μ <;> fin_cases a <;> fin_cases b <;>
    norm_num [transport, minkowskiForm, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.one_apply] <;>
    field_simp <;> nlinarith

def tangentPauli (a : Fin 4) : BoundaryV2.BoundaryMatrix :=
  ![Matrix.diagonal ![1,0,0,0], tangentX, tangentY, Matrix.diagonal ![-1/(p.B : ℂ),0,0,(p.A : ℂ)/p.B]] a

private def fourChildren : Fin 4 → BoundaryV2.BoundaryMatrix :=
  ![(phaseSwapPauli p),(twoChildren p) 0,(twoChildren p) 1,
    !![1,0,0,0; 0,0,-((phase p) : ℂ),0; 0,-1,0,0; 0,0,0,1]]

private theorem swapChild_all (μ : Fin 4) : (swapChild p) μ = (fourChildren p) μ := by
  fin_cases μ
  · rw [(swapChild_formula p)]
    simp [BoundaryV2.leftPauliInPauliBasis,BoundaryV2.adjointAction,fourChildren]
  · exact (twoChildren_eq p) 0
  · exact (twoChildren_eq p) 1
  · rw [(swapChild_formula p)]
    ext a b
    fin_cases a <;> fin_cases b <;>
      norm_num [fourChildren, BoundaryV2.adjointAction, BoundaryV2.leftPauliInPauliBasis,
        phaseSwapPauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four]
    ring_nf
    norm_num [Complex.I_sq]

theorem swap_transport_basis (μ a : Fin 4) :
    BoundaryV2.adjointAction ((swapChild p) μ) ((tangentPauli p) a) =
    ∑ b : Fin 4, ((transport p) μ b a : ℂ) • (tangentPauli p) b := by
  rw [(swapChild_all p)]
  have ha := p.ha.ne'
  have hb := p.hb.ne'
  have hc := p.circle
  ext i j
  fin_cases μ <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [fourChildren,twoChildren,tangentPauli,tangentX,tangentY,transport,
      phaseSwapPauli,phase, BoundaryV2.adjointAction, Matrix.mul_apply,
      Matrix.conjTranspose_apply,Matrix.one_apply,Matrix.diagonal_apply,Fin.sum_univ_four,
      Matrix.vecMul,dotProduct,Complex.star_def, ← Complex.ofReal_div, ← Complex.ofReal_neg] <;>
    apply Complex.ext <;>
    norm_num [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im, Complex.div_ofReal_re,Complex.div_ofReal_im] <;>
    field_simp <;> first | ring1 | nlinarith [congrArg (fun t => p.A*t) hc, congrArg (fun t => p.B*t) hc]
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
def parent : ParentDirections := fun _ _ =>
  windowBoundaryCoordinates.symm (BoundaryV2.spatialSwapParent (phase p))

theorem parent_unitary : UnitaryDirections (parent p) := by
  intro k j
  constructor
  · apply windowBoundaryCoordinates.injective
    change windowBoundaryCoordinates (((parent p) k j)ᴴ * (parent p) k j) = windowBoundaryCoordinates 1
    simpa only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, map_one,
      parent, StarAlgEquiv.apply_symm_apply] using (BoundaryV2.spatialSwapParent_unitary (phase p)).1
  · apply windowBoundaryCoordinates.injective
    change windowBoundaryCoordinates ((parent p) k j * ((parent p) k j)ᴴ) = windowBoundaryCoordinates 1
    simpa only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, map_one,
      parent, StarAlgEquiv.apply_symm_apply] using (BoundaryV2.spatialSwapParent_unitary (phase p)).2

def tangentInPauli : EventPoint →ₗ[ℝ] BoundaryV2.BoundaryMatrix where
  toFun x := ∑ a, (x a : ℝ) • (tangentPauli p) a
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, smul_smul]

def tangent : EventPoint →ₗ[ℝ] WindowOperator :=
  (markedPauliCoordinates.symm.toAlgEquiv.toLinearMap.restrictScalars ℝ).comp (tangentInPauli p)

private theorem tangentInPauli_injective : Function.Injective (tangentInPauli p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h00 := congrArg (fun X : BoundaryV2.BoundaryMatrix => (X 0 0).re) hx
  have h33 := congrArg (fun X : BoundaryV2.BoundaryMatrix => (X 3 3).re) hx
  have h03r := congrArg (fun X : BoundaryV2.BoundaryMatrix => (X 0 3).re) hx
  have h03i := congrArg (fun X : BoundaryV2.BoundaryMatrix => (X 0 3).im) hx
  simp only [tangentInPauli, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_four,
    Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_im,
    add_zero, Complex.add_re, Complex.add_im] at h00 h33 h03r h03i
  change x 0 * 1 + x 1 * 0 + x 2 * 0 + x 3 * (-1/(p.B:ℂ)).re = 0 at h00
  change x 0 * 0 + x 1 * 0 + x 2 * 0 + x 3 * ((p.A:ℂ)/p.B).re = 0 at h33
  change x 0 * 0 + x 1 * 1 + x 2 * (-Complex.I).re + x 3 * 0 = 0 at h03r
  change x 0 * 0 + x 1 * 0 + x 2 * (-Complex.I).im + x 3 * 0 = 0 at h03i
  have ha := p.ha.ne'
  have hb := p.hb.ne'
  norm_num [Complex.div_ofReal_re,ha,hb] at h00 h33 h03r h03i
  funext i
  fin_cases i
  · change x 0 = 0
    rw [h33] at h00
    simpa using h00
  · exact h03r
  · exact h03i
  · exact h33

theorem tangent_injective : Function.Injective (tangent p) :=
  markedPauliCoordinates.symm.injective.comp (tangentInPauli_injective p)

theorem temporal_line : (tangent p) ![1,0,0,0] = pauliLine 0 := by
  apply markedPauliCoordinates.injective
  change markedPauliCoordinates (markedPauliCoordinates.symm _) = _
  rw [StarAlgEquiv.apply_symm_apply]
  change (tangentInPauli p) ![1,0,0,0] = BoundaryV2.boundaryInPauliCoordinates (BoundaryV2.windowToBoundary (pauliLine 0))
  rw [show (pauliLine 0 : WindowOperator) = BoundaryV2.pauliLine 0 from rfl,
    BoundaryV2.boundaryInPauliCoordinates_temporal]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [tangentInPauli, tangentPauli, Fin.sum_univ_four,
    BoundaryV2.rootedTemporalProjector]

private theorem child_pauli (k : ℕ) (j : Word k) (μ : Fin 4) :
    markedPauliCoordinates (childWindow (parent p) k j μ) = (swapChild p) μ := by
  change BoundaryV2.boundaryInPauliCoordinates (windowBoundaryCoordinates (childWindow (parent p) k j μ)) = _
  rw [childWindow_boundary, parent, StarAlgEquiv.apply_symm_apply]
  rfl

private theorem tangentInPauli_step (μ : Fin 4) (v : EventPoint) :
    BoundaryV2.adjointAction ((swapChild p) μ) ((tangentInPauli p) v) =
      (tangentInPauli p) ((transport p) μ *ᵥ v) := by
  change ((swapChild p) μ * (∑ a, (v a : ℝ) • (tangentPauli p) a)) * ((swapChild p) μ)ᴴ = _
  rw [Matrix.mul_sum, Matrix.sum_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul]
  change (∑ a, (v a : ℝ) • BoundaryV2.adjointAction ((swapChild p) μ) ((tangentPauli p) a)) = _
  simp only [swap_transport_basis, Finset.smul_sum]
  rw [Finset.sum_comm]
  change _ = ∑ b, (((transport p) μ *ᵥ v) b : ℝ) • (tangentPauli p) b
  apply Finset.sum_congr rfl
  intro b _
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, Matrix.mulVec, dotProduct]
  change _ = ((∑ i, (transport p) μ b i * v i : ℝ) : ℂ) • (tangentPauli p) b
  rw [Complex.ofReal_sum, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  simp [mul_comm]

theorem step_action (k : ℕ) (j : Word k) (μ : Fin 4) (v : EventPoint) :
    act (barred (childWindow (parent p) k j μ)) ((tangent p) v) = (tangent p) ((transport p) μ *ᵥ v) := by
  apply markedPauliCoordinates.injective
  rw [barred_apply]
  change markedPauliCoordinates ((childWindow (parent p) k j μ) * (tangent p) v * (childWindow (parent p) k j μ)ᴴ) =
    markedPauliCoordinates (markedPauliCoordinates.symm _)
  simp only [map_mul, ← Matrix.star_eq_conjTranspose, map_star, child_pauli,
    tangent, LinearMap.comp_apply, LinearMap.restrictScalars_apply, AlgEquiv.toLinearMap_apply,
    StarAlgEquiv.coe_toAlgEquiv, StarAlgEquiv.apply_symm_apply]
  exact (tangentInPauli_step p) μ v

def area (a b : Fin 4) : ℝ :=
  (if a = 1 then 1 else 0) * (if b = 2 then 1 else 0) -
  (if a = 2 then 1 else 0) * (if b = 1 then 1 else 0)

theorem commutator_components (μ ν a b : Fin 4) :
    ((transport p) μ * (transport p) ν - (transport p) ν * (transport p) μ) a b =
      (-r p : ℝ) * area a b * area μ ν := by
  fin_cases μ <;> fin_cases ν <;> fin_cases a <;> fin_cases b <;>
    norm_num [transport, area, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four] <;> unfold r <;> ring

theorem curvature_nonzero :
    ((transport p) 1 * (transport p) 2 - (transport p) 2 * (transport p) 1) *ᵥ Pi.single 1 (1 : ℝ) ≠ 0 := by
  intro h
  have he := congrFun h 2
  rw [Matrix.mulVec_single_one] at he
  change ((transport p) 1 * (transport p) 2 - (transport p) 2 * (transport p) 1) 2 1 = 0 at he
  rw [(commutator_components p)] at he
  norm_num [area, (rpos p).ne'] at he

theorem lowering (a b μ ν : Fin 4) :
    ∑ z, minkowskiForm a z * ((transport p) μ * (transport p) ν - (transport p) ν * (transport p) μ) z b =
      (r p : ℝ) * area a b * area μ ν := by
  simp only [commutator_components]
  fin_cases a <;> fin_cases b <;>
    norm_num [area, minkowskiForm, Matrix.diagonal_apply, Fin.sum_univ_four]

theorem intrinsic_riemann : RiemannSymmetries
    (fun a b μ ν => ∑ z, minkowskiForm a z *
      ((transport p) μ * (transport p) ν - (transport p) ν * (transport p) μ) z b) := by
  simp only [lowering, RiemannSymmetries, area]
  refine ⟨?_,?_,?_,?_⟩ <;> intro a b c d <;> ring
def geometry : EventRepresentation :=
  rootedRepresentation (fun _ _ => (transport p)) (fun _ _ => (tangent p))

private theorem transport_invertible (μ : Fin 4) : ((transport p) μ).det ≠ 0 := by
  intro hz
  have hm := congrArg Matrix.det ((transport_lorentz p) μ)
  rw [Matrix.det_mul, hz, mul_zero] at hm
  norm_num [minkowskiForm, Matrix.det_diagonal, Fin.prod_univ_four] at hm

/-- Every geometry field of the challenge, on one history family
and at every finite horizon. -/
theorem realizes_geometry : RealizesGeometry (parent p) (geometry p) :=
  geometry_of_single_parent _ ((parent_unitary p) 0 ()) _ _ (tangent_injective p) (temporal_line p)
    (transport_invertible p) (transport_lorentz p) ((step_action p) 0 ()) (intrinsic_riemann p)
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

private theorem face_amplitude (k : ℕ) (j : Word k) (n : Fin 6) (c : Fin 4) :
    let f := (BoundaryV2.orientedPlaquetteEquiv n).val
    defectAmplitude (windowDefect (parent p) k j) f.1 f.2 c =
      (BoundaryV2.adjointAction
        (BoundaryV2.spatialSwapPlaquetteInPauli (phase p) n)
        (BoundaryV2.boundaryMatrixUnit 0 c) - BoundaryV2.boundaryMatrixUnit 0 c) 0 c := by
  dsimp only
  unfold defectAmplitude windowDefect plaquetteDefect
  rw [act_sub, act_one, barred_apply]
  have hc (μ : Fin 4) : markedPauliCoordinates (childWindow (parent p) k j μ) = (swapChild p) μ := by
    change BoundaryV2.boundaryInPauliCoordinates (windowBoundaryCoordinates (childWindow (parent p) k j μ)) = _
    rw [childWindow_boundary, parent, StarAlgEquiv.apply_symm_apply]
    rfl
  have hw : markedPauliCoordinates (plaquette
    (childWindow (parent p) k j (BoundaryV2.orientedPlaquetteEquiv n).val.1)
    (childWindow (parent p) k j (BoundaryV2.orientedPlaquetteEquiv n).val.2)) =
    BoundaryV2.spatialSwapPlaquetteInPauli (phase p) n := by
    simp only [plaquette,map_mul,← Matrix.star_eq_conjTranspose,map_star,hc]
    exact BoundaryV2.spatialSwapParent_plaquette _ _
  simp only [adjointAction, map_sub, map_mul, ← Matrix.star_eq_conjTranspose, map_star, hw,
    StarAlgEquiv.apply_symm_apply, BoundaryV2.adjointAction]

theorem norm_phase :
    ‖((phase p : ℂ)^2)^2 - 1‖ = r p := by
  let u : ℂ := (phase p : ℂ)^2
  have hu : star u * u = 1 := ((phase p)^2).property.1
  have hun : ‖u‖ = 1 := by
    have eq := congrArg norm hu
    rw [norm_mul, norm_star, norm_one] at eq
    nlinarith [norm_nonneg u]
  have h : u^2 - 1 = (u - star u) * u := by rw [sub_mul,hu,pow_two]
  have h0 : u - star u = ((r p : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> norm_num [u,phase,r,Complex.star_def,pow_two]
    ring
  rw [h, norm_mul, hun, mul_one, h0, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (rpos p)]

private theorem norm_diagonal_phase :
    ‖((star (phase p : ℂ))^2) * star ((phase p : ℂ)^2) - 1‖ = r p := by
  have h := norm_phase p
  rw [← norm_star] at h
  simpa only [pow_two, star_sub, star_one, star_mul] using h

theorem plane_amplitudes (k : ℕ) (j : Word k) (i : Fin 3) :
    let (μ,ν,c) := planes i
    ‖defectAmplitude (windowDefect (parent p) k j) μ ν c‖ = if i=0 then (r p) else 0 := by
  fin_cases i
  · change ‖defectAmplitude (windowDefect (parent p) k j) 1 2 3‖ = _
    rw [show defectAmplitude (windowDefect (parent p) k j) 1 2 3 = _ from (face_amplitude p) k j 3 3]
    simpa [BoundaryV2.spatialSwapPlaquetteInPauli, BoundaryV2.adjointAction, BoundaryV2.boundaryMatrixUnit,
      Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.single_apply] using (norm_diagonal_phase p)
  · change ‖defectAmplitude (windowDefect (parent p) k j) 1 3 2‖ = _
    rw [show defectAmplitude (windowDefect (parent p) k j) 1 3 2 = _ from (face_amplitude p) k j 4 2]
    norm_num [BoundaryV2.spatialSwapPlaquetteInPauli, BoundaryV2.adjointAction]
  · change ‖defectAmplitude (windowDefect (parent p) k j) 2 3 1‖ = _
    rw [show defectAmplitude (windowDefect (parent p) k j) 2 3 1 = _ from (face_amplitude p) k j 5 1]
    norm_num [BoundaryV2.spatialSwapPlaquetteInPauli, BoundaryV2.adjointAction]

theorem source_value (k : ℕ) (j : Word k) :
    orientedDefectSource (windowDefect (parent p) k j) = Matrix.diagonal ![-(r p),0,0,(r p)] := by
  have h12 := (plane_amplitudes p) k j 0
  have h13 := (plane_amplitudes p) k j 1
  have h23 := (plane_amplitudes p) k j 2
  change ‖defectAmplitude (windowDefect (parent p) k j) 1 2 3‖ = ((r p) : ℝ) at h12
  change ‖defectAmplitude (windowDefect (parent p) k j) 1 3 2‖ = 0 at h13
  change ‖defectAmplitude (windowDefect (parent p) k j) 2 3 1‖ = 0 at h23
  ext a b
  fin_cases a <;> fin_cases b <;> norm_num [orientedDefectSource, Fin.sum_univ_three, planes,
    Matrix.diagonal_apply,h12,h13,h23]

private theorem metric_inverse : minkowskiForm⁻¹ = minkowskiForm := by
  apply Matrix.inv_eq_left_inv
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [minkowskiForm,Matrix.mul_apply,Fin.sum_univ_four,Matrix.diagonal_apply,Matrix.one_apply]

theorem intrinsicRicci_value (g : EventRepresentation) (k : ℕ) (j : Word k)
    (h : g.transport k j = (transport p)) :
    intrinsicRicci g k j = Matrix.diagonal ![0,-(r p),-(r p),0] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [intrinsicRicci,tangentCurvature,h,commutator_components] <;>
    norm_num [area,Fin.sum_univ_four,Matrix.diagonal_apply]

private theorem intrinsic_value (g : EventRepresentation) (k : ℕ) (j : Word k)
    (h : g.transport k j = (transport p)) :
    let R := intrinsicRicci g k j
    R - ((minkowskiForm⁻¹ * Rᵀ).trace / 2) • minkowskiForm = Matrix.diagonal ![-(r p),0,0,(r p)] := by
  dsimp only
  rw [(intrinsicRicci_value p) g k j h, metric_inverse]
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [minkowskiForm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.diagonal_apply,Matrix.transpose_apply,Matrix.smul_apply]

/-- At all continuations of this parent the signed defect amplitudes and
the geometric contraction coincide, with their unit normalizations. -/
theorem all_leaves (g : EventRepresentation)
    (ht : ∀ k j, g.transport k j = (transport p))
    (he : ∀ k j L η, (eventBasis g k j L η).det ≠ 0) : ∀ k j L η,
    leafEinstein g k j L η = (1:ℝ) • (((eventBasis g k j L η)⁻¹)ᵀ *
      orientedDefectSource (windowDefect (parent p) (k+L) (appendWord j L η)) *
      (eventBasis g k j L η)⁻¹) := by
  apply (leaf_source_iff_branch_source g he
    (fun k j => orientedDefectSource (windowDefect (parent p) k j)) 1).2
  intro k j
  simp only [one_smul,source_value]
  exact (intrinsic_value p) g k j (ht k j)

theorem sourceNormalization_eq_one : sourceNormalization = 1 := by
  have h := SpatialDefectSource.plane_amplitudes 0 () 0
  change ‖SpatialDefectSource.defectAmplitude (windowDefect SwapGeometry.parent 0 ()) 1 2 3‖ =
    (48/25 : ℝ) at h
  rw [sourceNormalization, ← SpatialDefectSource.positive_root_at_zero 0 (), h]
  norm_num

theorem field : FieldIdentity (parent p) (geometry p) := by
  unfold FieldIdentity
  rw [sourceNormalization_eq_one]
  exact ⟨one_ne_zero, all_leaves p _ (fun _ _ => rfl) (realizes_geometry p).nondegenerate⟩

theorem scalar (k : ℕ) (j : Word k) (L : ℕ) (η : Word L) :
    leafScalar (geometry p) k j L η = 2 * r p := by
  rw [leafScalar_intrinsic _ _ _ _ _ ((realizes_geometry p).nondegenerate k j L η),
    intrinsicRicci_value p _ _ _ rfl, metric_inverse]
  norm_num [minkowskiForm, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four,
    Matrix.diagonal_apply,Matrix.transpose_apply]
  ring

end
end PalomarChallenge.Part9Draft.ArcFamily
