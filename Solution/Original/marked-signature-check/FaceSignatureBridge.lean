module
public import DiagonalPauliPhase
public import FaceSignatureCertificates
@[expose] public section

namespace FaceSignatureBridge
open ChallengeIV BoundaryV2 MarkedSignatures ParentDerivedTemporal
open FaceSignatureImageProbe FaceSignatureCertificates DiagonalPauliPhase
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem eval_rawAdjoint (d : Line) : eval (rawAdjoint d) = WindowPauliAdjoints.conjugation d := by
  ext i j
  rw [rawAdjoint,eval_table,vm,vc,ep,ep]
  rfl

theorem eval_rawTurn (d : Line) (z : G) (q : ℤ) :
    eval (rawTurn d z q) = ((q:ℂ)+val z) • (1:M) +
      ((q:ℂ)-val z) • WindowPauliAdjoints.conjugation d := by
  ext i j
  have h := congrFun (congrFun (eval_rawAdjoint d) i) j
  change val (atIJ (rawAdjoint d) i j) = _ at h
  rw [rawTurn,eval_table,vg,vm,h]
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  split_ifs <;> simp only [val,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_zero,
    mul_zero,zero_add,mul_one] <;> ring

def zvalue (s : Fin 2) : ℂ := val (phaseValue s) / (phaseDenom s : ℂ)

theorem zvalue_unit (s : Fin 2) : star (zvalue s) * zvalue s = 1 := by
  fin_cases s <;> norm_num [zvalue,phaseValue,phaseDenom,val,Complex.ext_iff]

def actualParent (j : Part) (d : Line) (s : Fin 2) : U4 :=
  parent (witness j) d (zvalue s) (zvalue_unit s)

theorem phase_from_raw (d : Line) (s : Fin 2) :
    phase d (zvalue s) = ((2:ℂ)*(phaseDenom s:ℂ))⁻¹ •
      eval (rawTurn d (phaseValue s) (phaseDenom s)) := by
  rw [phase_affine,eval_rawTurn,smul_add,smul_smul,smul_smul]
  fin_cases s <;> norm_num [zvalue,phaseValue,phaseDenom,val] <;> module

def parentScale (s : Fin 2) : ℂ := (8*(phaseDenom s:ℂ)^2)⁻¹

theorem parentScale_ne (s : Fin 2) : parentScale s ≠ 0 := by
  fin_cases s <;> norm_num [parentScale,phaseDenom]

theorem actualParent_eq (j : Part) (d : Line) (s : Fin 2) :
    (actualParent j d s : M) = parentScale s • eval (actualRaw j d s) := by
  change phase d (zvalue s) * ((2:ℂ)⁻¹ • eval (rawParent j)) *
    (phase d (zvalue s))ᴴ = _
  rw [phase_from_raw,Matrix.conjTranspose_smul]
  simp only [actualRaw,turned,ParentDerivedTemporal.em,es,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  fin_cases s <;> norm_num [parentScale,phaseDenom]

theorem scaled_child (V : U4) (X : Mat) (c : ℂ) (hv : (V:M)=c • eval X) (a : Line) :
    child V a = c • eval (kids X a) := by
  simp only [child,hv,kids,ParentDerivedTemporal.em,es,eb,Matrix.mul_smul,Matrix.smul_mul]

theorem scaled_face (V : U4) (X : Mat) (c : ℂ) (hv : (V:M)=c • eval X) (a b : Line) :
    plaquette V a b = (c*c*star c*star c) • eval (rawFace X a b) := by
  simp only [plaquette,matrixPlaquette,scaled_child V X c hv,rawFace,ParentDerivedTemporal.em,es,
    Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,
    Matrix.smul_mul,smul_smul,Matrix.mul_assoc]
  congr 1
  ring

def weightScale (c : ℂ) : ℂ := (1/4:ℂ) * (c*c*star c*star c) * star (c*c*star c*star c)

theorem weightScale_ne (c : ℂ) (hc : c ≠ 0) : weightScale c ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by simp [hc])) (by simp [hc])

theorem scaled_weight (V : U4) (X : Mat) (c : ℂ) (hv : (V:M)=c • eval X)
    (a b i : Line) :
    lineWeight (plaquette V a b) i = weightScale c * val (rawWeight (rawFace X a b) i) := by
  simp only [lineWeight,scaled_face V X c hv,adjointAction,pauliLine,rawWeight,et,ParentDerivedTemporal.em,es,el,
    Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul,
    smul_eq_mul,weightScale]
  ring

theorem raw_operator_weight (X : Mat) (c : ℂ) (i : Line) :
    lineWeight (c • eval X) i = ((1/4:ℂ)*c*star c) * val (rawWeight X i) := by
  simp only [lineWeight,adjointAction,pauliLine,rawWeight,et,ParentDerivedTemporal.em,es,el,
    Matrix.conjTranspose_smul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.trace_smul,
    smul_eq_mul]
  ring

theorem raw_operator_equalities (X : Mat) (c : ℂ) (hc : c ≠ 0) (i n : Line) :
    lineWeight (c • eval X) i = lineWeight (c • eval X) n ↔ rawWeight X i = rawWeight X n := by
  rw [raw_operator_weight,raw_operator_weight,
    mul_right_inj' (show (1/4:ℂ)*c*star c ≠ 0 by simp [hc]),val_inj.eq_iff]

theorem same_raw_values (V : U4) (X : Mat) (c : ℂ) (hv : (V:M)=c • eval X)
    (hc : c ≠ 0) (a b i n : Line) :
    lineWeight (plaquette V a b) i = lineWeight (plaquette V a b) n ↔
      rawWeight (rawFace X a b) i = rawWeight (rawFace X a b) n := by
  rw [scaled_weight V X c hv,scaled_weight V X c hv,
    mul_right_inj' (weightScale_ne c hc),val_inj.eq_iff]

theorem actual_pattern (j : Part) (d : Line) (s : Fin 2) (a b : Line) (p : Part)
    (hp : pairs (fun i => rawWeight (rawFace (actualRaw j d s) a b) i) = pairs (row p)) :
    ∀ i n : Line, lineWeight (plaquette (actualParent j d s) a b) i =
      lineWeight (plaquette (actualParent j d s) a b) n ↔ row p i = row p n := by
  intro i n
  rw [same_raw_values _ _ _ (actualParent_eq j d s) (parentScale_ne s)]
  exact (pairs_iff _ _).mp hp i n




end
end FaceSignatureBridge
