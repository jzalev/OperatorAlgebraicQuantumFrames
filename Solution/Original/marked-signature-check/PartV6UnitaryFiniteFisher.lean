module
public import PartV6GeneratedCornerResponse
@[expose] public section

/-!
Exact finite unitary response. No logarithm, generator, exponential curve,
Magnus series or truncation is an input. The arithmetic mean below is an
auxiliary operator fixed by the two actual endpoint corners; it is not an
additional evolution law. Its SLD identity gives an exact finite pairing.
The earlier pure-corner Fisher theorem remains a separate established
statement about symmetry tangents.
-/
namespace PartV6UnitaryFiniteFisher
open BoundaryV2 ChallengeIV PartVPropagation PartVOccurrenceProducts
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 2000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def endpointMean (Cm Cp : Operator ι) : Operator ι := (1/2:ℂ) • (Cm+Cp)
def endpointChange (Cm Cp : Operator ι) : Operator ι := Cp-Cm
def observableMean (Pm Pp : Operator ι) : Operator ι := (1/2:ℂ) • (Pm+Pp)

/-- The symmetric-logarithmic-derivative pairing in SLD coordinates. -/
def sldPair (A L N : Operator ι) : ℂ := (1/2:ℂ)*(A*(L*N+N*L)).trace

def centeredObservable (A P : Operator ι) : Operator ι := P-(A*P).trace • 1
def sldObservableChange (A P : Operator ι) : Operator ι :=
  (1/2:ℂ) • (A*centeredObservable A P+centeredObservable A P*A)

/-- Both endpoint projector equations enter. No small-step condition. -/
theorem endpoint_sld_relation (Cm Cp : Operator ι) (hm : Cm*Cm=Cm) (hp : Cp*Cp=Cp) :
    endpointMean Cm Cp*endpointChange Cm Cp+
      endpointChange Cm Cp*endpointMean Cm Cp=endpointChange Cm Cp := by
  have he : (Cm+Cp)*(Cp-Cm)+(Cp-Cm)*(Cm+Cp)=
      (2:ℂ) • (Cp*Cp-Cm*Cm) := by noncomm_ring; module
  simp only [endpointMean,endpointChange,Matrix.smul_mul,Matrix.mul_smul,
    ← smul_add,he,hp,hm,smul_smul]
  norm_num

theorem endpoint_sld_equation (Cm Cp : Operator ι) (hm : Cm*Cm=Cm) (hp : Cp*Cp=Cp) :
    (1/2:ℂ) • (endpointMean Cm Cp*((2:ℂ) • endpointChange Cm Cp)+
      ((2:ℂ) • endpointChange Cm Cp)*endpointMean Cm Cp)=endpointChange Cm Cp := by
  simp only [Matrix.mul_smul,Matrix.smul_mul,← smul_add,smul_smul]
  norm_num
  exact endpoint_sld_relation Cm Cp hm hp

omit [DecidableEq ι] in
theorem sld_pair_trace (A D L N : Operator ι)
    (hL : (1/2:ℂ) • (A*L+L*A)=D) : sldPair A L N=(D*N).trace := by
  have ht : (A*(N*L)).trace=(L*A*N).trace := by
    simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (A*N) L
  rw [← hL]
  simp only [sldPair,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul,
    Matrix.add_mul,Matrix.mul_add,Matrix.trace_add,ht,Matrix.mul_assoc]

omit [DecidableEq ι] in
theorem endpoint_change_trace (Cm Cp : Operator ι) (ht : Cp.trace=Cm.trace) :
    (endpointChange Cm Cp).trace=0 := by
  simp only [endpointChange,Matrix.trace_sub,ht,sub_self]

theorem centered_pairing (A D P : Operator ι) (hD : D.trace=0) :
    (D*centeredObservable A P).trace=(D*P).trace := by
  simp only [centeredObservable,Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,
    Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,hD,mul_zero,sub_zero]

theorem observable_sld_equation (A P : Operator ι) :
    (1/2:ℂ) • (A*centeredObservable A P+centeredObservable A P*A)=
      sldObservableChange A P := rfl

theorem observable_change_traceless (A P : Operator ι) (ht : A.trace=1) :
    (sldObservableChange A P).trace=0 := by
  have hc : (A*centeredObservable A P).trace=0 := by
    simp only [centeredObservable,Matrix.mul_sub,Matrix.mul_smul,
      Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul,ht,mul_one,sub_self]
  simp only [sldObservableChange,Matrix.trace_smul,smul_eq_mul,Matrix.trace_add,
    Matrix.trace_mul_comm (centeredObservable A P) A,hc,zero_add,mul_zero]

theorem exact_fisher_pairing (Cm Cp P : Operator ι)
    (hm : Cm*Cm=Cm) (hp : Cp*Cp=Cp) (ht : Cp.trace=Cm.trace) :
    (endpointChange Cm Cp*P).trace=
      sldPair (endpointMean Cm Cp) ((2:ℂ) • endpointChange Cm Cp)
        (centeredObservable (endpointMean Cm Cp) P) := by
  rw [sld_pair_trace _ _ _ _ (endpoint_sld_equation Cm Cp hm hp)]
  exact (centered_pairing _ _ _ (endpoint_change_trace Cm Cp ht)).symm

omit [DecidableEq ι] in
/-- Exact two-endpoint product rule. It retains the observable change. -/
theorem finite_pairing_difference (Cm Cp Pm Pp : Operator ι) :
    (Cp*Pp).trace-(Cm*Pm).trace=
      (endpointChange Cm Cp*observableMean Pm Pp).trace+
        (endpointMean Cm Cp*(Pp-Pm)).trace := by
  simp only [endpointChange,observableMean,endpointMean,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.trace_add,Matrix.trace_sub,Matrix.trace_smul,smul_eq_mul]
  ring

theorem exact_finite_fisher_response (Cm Cp Pm Pp : Operator ι)
    (hm : Cm*Cm=Cm) (hp : Cp*Cp=Cp) (ht : Cp.trace=Cm.trace) :
    (Cp*Pp).trace-(Cm*Pm).trace=
      sldPair (endpointMean Cm Cp) ((2:ℂ) • endpointChange Cm Cp)
        (centeredObservable (endpointMean Cm Cp) (observableMean Pm Pp))+
      (endpointMean Cm Cp*(Pp-Pm)).trace := by
  rw [finite_pairing_difference,exact_fisher_pairing Cm Cp _ hm hp ht]

/-- Full finite unitary defect, including its quadratic contribution. -/
theorem finite_unitary_observable (U P : Operator ι) :
    Uᴴ*P*U-P=(U-1)ᴴ*P+P*(U-1)+(U-1)ᴴ*P*(U-1) := by
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one]
  noncomm_ring

theorem unitary_endpoint_projector (U : Matrix.unitaryGroup ι ℂ) (C : Operator ι)
    (hC : C*C=C) :
    adjointAction (U:Operator ι) C*adjointAction (U:Operator ι) C=
      adjointAction (U:Operator ι) C := by
  have hu : (U:Operator ι)ᴴ*(U:Operator ι)=1 := Unitary.coe_star_mul_self U
  simp only [adjointAction,Matrix.mul_assoc,
    ← Matrix.mul_assoc (U:Operator ι)ᴴ (U:Operator ι),hu,Matrix.one_mul,
    ← Matrix.mul_assoc C C,hC]

theorem unitary_endpoint_trace (U : Matrix.unitaryGroup ι ℂ) (C : Operator ι) :
    (adjointAction (U:Operator ι) C).trace=C.trace := by
  have hu : (U:Operator ι)ᴴ*(U:Operator ι)=1 := Unitary.coe_star_mul_self U
  calc
    _ = (C*((U:Operator ι)ᴴ*(U:Operator ι))).trace := by
      simpa only [adjointAction,Matrix.mul_assoc] using
        Matrix.trace_mul_comm (U:Operator ι) (C*(U:Operator ι)ᴴ)
    _ = _ := by rw [hu,Matrix.mul_one]

theorem exact_unitary_fisher_response (U : Matrix.unitaryGroup ι ℂ)
    (C Pm Pp : Operator ι) (hC : C*C=C) :
    let Cp := adjointAction (U:Operator ι) C
    (Cp*Pp).trace-(C*Pm).trace=
      sldPair (endpointMean C Cp) ((2:ℂ) • endpointChange C Cp)
        (centeredObservable (endpointMean C Cp) (observableMean Pm Pp))+
      (endpointMean C Cp*(Pp-Pm)).trace :=
  exact_finite_fisher_response C _ Pm Pp hC
    (unitary_endpoint_projector U C hC) (unitary_endpoint_trace U C)

omit [Fintype ι] [DecidableEq ι] in
theorem endpointMean_positive (Cm Cp : Operator ι)
    (hm : Cm.PosSemidef) (hp : Cp.PosSemidef) : (endpointMean Cm Cp).PosSemidef := by
  apply (hm.add hp).smul
  rw [Complex.nonneg_iff]
  norm_num [Complex.div_re,Complex.div_im,Complex.normSq]

omit [DecidableEq ι] in
theorem chord_square_comparison (Cm Cp : Operator ι)
    (hm : Cm*Cm=Cm) (hp : Cp*Cp=Cp) (htm : Cm.trace=1) (htp : Cp.trace=1) :
    (endpointChange Cm Cp*endpointChange Cm Cp).trace=2*(1-(Cm*Cp).trace) := by
  simp only [endpointChange,Matrix.mul_sub,Matrix.sub_mul,Matrix.trace_sub,
    hm,hp,htm,htp,Matrix.trace_mul_comm Cp Cm]
  ring

theorem finite_fisher_norm_comparison (Cm Cp : Operator ι)
    (hm : Cm*Cm=Cm) (hp : Cp*Cp=Cp) (htm : Cm.trace=1) (htp : Cp.trace=1) :
    sldPair (endpointMean Cm Cp) ((2:ℂ) • endpointChange Cm Cp)
      ((2:ℂ) • endpointChange Cm Cp)=4*(1-(Cm*Cp).trace) := by
  rw [sld_pair_trace _ _ _ _ (endpoint_sld_equation Cm Cp hm hp)]
  simp only [Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,
    chord_square_comparison Cm Cp hm hp htm htp]
  ring















end
end PartV6UnitaryFiniteFisher
