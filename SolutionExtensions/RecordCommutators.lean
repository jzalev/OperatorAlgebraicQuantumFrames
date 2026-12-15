module
public import RecordTest
@[expose] public section
namespace RecordCommutators
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedFullCarrier
open ParticleEnumeration ActualUpperSectorMatch FullSectorClosedSymmetry RetainedClosedExtension
open ActualLinkedRecordPhase
open scoped Matrix BigOperators Classical ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 17000

def pairTest (V : U4) (L R : U4) : Prop :=
  ∀ p : Face, ∃ u : unitary ℂ, (L:M)*W V p = (u:ℂ) • (W V p*(L:M)) ∧
    (R:M)*W V p = (u:ℂ) • (W V p*(R:M))

theorem from_record (V : U4) (hv : hull V ≠ ⊥)
    (S : RecordMatrix) (hu : IsMatrixUnitary S) (hr : retains V S) (hs : stationary V S) :
    ∃ L R : U4, pairTest V L R ∧
      ∀ X : M, adjointAction S (actualUpper V X) = actualUpper V ((L:M)*X*(R:M)ᴴ) := by
  obtain ⟨L,R,hL,hR,he⟩ := NonzeroHullClosedAction.hull_implementation V hv S hu
    (hull_preserved_from_active V S hu hr)
  refine ⟨L,R,?_,he⟩
  intro p
  exact (JointPairTests.face_test L R (⟨W V p,w_unitary V p⟩ : U4)).mp
    ((upper_commutation_exact V S hu L R hL hR _).mp (hs _ (w_mem V p)))

def bracket (A B : U4) : M := ((A:M)*(B:M))*((B:M)*(A:M))ᴴ

theorem bracket_commutes (A B : U4) (D : M) (x y : unitary ℂ)
    (ha : (A:M)*D = (x:ℂ) • (D*(A:M)))
    (hb : (B:M)*D = (y:ℂ) • (D*(B:M))) :
    Commute D (bracket A B) := by
  have h1 : (A:M)*(B:M)*D = ((x:ℂ)*(y:ℂ)) • (D*((A:M)*(B:M))) := by
    rw [Matrix.mul_assoc,hb,Matrix.mul_smul,← Matrix.mul_assoc,ha,Matrix.smul_mul,
      smul_smul, mul_comm (y:ℂ), Matrix.mul_assoc]
  have h2 : (B:M)*(A:M)*D = ((x:ℂ)*(y:ℂ)) • (D*((B:M)*(A:M))) := by
    rw [Matrix.mul_assoc,ha,Matrix.mul_smul,← Matrix.mul_assoc,hb,Matrix.smul_mul,
      smul_smul,Matrix.mul_assoc]
  have nz (u : unitary ℂ) : (u:ℂ) ≠ 0 := by
    intro he
    have hh : star (u:ℂ) * (u:ℂ) = 1 := u.property.1
    rw [he,mul_zero] at hh
    exact zero_ne_one hh
  have hn : (x:ℂ)*(y:ℂ) ≠ 0 := mul_ne_zero (nz x) (nz y)
  have hu : IsMatrixUnitary ((B:M)*(A:M)) := isMatrixUnitary_mul (unitary_eqs B) (unitary_eqs A)
  have hc : bracket A B*((B:M)*(A:M)) = (A:M)*(B:M) := by
    rw [bracket,Matrix.mul_assoc,hu.1,Matrix.mul_one]
  have hh : D*bracket A B*((B:M)*(A:M))=bracket A B*D*((B:M)*(A:M)) := by
    apply smul_right_injective M hn
    dsimp only
    rw [Matrix.mul_assoc,hc,← h1,Matrix.mul_assoc (bracket A B),← Matrix.mul_smul,← h2,
      ← Matrix.mul_assoc,hc]
  have hz := congrArg (fun Z => Z*((B:M)*(A:M))ᴴ) hh
  change D*bracket A B=bracket A B*D
  simpa only [Matrix.mul_assoc,hu.2,Matrix.mul_one] using hz

theorem extraction (V : U4) (L R A B : U4) (h : pairTest V L R) (k : pairTest V A B) :
    bracket L A ∈ commonCommutant V ∧ bracket R B ∈ commonCommutant V := by
  have htest (X : M) : X ∈ commonCommutant V ↔ ∀ p : Face, Commute (W V p) X :=
    (ParentDerivedScalar.fixed_commutant V X).symm.trans (ParentDerivedScalar.physical_fixed V X)
  rw [htest,htest]
  constructor <;> intro p <;> obtain ⟨u,hl,hr⟩ := h p <;> obtain ⟨v,ha,hb⟩ := k p
  · exact bracket_commutes L A _ u v hl ha
  · exact bracket_commutes R B _ u v hr hb
end
end RecordCommutators
