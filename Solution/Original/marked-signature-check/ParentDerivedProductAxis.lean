module
public import ParentDerivedProductLarge
@[expose] public section
/-! A repeated one-dimensional character fixes a nonidentity Pauli
under all six conjugations. This uses the same character at both slots. -/
namespace ParentDerivedProduct
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open ParentDerivedThree

theorem scalar_on_slot {V : U4} {P : EndM}
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra V) P)
    (p : Face) (z : ℂ) (hz : P * barredUnitary (W V p) = z • P)
    (i : F) (hi : P * S i = S i) :
    K i * W V p * K i = z • W V p := by
  have hx : act (S i) (K i) = K i := (S_on_pauli i i 1).trans (ite_eq_left rfl)
  have h1 : barredUnitary (W V p) * S i = z • S i := by
    conv_lhs => rhs; rw [← hi]
    rw [← mul_assoc,← (hp.1.central _ (w_mem V p)).eq,hz,smul_mul_assoc,hi]
  have h2 := congrArg (fun X : EndM => act X (K i)) h1
  simp only [act_composition,hx,act_smul_superoperator] at h2
  rw [barredUnitary,act_twoSided] at h2
  have h3 := congrArg (fun X : M => K i * (X * W V p)) h2
  change K i * (W V p * K i * (W V p)ᴴ * W V p) = K i * (z • K i * W V p) at h3
  rw [mul_assoc _ (W V p)ᴴ,(w_unitary V p).1,mul_one,smul_mul_assoc,
    mul_smul_comm,← mul_assoc,← mul_assoc,KK,one_mul] at h3
  exact h3

theorem common_axis {u v : B} (hu : IsMatrixUnitary u) (hv : IsMatrixUnitary v)
    {P : EndM}
    (hp : IsMinimalCentralSectorProjection (actualSectorAlgebra (direction hu hv)) P)
    (hr : 8 ≤ P.rank) (hd : degree (direction hu hv) P = 1) :
    ∃ a : F, a ≠ 0 ∧ ∀ i j : F, Commute (plaquette (direction hu hv) i j) (K a) := by
  obtain ⟨i,j,hne,hi,hj⟩ := two_slots hu hv hp hr
  let a := pauliProductLabel i j
  have ha : a ≠ 0 := fun h => hne ((receiving_label_temporal i j).mp h).symm
  have hch := (represented hp).1.2.2.2.1
  rw [hd,one_pow] at hch
  have h0 (p : Face) : Commute (W (direction hu hv) p) (K a) := by
    obtain ⟨z,hz⟩ := (ParentDerivedRepresentationGeneric.scalar_iff hp).mp hch _ (w_mem _ p)
    have eq := (scalar_on_slot hp p z hz i hi).trans (scalar_on_slot hp p z hz j hj).symm
    let Y := W (direction hu hv) p
    have e : Y * (K i * K j) = K i * K j * Y := by
      calc
        _ = K i * (K i * Y * K i) * K j := by simp only [← mul_assoc,KK,one_mul]
        _ = _ := by rw [show K i * Y * K i = K j * Y * K j from eq,mul_assoc,
          mul_assoc (K j * Y),KK,mul_one,← mul_assoc]
    obtain ⟨w,hw⟩ : ∃ w : ℂ, K i * K j = w • K a := ⟨_,branch_product i j⟩
    have hn : w ≠ 0 := by
      intro h
      rw [h,zero_smul] at hw
      have he : (1:M) = 0 := by
        calc
          _ = K i * (K i * K j) * K j := by rw [← mul_assoc,KK,one_mul,KK]
          _ = _ := by rw [hw,mul_zero,zero_mul]
      exact one_ne_zero he
    rw [hw,mul_smul_comm,smul_mul_assoc] at e
    exact smul_right_injective _ hn e
  have hh := (ParentDerivedScalar.fixed_commutant _ _).mp
    ((ParentDerivedScalar.physical_fixed _ _).mpr h0)
  exact ⟨a,ha,fun b c => (commutant_membership _ _).mp hh (b,c)⟩



end
end ParentDerivedProduct

