module
public import ParentDerivedProductSlots
@[expose] public section
/-! A common Pauli axis puts every defect image and every iterated
ternary product in the same proper anticommuting subspace. -/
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

def anti (a : F) : Submodule ℂ M where
  carrier := { X | K a * X = -(X * K a) }
  add_mem' := by
    intro X Y hx hy
    change K a * X = -(X*K a) at hx
    change K a * Y = -(Y*K a) at hy
    change K a * (X+Y) = -((X+Y)*K a)
    rw [mul_add,hx,hy,add_mul,neg_add]
  zero_mem' := by simp
  smul_mem' := by
    intro z X hx
    change K a * X = -(X*K a) at hx
    change K a * (z • X) = -((z • X)*K a)
    rw [mul_smul_comm,hx,smul_mul_assoc,smul_neg]

theorem anti_closed (a : F) : IsTernaryClosed (anti a) := by
  intro X Y Z hx hy hz
  change K a * X = -(X*K a) at hx
  change K a * Y = -(Y*K a) at hy
  change K a * Z = -(Z*K a) at hz
  change K a * (X*Yᴴ*Z) = -(X*Yᴴ*Z*K a)
  have hy' := congrArg Matrix.conjTranspose hy
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,Matrix.conjTranspose_mul,Kstar] at hy'
  have he : K a * Yᴴ = -(Yᴴ * K a) := by rw [hy',neg_neg]
  rw [← mul_assoc,← mul_assoc,hx,neg_mul,neg_mul,mul_assoc X,he,mul_neg,neg_mul,neg_neg,
    mul_assoc X,mul_assoc Yᴴ,hz,mul_neg,mul_neg]
  simp only [mul_assoc]

theorem symmetric_pair (a : F) (h : a ≠ 0) :
    (1:EndM) + ParentDerivedCycle.T a = (2:ℂ) • (S 0 + S a) := by
  rw [← T_zero]
  fin_cases a <;> first | contradiction | (norm_num [S,χ];module)

theorem odd {V : U4} (a : F) (h : a ≠ 0)
    (hf : ∀ i j, barredUnitary (plaquette V i j) * S 0 = S 0)
    (hc : ∀ i j, Commute (plaquette V i j) (K a)) :
    hull V ≠ ⊤ := by
  have he (i j : F) : ((1:EndM) + ParentDerivedCycle.T a) * defect V i j = 0 := by
    let U := barredUnitary (plaquette V i j)
    have hm : U * L a = L a * U := by
      rw [show U = twoSided (plaquette V i j) (plaquette V i j)ᴴ from rfl,L,
        twoSided_mul,twoSided_mul,(hc i j).eq,one_mul,mul_one]
    have ha : S a = L a * S 0 * L a := by
      have ht := moved a a
      rw [receiving_label_self] at ht
      rw [← ht,mul_assoc,LL,mul_one]
    have h0 : U * S 0 = S 0 := hf _ _
    have h1 : U * S a = S a := by rw [ha,← mul_assoc,← mul_assoc,hm,mul_assoc _ U,h0]
    have ht (b : F) (hb : U*S b=S b) : S b * U = S b := by
      have e := congrArg Matrix.conjTranspose hb
      rw [Matrix.conjTranspose_mul,S_star] at e
      have hu : Uᴴ * U = 1 := (barredUnitary_unitary (plaquette_unitary V i j)).1
      calc
        _ = S b * Uᴴ * U := by rw [e]
        _ = _ := by rw [mul_assoc,hu,mul_one]
    change _ * (U-1)=0
    rw [symmetric_pair a h,smul_mul_assoc,mul_sub,add_mul,ht 0 h0,ht a h1,
      mul_one,sub_self,smul_zero]
  have hs : hull V ≤ anti a := by
    apply ternaryHull_minimal _ _ _ (anti_closed a)
    apply Submodule.span_le.mpr
    rintro X ⟨⟨i,j⟩,Y,rfl⟩
    let Z := act (defect V i j) Y
    have ht := he i j
    rw [add_mul,one_mul,add_eq_zero_iff_eq_neg'] at ht
    have hk : K a * Z * K a = -Z := by
      have hm : act (ParentDerivedCycle.T a) Z = -Z := by
        unfold Z
        rw [← act_composition,ht]
        ext b c
        simp [act,Matrix.neg_mulVec]
      rw [Tk,act_twoSided] at hm
      exact hm
    change K a * Z = -(Z * K a)
    rw [← neg_mul,← hk,mul_assoc (K a*Z),KK,mul_one]
  intro htop
  have hm : (1:M) ∈ anti a := hs (htop.symm ▸ Submodule.mem_top)
  change K a * 1 = -(1 * K a) at hm
  rw [mul_one,one_mul] at hm
  have h1 : K a = 0 := by
    have hh : (2:ℂ) • K a = 0 := by rw [two_smul,← neg_eq_iff_add_eq_zero];exact hm.symm
    exact (smul_eq_zero.mp hh).resolve_left two_ne_zero
  have hh := KK a
  rw [h1,zero_mul] at hh
  exact zero_ne_one hh



end
end ParentDerivedProduct

