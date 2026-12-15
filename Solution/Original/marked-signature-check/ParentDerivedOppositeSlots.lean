module
public import ParentDerivedOppositeActions
@[expose] public section
/-! Rank two projections from the two commuting actual actions. -/
namespace ParentDerivedOpposite
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

local notation "R" => ParentDerivedCycle.T

def sign (b : Bool) : ℂ := if b then -1 else 1
def Q (b : Bool) : EndM := (2:ℂ)⁻¹ • (1 + sign b • H)
def P (a : F × Bool) : EndM := Q a.2 * move (S a.1)

theorem Qstar (b : Bool) : (Q b)ᴴ = Q b := by
  cases b <;> simp [Q,sign,Matrix.conjTranspose_smul,H_star]

theorem Qpair (b c : Bool) : Q b * Q c = if b=c then Q b else 0 := by
  cases b <;> cases c <;>
    simp only [Q,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,H_sq] <;>
    norm_num [sign] <;> module

theorem Qaxis (b : Bool) (a : F) : Q b * move (S a) = move (S a) * Q b := by
  simp only [Q,smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,HS]

theorem QH (b : Bool) : H * Q b = sign b • Q b := by
  cases b <;> simp only [Q,mul_add,mul_one,mul_smul_comm,H_sq] <;> norm_num [sign] <;> module

theorem beta (a : F × Bool) : (P a)ᴴ = P a := by
  have hs : (move (S a.1))ᴴ = move (S a.1) :=
    (map_star move (S a.1)).symm.trans (congrArg move (S_star _))
  rw [P,Matrix.conjTranspose_mul,hs,Qstar,Qaxis]

theorem PP (a b : F × Bool) : P a * P b = if a=b then P a else 0 := by
  obtain ⟨a,i⟩ := a
  obtain ⟨b,j⟩ := b
  change Q i * move (S a) * (Q j * move (S b)) = _
  rw [mul_assoc,← mul_assoc (move _),← Qaxis,mul_assoc,← map_mul,S_mul,← mul_assoc,Qpair]
  by_cases h : a=b <;> by_cases hh : i=j <;> simp [h,hh,P]

theorem PPid (a : F × Bool) : P a * P a = P a := by simp [PP]

theorem total : ∑ a : F × Bool, P a = 1 := by
  have hq : Q false + Q true = 1 := by norm_num [Q,sign];module
  rw [Fintype.sum_prod_type]
  simp only [P,Fintype.sum_bool,← add_mul,add_comm (Q true),hq,one_mul,← map_sum,S_complete,map_one]

theorem HTtrace (a : F) : (H * move (R a)).trace = 0 := by
  rw [Tcoord,H,barredUnitary_mul,barredUnitary,twoSided,Matrix.trace_kronecker,Ztrace,zero_mul]

theorem HStrace (a : F) : (H * move (S a)).trace = 0 := by
  simp only [S,map_smul,map_add,mul_smul_comm,mul_add,Matrix.trace_smul,Matrix.trace_add,
    HTtrace,smul_zero,zero_add]

theorem Strace (a : F) : (move (S a)).trace = 4 := by
  rw [move,BranchClassificationSectors.move_apply,
    Matrix.trace_mul_comm,← mul_assoc,(barredUnitary_unitary (unitary_eqs F₀)).1,one_mul,S_trace]

theorem traceP (a : F × Bool) : (P a).trace = 2 := by
  rw [P,Q,smul_mul_assoc,add_mul,one_mul,smul_mul_assoc,Matrix.trace_smul,Matrix.trace_add,
    Matrix.trace_smul,HStrace,Strace]
  norm_num

theorem rankP (a : F × Bool) : (P a).rank = 2 := by
  exact_mod_cast (idempotent_trace_rank (PPid a)).symm.trans (traceP a)

theorem nonzero (a : F × Bool) : P a ≠ 0 := by
  intro h
  have he := rankP a
  rw [h,Matrix.rank_zero] at he
  contradiction

theorem injective : Function.Injective P := by
  intro a b he
  by_contra hne
  have hh := PP a b
  rw [ite_eq_right hne,← he,PPid] at hh
  exact nonzero _ hh

theorem inA (a : F × Bool) : P a ∈ A :=
  A.mul_mem (A.smul_mem (A.add_mem A.one_mem (A.smul_mem H_mem _)) _) (axis_proj _)





end
end ParentDerivedOpposite

