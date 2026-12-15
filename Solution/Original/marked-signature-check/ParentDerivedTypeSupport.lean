module
public import ParentDerivedTypeCounts
public import ParentDerivedActiveResolution
@[expose] public section

/-! The simultaneous linear tests exhaust the represented active
dimension, with zero contribution from every inactive sector. -/
namespace ParentDerivedTypeCounts
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 12000

open ParentDerivedActiveResolution

def index (V : U4) (P : EndM) : ℕ × ℕ := (degree V P,multiplicity V P)

def candidates : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 16) ×ˢ (Finset.Icc 1 16)).filter (fun a => a.1 * a.2 ≤ 16)

def selected (V : U4) (d m : ℕ) : Finset EndM :=
  (activeSectors V).filter (fun P => index V P = (d,m))

def support (V : U4) (d m : ℕ) : EndM := ∑ P ∈ selected V d m, P

theorem bounded (V : U4) (P : EndM) (hp : P ∈ activeSectors V) :
    index V P ∈ candidates := by
  have ht := (determined ((mem_active V _).mp hp).1 _ _).mpr ⟨rfl,rfl⟩
  have h₁ := ht.1
  have h₂ := ht.2.1
  have hr : degree V P * multiplicity V P ≤ 16 := by
    rw [← ht.2.2.1]
    exact (Matrix.rank_le_card_width P).trans (by simp [Index,WindowIndex])
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
    ⟨Finset.mem_Icc.mpr ⟨h₁,(Nat.le_mul_of_pos_right _ h₂).trans hr⟩,
      Finset.mem_Icc.mpr ⟨h₂,(Nat.le_mul_of_pos_left _ h₁).trans hr⟩⟩,hr⟩

theorem mem_selected (V : U4) (d m : ℕ) (P : EndM) :
    P ∈ selected V d m ↔ Active V P ∧ TypeOf V P d m := by
  rw [selected,Finset.mem_filter,mem_active]
  refine and_congr_right fun hp => ?_
  rw [determined hp.1,index,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.symm,h.2.symm⟩,fun h => ⟨h.1.symm,h.2.symm⟩⟩

theorem exact_card (V : U4) (d m : ℕ) :
    (selected V d m).card = activeCount V d m := by
  have he : {P | Active V P ∧ TypeOf V P d m} = (selected V d m : Set EndM) :=
    Set.ext fun _ => (mem_selected V d m _).symm
  rw [← active_exact,he,Set.ncard_coe_finset]

theorem outside_zero (V : U4) (d m : ℕ) (hn : (d,m) ∉ candidates) :
    activeCount V d m = 0 := by
  rw [← exact_card, Finset.card_eq_zero]
  exact Finset.eq_empty_of_forall_notMem fun P hp => hn
    ((Finset.mem_filter.mp hp).2 ▸ bounded V P (Finset.mem_filter.mp hp).1)

theorem selfadjoint (V : U4) (d m : ℕ) : (support V d m)ᴴ = support V d m := by
  rw [support,Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun P hp => ((mem_selected V d m _).mp hp).1.1.1.selfadjoint

theorem projects (V : U4) (d m : ℕ) (P : EndM) (hp : P ∈ selected V d m) :
    support V d m * P = P := by
  classical
  rw [support,Finset.sum_mul,Finset.sum_eq_single_of_mem P hp]
  · exact ((mem_selected V d m _).mp hp).1.1.1.idempotent
  · intro Q hq hne
    exact distinctMinimalCentralSectors_mul_zero ((mem_selected V d m _).mp hq).1.1
      ((mem_selected V d m _).mp hp).1.1 hne

theorem idem (V : U4) (d m : ℕ) : support V d m * support V d m = support V d m := by
  change support V d m * (∑ P ∈ selected V d m, P) = _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun P hp => projects V d m P hp

theorem restricted (V : U4) (d m : ℕ) :
    activeSupport V * support V d m = support V d m := by
  rw [support,Finset.mul_sum]
  exact Finset.sum_congr rfl fun P hp =>
    ((supported_type V P).mp (Finset.mem_filter.mp hp).1).2

theorem rank_support (V : U4) (d m : ℕ) :
    (support V d m).rank = d*m * activeCount V d m := by
  have he := idempotent_trace_rank (idem V d m)
  have ht (P : EndM) (hp : P ∈ selected V d m) : P.trace = ((d*m:ℕ):ℂ) := by
    obtain ⟨ha,hT⟩ := (mem_selected V d m P).mp hp
    rw [idempotent_trace_rank ha.1.1.idempotent,hT.2.2.1]
  have hh : (support V d m).trace = ((d*m * activeCount V d m : ℕ):ℂ) := by
    rw [support,Matrix.trace_sum,Finset.sum_congr rfl ht,Finset.sum_const,nsmul_eq_mul,
      exact_card,mul_comm,Nat.cast_mul (d*m)]
  exact_mod_cast he.symm.trans hh

theorem reconstruct (V : U4) :
    (∑ r ∈ candidates, support V r.1 r.2) = activeSupport V :=
  Finset.sum_fiberwise_of_maps_to (bounded V) (fun P => P)

theorem exhaustion (V : U4) :
    (∑ r ∈ candidates, r.1 * r.2 * activeCount V r.1 r.2) = (activeSupport V).rank := by
  have hh := congrArg Matrix.trace (reconstruct V)
  rw [Matrix.trace_sum,idempotent_trace_rank (support_idem V)] at hh
  have ht (r : ℕ × ℕ) (_ : r ∈ candidates) :
      (support V r.1 r.2).trace = ((r.1*r.2 * activeCount V r.1 r.2 : ℕ):ℂ) := by
    rw [idempotent_trace_rank (idem V r.1 r.2),rank_support]
  rw [Finset.sum_congr rfl ht] at hh
  exact_mod_cast hh







end
end ParentDerivedTypeCounts

