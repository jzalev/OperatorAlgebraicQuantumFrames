module
public import PartVCarrierBranches
@[expose] public section

/-! V.6(iii)(d): the finite-horizon arrival level, including no arrival.
No carrier is assumed to reach the origin within the represented horizon. -/
namespace PartV6CarrierArrivalCoverage
open BoundaryV2 PartVCarrierBranches
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false
attribute [local instance] Classical.propDecidable

def firstLevel (hit : ℕ → Prop) (L : ℕ) : WithTop ℕ :=
  if h : ∃ n≤L,hit n then ↑(Nat.find h) else ⊤

theorem firstLevel_top_iff (hit : ℕ → Prop) (L : ℕ) :
    firstLevel hit L=⊤ ↔ ∀ n≤L,¬hit n := by
  by_cases h : ∃ n≤L,hit n
  · rw [firstLevel,dite_eq_left h]
    constructor
    · intro he
      exact (WithTop.coe_ne_top he).elim
    · intro hn
      obtain ⟨n,hnL,hh⟩ := h
      exact (hn n hnL hh).elim
  · rw [firstLevel,dite_eq_right h]
    simp only [true_iff]
    simpa only [not_exists,not_and] using h

theorem firstLevel_spec (hit : ℕ → Prop) (L : ℕ) (h : ∃ n≤L,hit n) :
    ∃ n≤L, firstLevel hit L=(n:WithTop ℕ) ∧ FirstIncident hit n := by
  have hn := Nat.find_spec h
  refine ⟨Nat.find h,hn.1,by simp only [firstLevel,dite_eq_left h],hn.2,?_⟩
  intro m hm hhit
  exact (Nat.find_min h hm) ⟨(Nat.le_of_lt hm).trans hn.1,hhit⟩

theorem firstLevel_congr (hit hit' : ℕ → Prop) (L : ℕ)
    (h : ∀ n≤L,hit n ↔ hit' n) : firstLevel hit L=firstLevel hit' L := by
  have hp : (fun n => n≤L ∧ hit n)=(fun n => n≤L ∧ hit' n) := by
    funext n
    apply propext
    constructor
    · rintro ⟨hn,hh⟩; exact ⟨hn,(h n hn).mp hh⟩
    · rintro ⟨hn,hh⟩; exact ⟨hn,(h n hn).mpr hh⟩
  unfold firstLevel
  simp_rw [hp]

theorem incidence_weight_invariant {kappa : Type*} [Fintype kappa] [DecidableEq kappa]
    (U : Matrix.unitaryGroup kappa ℂ) (P R : Operator kappa) :
    (adjointAction (U:Operator kappa) P*adjointAction (U:Operator kappa) R*
      adjointAction (U:Operator kappa) P).trace=(P*R*P).trace := by
  have hm (A B : Operator kappa) :
      adjointAction (U:Operator kappa) A*adjointAction (U:Operator kappa) B=
        adjointAction (U:Operator kappa) (A*B) := by
    have hu : (U:Operator kappa)ᴴ*(U:Operator kappa)=1 :=
      Unitary.coe_star_mul_self U
    simp only [adjointAction,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (U:Operator kappa)ᴴ (U:Operator kappa),
      hu,Matrix.one_mul]
  rw [hm,hm,trace_adjointAction (Unitary.coe_star_mul_self U)]

theorem firstLevel_frame_invariant {kappa : ℕ → Type*}
    [(n : ℕ) → Fintype (kappa n)] [(n : ℕ) → DecidableEq (kappa n)]
    (U : (n : ℕ) → Matrix.unitaryGroup (kappa n) ℂ)
    (P R : (n : ℕ) → Operator (kappa n)) (L : ℕ) :
    firstLevel (fun n => 0<(adjointAction (U n:Operator (kappa n)) (P n)*
      adjointAction (U n:Operator (kappa n)) (R n)*
      adjointAction (U n:Operator (kappa n)) (P n)).trace) L=
      firstLevel (fun n => 0<(P n*R n*P n).trace) L := by
  simp_rw [incidence_weight_invariant]

end
end PartV6CarrierArrivalCoverage
