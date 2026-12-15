module
public import ParentDerivedRepresentationDual
public import Mathlib.Data.Nat.Sqrt
@[expose] public section

/-! The representation size and multiplicity are functions of the
parent and the projection. Neither integer nor a decomposition is input. -/
namespace ParentDerivedRepresentation
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 12000

def degree (V : U4) (P : EndM) : ℕ :=
  Nat.sqrt (Module.finrank ℂ (block (actualSectorAlgebra V) P))
def multiplicity (V : U4) (P : EndM) : ℕ :=
  Nat.sqrt (Module.finrank ℂ (dualBlock V P))

def TypeOf (V : U4) (P : EndM) (d m : ℕ) : Prop :=
  0 < d ∧ 0 < m ∧ P.rank = d*m ∧
  Module.finrank ℂ (block (actualSectorAlgebra V) P) = d^2 ∧
  Module.finrank ℂ (dualBlock V P) = m^2

theorem determined {V : U4} {P : EndM} (hp : IsMinimalCentralSectorProjection
    (actualSectorAlgebra V) P) (d m : ℕ) :
    TypeOf V P d m ↔ d = degree V P ∧ m = multiplicity V P := by
  constructor
  · rintro ⟨_,_,_,hd,hm⟩
    rw [degree,multiplicity,hd,hm,Nat.sqrt_eq',Nat.sqrt_eq']
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨s⟩ := units hp
    rw [degree,multiplicity,s.block_size hp,dual_size hp s,Nat.sqrt_eq',Nat.sqrt_eq']
    exact ⟨s.d_pos,s.m_pos,s.multiplicity hp.1.idempotent,s.block_size hp,dual_size hp s⟩

theorem represented {V : U4} {P : EndM} (hp : IsMinimalCentralSectorProjection
    (actualSectorAlgebra V) P) :
    TypeOf V P (degree V P) (multiplicity V P) ∧
    ∃ s : Units (actualSectorAlgebra V) P, s.s.card = degree V P ∧
      s.O.rank = multiplicity V P ∧
      (∀ i : s.s, i.val.rank = multiplicity V P) ∧
      (∀ i j : s.s, (s.e i j)ᴴ = s.e j i) ∧
      (∀ i j k l : s.s, s.e i j * s.e k l =
        @ite EndM (j=k) (Classical.propDecidable _) (s.e i l) 0) ∧
      LinearIndependent ℂ (fun a : s.s × s.s => s.e a.1 a.2) ∧
      Submodule.span ℂ (Set.range fun a : s.s × s.s => s.e a.1 a.2) =
        block (actualSectorAlgebra V) P := by
  classical
  obtain ⟨s⟩ := units hp
  have he : s.s.card = degree V P ∧ s.O.rank = multiplicity V P :=
    (determined hp _ _).mp
      ⟨s.d_pos,s.m_pos,s.multiplicity hp.1.idempotent,s.block_size hp,dual_size hp s⟩
  refine ⟨(determined hp _ _).mpr ⟨rfl,rfl⟩,s,he.1,he.2,fun i => (s.ranks i).trans he.2,
    s.e_adj,?_,s.independent,s.span hp⟩
  intro i j k l
  rw [s.e_mul]
  by_cases h : j=k
  · subst k; simp
  · simp [h]

theorem all_sectors (V : U4) :
    ∃ sectors : Finset EndM,
      (∀ P, P ∈ sectors ↔ IsMinimalCentralSectorProjection (actualSectorAlgebra V) P) ∧
      (∀ P ∈ sectors, TypeOf V P (degree V P) (multiplicity V P)) ∧
      (∑ P ∈ sectors, P) = 1 ∧
      (∀ P ∈ sectors, ∀ Q ∈ sectors, P ≠ Q → P*Q = 0) ∧
      (∑ P ∈ sectors, degree V P * multiplicity V P) = 16 := by
  obtain ⟨s,hs,he,ho⟩ := centralSectorResolution (actualSectorAlgebra V)
  have ht (P : EndM) (hP : P ∈ s) := (determined ((hs P).mp hP) _ _).mpr ⟨rfl,rfl⟩
  refine ⟨s,hs,ht,he,ho,?_⟩
  have h := congrArg Matrix.trace he
  have hh (P : EndM) (hP : P ∈ s) :
      Matrix.trace P = ((degree V P * multiplicity V P:ℕ) : ℂ) := by
    rw [idempotent_trace_rank ((hs _).mp hP).1.idempotent,(ht _ hP).2.2.1]
  have h1 : Matrix.trace (1:EndM) = 16 := by norm_num [Matrix.trace,Fintype.card_prod]
  rw [Matrix.trace_sum,h1,Finset.sum_congr rfl hh] at h
  exact_mod_cast h




end
end ParentDerivedRepresentation

