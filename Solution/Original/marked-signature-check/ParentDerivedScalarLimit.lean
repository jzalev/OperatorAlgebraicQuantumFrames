module
public import ParentDerivedScalarProper
@[expose] public section
namespace ParentDerivedScalar
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedFullRank ParentDerivedGeneral
  ParentDerivedRepresentation ParentDerivedFullCarrier ParentDerivedCycle
  ParentDerivedTypeCounts CarrierTypes
open scoped Matrix BigOperators Kronecker ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 14000


def fixedType (V : U4) (P : M) : ℕ := Module.finrank ℂ (fixedBlock V P)

theorem fixed_alternatives {V : U4} (h : Shape V 1 1 4) (hf : hull V = ⊤)
    {P : M} (hp : IsMinimalCentralSectorProjection (commonCommutant V) P) :
    (P.rank = 1 ∧ fixedType V P = 1) ∨ (P.rank = 2 ∧ fixedType V P = 1) ∨
    (P.rank = 4 ∧ fixedType V P = 1) ∨ (P.rank = 4 ∧ fixedType V P = 4) := by
  obtain ⟨d,m,hd,hm,hr,hs⟩ := ParentDerivedRepresentationGeneric.representation hp
  have he : fixedType V P=d^2 := hs
  have hr0 := Matrix.rank_le_card_width P
  norm_num [WindowIndex,Index] at hr0
  have hd' : d≤4 := le_trans (by rw [hr]; exact Nat.le_mul_of_pos_right _ hm) hr0
  have hm' : m≤4 := le_trans (by rw [hr]; exact Nat.le_mul_of_pos_left _ hd) hr0
  have hn := fixed_no_three hp
  have h2 : P.rank=2 → fixedType V P ≠ 4 := by
    intro h2 h4
    exact rank_two_forces_proper h hp h2 (by rw [h2]; exact h4) hf
  have h4 : P.rank=4 → fixedType V P ≠ 16 := by
    intro h4 hh
    have hz := rank_four_forces_zero hp h4 (by rw [h4]; exact hh)
    exact top_ne_bot (hf.symm.trans hz)
  interval_cases d <;> norm_num at he hr <;> omega

theorem dim_sum {V : U4} (s : Finset M)
    (hs : ∀ P, P ∈ s ↔ IsMinimalCentralSectorProjection (commonCommutant V) P)
    (ht : ∑ P ∈ s, P = 1) :
    Module.finrank ℂ (commonCommutantSpace V) = ∑ P ∈ s, fixedType V P := by
  classical
  let f : commonCommutantSpace V →ₗ[ℂ] ((P : s) → fixedBlock V P.val) :=
    { toFun := fun X P => ⟨X.val * P.val,X.val,X.property,rfl⟩
      map_add' := by intro X Y;funext P;apply Subtype.ext;exact add_mul X.val Y.val P.val
      map_smul' := by intro a X;funext P;apply Subtype.ext;exact smul_mul_assoc _ X.val P.val }
  have hinj : Function.Injective f := by
    intro X Y hXY
    have hb : ∀ P ∈ s, X.val*P=Y.val*P := by
      intro P hp
      exact congrArg Subtype.val (congrFun hXY ⟨P,hp⟩)
    have hh := Finset.sum_congr (s₁:=s) rfl hb
    rw [← Finset.mul_sum,← Finset.mul_sum,ht,mul_one,mul_one] at hh
    exact Subtype.ext hh
  have hsur : Function.Surjective f := by
    intro Y
    have mem (P : s) : (Y P).val ∈ commonCommutantSpace V := by
      obtain ⟨X,hX,h⟩ := (Y P).property
      rw [← h,LinearMap.mulRight_apply]
      exact (commonCommutant V).mul_mem hX ((hs _).mp P.property).1.mem
    refine ⟨⟨∑ P : s, (Y P).val,Submodule.sum_mem _ fun P _ => mem P⟩,?_⟩
    funext Q
    apply Subtype.ext
    change (∑ P : s, (Y P).val) * Q.val = (Y Q).val
    rw [Finset.sum_mul,Finset.sum_eq_single Q]
    · obtain ⟨X,_,he⟩ := (Y Q).property
      rw [← he,LinearMap.mulRight_apply,mul_assoc,((hs _).mp Q.property).1.idempotent]
    · intro P _ hp
      obtain ⟨X,_,he⟩ := (Y P).property
      rw [← he,LinearMap.mulRight_apply,mul_assoc,distinctMinimalCentralSectors_mul_zero
        ((hs _).mp P.property) ((hs _).mp Q.property) (fun h0 => hp (Subtype.ext h0)),mul_zero]
    · simp
  rw [(LinearEquiv.ofBijective f ⟨hinj,hsur⟩).finrank_eq,Module.finrank_pi_fintype]
  exact Finset.sum_attach s (fixedType V)

theorem fixed_limit {V : U4} (h : Shape V 1 1 4) (hf : hull V = ⊤) :
    1 ≤ (T V).rank ∧ (T V).rank ≤ 4 := by
  obtain ⟨s,hs,h1,_⟩ := centralSectorResolution (commonCommutant V)
  have hsum : (∑ P ∈ s, P.rank) = 4 := by
    have hh := congrArg Matrix.trace h1
    rw [Matrix.trace_sum,Matrix.trace_one] at hh
    have ht : (∑ P ∈ s, P.trace) = ∑ P ∈ s, (P.rank : ℂ) :=
      Finset.sum_congr rfl (fun P hP => idempotent_trace_rank ((hs P).mp hP).1.idempotent)
    rw [ht] at hh
    norm_num [Index,WindowIndex] at hh
    exact_mod_cast hh
  constructor
  · exact ParentDerivedRepresentation.positive_rank (A:=actualSectorAlgebra V) ⟨mem V,adj V,idem V,nonzero V⟩
  · rw [rank_fixed,dim_sum s hs h1,← hsum]
    exact Finset.sum_le_sum (fun P hp => by
      have hh := fixed_alternatives h hf ((hs _).mp hp)
      omega)




end
end ParentDerivedScalar

