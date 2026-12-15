module
public import MultiplicityProfile
public import ChallengeIV.IV4ChargeResolution
public import R1672BranchPlacement
@[expose] public section

/-!
Actual restricted corners in the nonzero proper case of the single-parent
classification. All observables range over the unitized multiplier algebras.
No commutation with the derived splitting is required as independent input.
-/
namespace RestrictBimodule
open ChallengeIV BoundaryV2 ActualJointSpectrum
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

def unitized (E : Submodule ℂ M) : Submodule ℂ M := E ⊔ ℂ ∙ (1 : M)

structure Split (V : U4) where
  P : M
  hs : Pᴴ = P
  hp : P*P = P
  cross : Cross V P (1-P)

theorem actual_split (V : U4) (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) : Nonempty (Split V) := by
  obtain ⟨P,hs,hp,_,_,h⟩ := ((actual_bimodule_classification V).resolve_left h0).resolve_right h1
  exact ⟨⟨P,hs,hp,h⟩⟩

private theorem commute_span (P : M) (T : Set M) (ht : ∀ X ∈ T, P * X = X * P)
    {A : M} (ha : A ∈ unitized (Submodule.span ℂ T)) : Commute P A := by
  obtain ⟨B,hb,C,hc,rfl⟩ := Submodule.mem_sup.mp ha
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hc
  have he : P*B=B*P := by
    refine Submodule.span_induction (p := fun X _ => P*X=X*P) ht ?_ ?_ ?_ hb
    · simp
    · intro X Y _ _ hx hy
      rw [Matrix.mul_add,Matrix.add_mul,hx,hy]
    · intro d X _ hx
      rw [Matrix.mul_smul,Matrix.smul_mul,hx]
  show P * (B + c • (1:M)) = (B + c • (1:M)) * P
  rw [Matrix.mul_add,Matrix.add_mul,he,Matrix.mul_smul,Matrix.smul_mul,mul_one,one_mul]

namespace Split
variable {V : U4} (s : Split V)
def Q := 1 - s.P
theorem hqstar : s.Qᴴ = s.Q := by simp [Q,s.hs]
theorem hpq : s.P * s.Q = 0 := by simp [Q,Matrix.mul_sub,s.hp]
theorem hqp : s.Q * s.P = 0 := by simp [Q,Matrix.sub_mul,s.hp]
theorem hq : s.Q * s.Q = s.Q := by
  change s.Q * (1-s.P) = s.Q
  rw [Matrix.mul_sub,s.hqp,mul_one,sub_zero]

theorem swap {X : M} (hX : X ∈ hull V) :
    s.P * X = X * s.Q ∧ s.Q * X = X * s.P := by
  have h : X = s.P * X * s.Q + s.Q * X * s.P := (s.cross X).mp hX
  constructor
  · calc
      s.P * X = s.P * (s.P*X*s.Q+s.Q*X*s.P) := congrArg (s.P * ·) h
      _ = s.P*X*s.Q := by simp only [Matrix.mul_add,← Matrix.mul_assoc,s.hp,s.hpq,zero_mul,add_zero]
      _ = (s.P*X*s.Q+s.Q*X*s.P)*s.Q := by
        simp only [Matrix.add_mul,Matrix.mul_assoc,s.hq,s.hpq,mul_zero,add_zero]
      _ = X*s.Q := congrArg (· * s.Q) h.symm
  · calc
      s.Q * X = s.Q * (s.P*X*s.Q+s.Q*X*s.P) := congrArg (s.Q * ·) h
      _ = s.Q*X*s.P := by simp only [Matrix.mul_add,← Matrix.mul_assoc,s.hq,s.hqp,zero_mul,zero_add]
      _ = (s.P*X*s.Q+s.Q*X*s.P)*s.P := by
        simp only [Matrix.add_mul,Matrix.mul_assoc,s.hp,s.hqp,mul_zero,zero_add]
      _ = X*s.P := congrArg (· * s.P) h.symm

theorem left_comm {A : M} (hA : A ∈ unitized (leftAlgebraSpace (hull V))) :
    Commute s.P A := by
  refine commute_span s.P (leftProducts (hull V)) ?_ hA
  rintro _ ⟨X,hX,Y,hY,rfl⟩
  have ht := congrArg Matrix.conjTranspose (s.swap hY).1
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,s.hs,s.hqstar] at ht
  rw [← Matrix.mul_assoc,(s.swap hX).1,Matrix.mul_assoc,← ht,Matrix.mul_assoc]

theorem right_comm {B : M} (hB : B ∈ unitized (rightAlgebraSpace (hull V))) :
    Commute s.P B := by
  refine commute_span s.P (rightProducts (hull V)) ?_ hB
  rintro _ ⟨X,hX,Y,hY,rfl⟩
  have ht := congrArg Matrix.conjTranspose (s.swap hX).2
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,s.hs,s.hqstar] at ht
  rw [← Matrix.mul_assoc,← ht,Matrix.mul_assoc,(s.swap hY).2,Matrix.mul_assoc]

theorem spectral_comm {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : A ∈ unitized (leftAlgebraSpace (hull V)))
    (hb : B ∈ unitized (rightAlgebraSpace (hull V))) (x y : ℝ) :
    Commute s.P (hermitianSpectralProjector hA x) ∧
    Commute s.P (hermitianSpectralProjector hB y) :=
  ⟨commute_hermitianChargeProjector hA (s.left_comm ha) x,
   commute_hermitianChargeProjector hB (s.right_comm hb) y⟩

def D : EndM := twoSided s.P s.Q + twoSided s.Q s.P
theorem selfadj : s.Dᴴ = s.D := by
  simp only [D, Matrix.conjTranspose_add,twoSided_adjoint,s.hs,s.hqstar]
theorem idem : s.D*s.D=s.D := by
  simp only [D,Matrix.add_mul,Matrix.mul_add,twoSided_mul,s.hp,s.hq,s.hpq,s.hqp]
  have hz : twoSided (0:M) (0:M) = 0 := by simp [twoSided]
  rw [hz,add_zero,zero_add]

theorem action (X : M) : s.D *ᵥ rowVec X = rowVec (s.P*X*s.Q + s.Q*X*s.P) := by
  rw [← act_twoSided,← act_twoSided,map_add]
  exact Matrix.add_mulVec _ _ _

theorem range_eq : LinearMap.range s.D.mulVecLin = Submodule.map rowVec.toLinearMap (hull V) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    refine ⟨rowVec.symm (s.D *ᵥ y), (s.cross _).2 ?_, rowVec.apply_symm_apply _⟩
    apply rowVec.injective
    change rowVec _ = rowVec (s.P * _ * s.Q + s.Q * _ * s.P)
    rw [← s.action, rowVec.apply_symm_apply,Matrix.mulVec_mulVec,s.idem]
  · rintro ⟨X,hx,rfl⟩
    refine ⟨rowVec X,?_⟩
    change s.D *ᵥ rowVec X = rowVec X
    rw [s.action, show s.P*X*s.Q + s.Q*X*s.P = X from ((s.cross X).1 hx).symm]

theorem restrict_range (C : EndM) :
    LinearMap.range (C*s.D).mulVecLin =
      Submodule.map C.mulVecLin (Submodule.map rowVec.toLinearMap (hull V)) := by
  rw [← s.range_eq, Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem commute_Q {A : M} (h : Commute s.P A) : Commute s.Q A := by
  show (1-s.P)*A=A*(1-s.P)
  rw [Matrix.sub_mul,Matrix.mul_sub,h.eq,one_mul,mul_one]

theorem commute_D {L R : M} (hL : Commute s.P L) (hR : Commute s.P R) :
    Commute s.D (twoSided L R) := by
  show s.D * twoSided L R = twoSided L R * s.D
  simp only [D,Matrix.mul_add,Matrix.add_mul,twoSided_mul,hL.eq,hR.eq,
    (s.commute_Q hL).eq,(s.commute_Q hR).eq]

theorem formula (L R : M) : twoSided L R * s.D =
    twoSided (L*s.P) (s.Q*R) + twoSided (L*s.Q) (s.P*R) := by
  rw [D,Matrix.mul_add,twoSided_mul,twoSided_mul]


private theorem prod_idem {ι : Type*} [Fintype ι] {X Y : Operator ι}
    (hx : X*X=X) (hy : Y*Y=Y) (h : Commute X Y) : (X*Y)*(X*Y)=X*Y := by
  rw [Matrix.mul_assoc,← Matrix.mul_assoc Y X,← h.eq,Matrix.mul_assoc X Y Y,
    hy,← Matrix.mul_assoc,hx]

theorem restricted_idem {L R : M} (hi : L*L=L) (hn : R*R=R)
    (hL : Commute s.P L) (hR : Commute s.P R) :
    (twoSided L R * s.D) * (twoSided L R * s.D) = twoSided L R * s.D :=
  prod_idem (by rw [twoSided_mul,hi,hn]) s.idem (s.commute_D hL hR).symm

theorem restricted_star {L R : M} (hi : Lᴴ=L) (hn : Rᴴ=R)
    (hL : Commute s.P L) (hR : Commute s.P R) :
    (twoSided L R * s.D)ᴴ = twoSided L R * s.D := by
  rw [Matrix.conjTranspose_mul,s.selfadj,twoSided_adjoint,hi,hn,(s.commute_D hL hR).eq]

/-- The two summands are the two opposite rectangles in the *same* splitting. -/
theorem restricted_rank {L R : M} (hi : L*L=L) (hn : R*R=R)
    (hL : Commute s.P L) (hR : Commute s.P R) :
    (twoSided L R * s.D).rank =
      (L*s.P).rank * (s.Q*R).rank + (L*s.Q).rank * (s.P*R).rank := by
  have ht := idempotent_trace_rank (s.restricted_idem hi hn hL hR)
  have h1 := idempotent_trace_rank (prod_idem hi s.hp hL.symm)
  have h2 := idempotent_trace_rank (prod_idem s.hq hn (s.commute_Q hR))
  have h3 := idempotent_trace_rank (prod_idem hi s.hq (s.commute_Q hL).symm)
  have h4 := idempotent_trace_rank (prod_idem s.hp hn hR)
  have he : Matrix.trace (twoSided L R * s.D) =
      ((L*s.P).rank : ℂ) * (s.Q*R).rank + ((L*s.Q).rank : ℂ) * (s.P*R).rank := by
    rw [s.formula,Matrix.trace_add,twoSided,twoSided,Matrix.trace_kronecker,
      Matrix.trace_kronecker,Matrix.trace_transpose,Matrix.trace_transpose,h1,h2,h3,h4]
  exact_mod_cast ht.symm.trans he

open R1672BranchPlacement

theorem total_slot (L R : Type*) [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (PL : ProjectionResolution L Index) (PR : ProjectionResolution R Index)
    (hl : PL.support = 1) (hr : PR.support = 1) (a b : Fin 4) :
    (∑ i, ∑ n, Matrix.trace (slot a b * (cornerProjection PL PR i n * s.D))) =
      Matrix.trace (slot a b * s.D) := by
  simp_rw [← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul]
  rw [cornerProjection_sum,hl,hr]
  have he : twoSided (1:M) (1:M) = 1 := by simp [twoSided]
  rw [he,one_mul]

theorem slot_formula (L R : M) (a b : Fin 4) :
    Matrix.trace (slot a b * (twoSided L R * s.D)) =
      Matrix.trace (pauliLine a * (L*s.P)) * Matrix.trace ((s.Q*R) * pauliLine b) +
      Matrix.trace (pauliLine a * (L*s.Q)) * Matrix.trace ((s.P*R) * pauliLine b) := by
  rw [s.formula,Matrix.mul_add,Matrix.trace_add]
  simp only [slot,twoSided_mul]
  simp only [twoSided,Matrix.trace_kronecker,Matrix.trace_transpose]

theorem sum_placements {L R : M} (hi : L*L=L) (hn : R*R=R)
    (hL : Commute s.P L) (hR : Commute s.P R) :
    (∑ a, ∑ b, Matrix.trace (slot a b * (twoSided L R * s.D))) =
      ((twoSided L R * s.D).rank : ℂ) := by
  rw [← idempotent_trace_rank (s.restricted_idem hi hn hL hR)]
  simp_rw [slot_formula,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
  simp only [← Matrix.trace_sum,← Matrix.mul_sum,← Matrix.sum_mul,pauliLine_sum,
    Matrix.one_mul,Matrix.mul_one]
  rw [s.formula,Matrix.trace_add]
  simp only [twoSided,Matrix.trace_kronecker,Matrix.trace_transpose]

/-- This predicate states the restricted result. Its range equality refers to
the actual image of the classified hull and its rank to that image alone. -/
def Correct (L R : M) : Prop :=
  let C := twoSided L R
  let T := C*s.D
  Commute s.P L ∧ Commute s.P R ∧ Commute s.D C ∧
  Tᴴ=T ∧ T*T=T ∧
  LinearMap.range T.mulVecLin =
    Submodule.map C.mulVecLin (Submodule.map rowVec.toLinearMap (hull V)) ∧
  Matrix.trace T = (T.rank : ℂ) ∧
  T.rank = (L*s.P).rank * (s.Q*R).rank + (L*s.Q).rank * (s.P*R).rank ∧
  (∑ a, ∑ b, Matrix.trace (slot a b * T)) = (T.rank : ℂ)

/-- Every pair of spectral levels, with no alignment or extra commutator input. -/
theorem spectral_restriction {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ha : A ∈ unitized (leftAlgebraSpace (hull V)))
    (hb : B ∈ unitized (rightAlgebraSpace (hull V))) (x y : ℝ) :
    s.Correct (hermitianSpectralProjector hA x) (hermitianSpectralProjector hB y) := by
  obtain ⟨hL,hR⟩ := s.spectral_comm hA hB ha hb x y
  have hi := hermitianSpectralProjector_idempotent hA x
  have hn := hermitianSpectralProjector_idempotent hB y
  have ht := s.restricted_idem hi hn hL hR
  exact ⟨hL,hR,s.commute_D hL hR,
    s.restricted_star (hermitianSpectralProjector_selfadjoint hA x)
      (hermitianSpectralProjector_selfadjoint hB y) hL hR,
    ht,s.restrict_range _,idempotent_trace_rank ht,s.restricted_rank hi hn hL hR,
    s.sum_placements hi hn hL hR⟩

theorem ranks_two (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) :
    s.P.rank = 2 ∧ s.Q.rank = 2 := by
  have hd : s.D.rank = 8 := by
    rw [Matrix.rank,s.range_eq, rowVec.finrank_map_eq]
    exact (proper_summary V h0 h1).1
  have ht : s.P.rank * s.Q.rank + s.Q.rank * s.P.rank = 8 := by
    have hr := s.restricted_rank (L:=1) (R:=1) (mul_one _) (mul_one _)
      (Commute.one_right _) (Commute.one_right _)
    have ho : twoSided (1:M) (1:M) = 1 := by simp [twoSided]
    rw [ho,one_mul,one_mul,mul_one,one_mul,mul_one,hd] at hr
    exact hr.symm
  have hm : s.P.rank + s.Q.rank = 4 := by
    have hs : s.P + s.Q = 1 := by simp [Q]
    have tr := congrArg Matrix.trace hs
    rw [Matrix.trace_add,idempotent_trace_rank s.hp,idempotent_trace_rank s.hq] at tr
    have ho : Matrix.trace (1:M) = (4:ℂ) := by norm_num [Matrix.trace,Fintype.card_prod]
    exact_mod_cast tr.trans ho
  have fin : ∀ a b : ℕ, a+b=4 → a*b+b*a=8 → a=2 ∧ b=2 := by
    intro a b hab hp
    have ha : a ≤ 4 := by omega
    interval_cases a <;> omega
  exact fin _ _ hm ht

open scoped Classical

abbrev Level {A : M} (hA : A.IsHermitian) := ↥(Finset.univ.image hA.eigenvalues)

theorem at_most_four {A : M} (hA : A.IsHermitian) :
    Fintype.card (Level hA) ≤ 4 := by
  change Fintype.card ↥(Finset.univ.image hA.eigenvalues) ≤ 4
  rw [Fintype.card_coe]
  exact Finset.card_image_le.trans (by simp)

theorem spectral_sizes {A : M} (hA : A.IsHermitian) :
    (∀ i : Level hA, 0 < ((fullSpectralResolution hA).proj i).rank ∧
      ((fullSpectralResolution hA).proj i).rank ≤ 4) ∧
    (∑ i, ((fullSpectralResolution hA).proj i).rank) = 4 := by
  constructor
  · intro i
    constructor
    · change 0 < (hermitianSpectralProjector hA i.val).rank
      rw [rank_count]
      obtain ⟨k,hk,he⟩ := Finset.mem_image.mp i.property
      exact Finset.card_pos.mpr ⟨k,Finset.mem_filter.mpr ⟨hk,he⟩⟩
    · exact (Matrix.rank_le_card_width _).trans (by simp [Index,WindowIndex])
  · have hsum : ∑ i, (fullSpectralResolution hA).proj i = 1 :=
      (fullSpectralResolution hA).sum_eq
    have he := congrArg Matrix.trace hsum
    have ht (i : Level hA) : Matrix.trace ((fullSpectralResolution hA).proj i) =
        (((fullSpectralResolution hA).proj i).rank : ℂ) :=
      idempotent_trace_rank (by simpa using (fullSpectralResolution hA).orthogonal i i)
    have ho : Matrix.trace (1:M) = (4:ℂ) := by norm_num [Matrix.trace,Fintype.card_prod]
    rw [Matrix.trace_sum,ho] at he
    simp only [ht] at he
    exact_mod_cast he

theorem resolution_total {A : M} (hA : A.IsHermitian) {T : M}
    (ht : T*T=T) (hc : Commute T A) :
    (∑ i, ((fullSpectralResolution hA).proj i * T).rank) = T.rank := by
  have ht' (i : Level hA) : Commute T ((fullSpectralResolution hA).proj i) :=
    commute_hermitianChargeProjector hA hc i.val
  have he (i : Level hA) : Matrix.trace ((fullSpectralResolution hA).proj i * T) =
      ((((fullSpectralResolution hA).proj i * T).rank) : ℂ) :=
    idempotent_trace_rank (prod_idem (by simpa using (fullSpectralResolution hA).orthogonal i i)
      ht (ht' i).symm)
  have hsum : ∑ i, (fullSpectralResolution hA).proj i = 1 := (fullSpectralResolution hA).sum_eq
  have hm : (∑ i, Matrix.trace ((fullSpectralResolution hA).proj i * T)) = Matrix.trace T := by
    rw [← Matrix.trace_sum, ← Matrix.sum_mul, hsum,one_mul]
  rw [idempotent_trace_rank ht] at hm
  simp only [he] at hm
  exact_mod_cast hm

def Totals {A : M} (hA : A.IsHermitian) : Prop :=
  (∑ i, ((fullSpectralResolution hA).proj i * s.P).rank) = 2 ∧
  (∑ i, ((fullSpectralResolution hA).proj i * s.Q).rank) = 2 ∧
  ∀ i : Level hA,
    ((fullSpectralResolution hA).proj i * s.P).rank +
    ((fullSpectralResolution hA).proj i * s.Q).rank =
    ((fullSpectralResolution hA).proj i).rank

theorem totals {A : M} (hA : A.IsHermitian) (hc : Commute s.P A)
    (hr : s.P.rank = 2 ∧ s.Q.rank = 2) : s.Totals hA := by
  refine ⟨(resolution_total hA s.hp hc).trans hr.1,
    (resolution_total hA s.hq (s.commute_Q hc)).trans hr.2,?_⟩
  intro i
  let L := (fullSpectralResolution hA).proj i
  have hi : L*L=L := by simpa [L] using (fullSpectralResolution hA).orthogonal i i
  have hL : Commute s.P L := commute_hermitianChargeProjector hA hc i.val
  have ht : Matrix.trace (L*s.P + L*s.Q) = Matrix.trace L := by
    rw [← Matrix.mul_add,show s.P+s.Q=1 by simp [Q],mul_one]
  rw [Matrix.trace_add,idempotent_trace_rank (prod_idem hi s.hp hL.symm),
    idempotent_trace_rank (prod_idem hi s.hq (s.commute_Q hL).symm),
    idempotent_trace_rank hi] at ht
  exact_mod_cast ht

end Split

/-- One splitting is supplied by the actual classification. It works for all
choices of Hermitian observables in the two unitized multiplier algebras. -/
theorem restricted_for_parent (V : U4) (h0 : hull V ≠ ⊥) (h1 : hull V ≠ ⊤) :
    ∃ s : Split V, (s.P.rank = 2 ∧ s.Q.rank = 2) ∧ ∀ (A B : M) (hA : A.IsHermitian) (hB : B.IsHermitian),
      A ∈ unitized (leftAlgebraSpace (hull V)) →
      B ∈ unitized (rightAlgebraSpace (hull V)) →
      s.Totals hA ∧ s.Totals hB ∧ ∀ x y : ℝ, s.Correct (hermitianSpectralProjector hA x) (hermitianSpectralProjector hB y) := by
  obtain ⟨s⟩ := actual_split V h0 h1
  have hr := s.ranks_two h0 h1
  exact ⟨s,hr,fun _ _ hA hB ha hb =>
    ⟨s.totals hA (s.left_comm ha) hr,s.totals hB (s.right_comm hb) hr,
      s.spectral_restriction hA hB ha hb⟩⟩




















end
end RestrictBimodule
