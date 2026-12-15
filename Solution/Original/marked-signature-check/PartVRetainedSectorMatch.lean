module
public import PartVActualRepresentationMatch
@[expose] public section

/-! Restricting the full represented algebra to its already derived
retained central support does not supply a new sector decomposition.
The minimal central projectors are exactly the retained old ones. -/
namespace PartVRetainedSectorMatch
open BoundaryV2 ChallengeIV PartVSupportedSectorMatch PartVRetainedSource
open PartVRepresentedResolution PartVOccurrenceProducts
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def cut (A : StarSubalgebra ℂ (Operator κ)) (S : Operator κ) : Set (Operator κ) :=
  {Q | ∃ X∈A,S*X*S=Q}

theorem cut_support (A : StarSubalgebra ℂ (Operator κ)) (S Q : Operator κ)
    (hS : S*S=S) (hQ : Q∈cut A S) : S*Q=Q ∧ Q*S=Q := by
  obtain ⟨X,_,rfl⟩ := hQ
  constructor
  · calc
      _ = (S*S)*X*S := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS]
  · calc
      _ = S*X*(S*S) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS]

theorem central_cut_iff (A : StarSubalgebra ℂ (Operator κ)) (S Q : Operator κ)
    (hmem : S∈A) (hstar : Sᴴ=S) (hS : S*S=S)
    (hc : ∀ Y∈A,Commute S Y) :
    CentralIn (cut A S) Q ↔ IsCentralSectorProjection A Q ∧ Q*S=Q := by
  constructor
  · intro h
    have hs := cut_support A S Q hS h.mem
    refine ⟨⟨?_,h.selfadjoint,h.idempotent,h.nonzero,?_⟩,hs.2⟩
    · obtain ⟨X,hX,rfl⟩ := h.mem
      exact A.mul_mem (A.mul_mem hmem hX) hmem
    · intro Y hY
      have he := (h.central (S*Y*S) ⟨Y,hY,rfl⟩).eq
      have hl : Q*(S*Y*S)=Q*Y := by
        calc
          _ = (Q*S)*Y*S := by simp only [Matrix.mul_assoc]
          _ = Q*(Y*S) := by rw [hs.2,Matrix.mul_assoc]
          _ = Q*(S*Y) := by rw [← (hc Y hY).eq]
          _ = _ := by rw [← Matrix.mul_assoc,hs.2]
      have hr : (S*Y*S)*Q=Y*Q := by
        calc
          _ = (S*Y)*(S*Q) := by simp only [Matrix.mul_assoc]
          _ = (Y*S)*Q := by rw [hs.1,(hc Y hY).eq]
          _ = _ := by rw [Matrix.mul_assoc,hs.1]
      change Q*Y=Y*Q
      exact hl.symm.trans (he.trans hr)
  · rintro ⟨h,hQS⟩
    have hSQ : S*Q=Q := by
      have he := congrArg Matrix.conjTranspose hQS
      simpa only [Matrix.conjTranspose_mul,hstar,h.selfadjoint] using he
    refine ⟨⟨Q,h.mem,by rw [hSQ,hQS]⟩,h.selfadjoint,h.idempotent,h.nonzero,?_⟩
    rintro _ ⟨X,hX,rfl⟩
    exact h.central _ (A.mul_mem (A.mul_mem hmem hX) hmem)

theorem minimal_cut_iff (A : StarSubalgebra ℂ (Operator κ)) (S Q : Operator κ)
    (hmem : S∈A) (hstar : Sᴴ=S) (hS : S*S=S)
    (hc : ∀ Y∈A,Commute S Y) :
    MinimalCentralIn (cut A S) Q ↔ IsMinimalCentralSectorProjection A Q ∧ Q*S=Q := by
  constructor
  · rintro ⟨hq,hm⟩
    have hq' := (central_cut_iff A S Q hmem hstar hS hc).mp hq
    refine ⟨⟨hq'.1,?_⟩,hq'.2⟩
    intro R hR hRQ
    have hRS : R*S=R := by
      calc
        _ = (R*Q)*S := by rw [hRQ]
        _ = _ := by rw [Matrix.mul_assoc,hq'.2,hRQ]
    exact hm R ((central_cut_iff A S R hmem hstar hS hc).mpr ⟨hR,hRS⟩) hRQ
  · rintro ⟨⟨hq,hm⟩,hQS⟩
    refine ⟨(central_cut_iff A S Q hmem hstar hS hc).mpr ⟨hq,hQS⟩,?_⟩
    intro R hR hRQ
    exact hm R ((central_cut_iff A S R hmem hstar hS hc).mp hR).1 hRQ

def setImage (S : Set (Operator κ)) (J : Matrix ι κ ℂ) : Set (Operator ι) :=
  {Q | ∃ X∈S,represented J X=Q}

theorem central_set_image_iff (S : Set (Operator κ)) (J : Matrix ι κ ℂ)
    (hJ : Jᴴ*J=1) (P : Operator κ) :
    CentralIn (setImage S J) (represented J P) ↔ CentralIn S P := by
  constructor
  · intro h
    obtain ⟨X,hX,he⟩ := h.mem
    have hXP : X=P := injective J hJ he
    subst X
    refine ⟨hX,?_,?_,?_,?_⟩
    · apply injective J hJ
      rw [rep_star,h.selfadjoint]
    · apply injective J hJ
      rw [← represented_mul J hJ,h.idempotent]
    · intro hz
      apply h.nonzero
      rw [hz,rep_zero]
    · intro Y hY
      change P*Y=Y*P
      apply injective J hJ
      rw [← represented_mul J hJ,← represented_mul J hJ]
      exact (h.central _ ⟨Y,hY,rfl⟩).eq
  · intro h
    refine ⟨⟨P,h.mem,rfl⟩,?_,?_,?_,?_⟩
    · rw [← rep_star,h.selfadjoint]
    · rw [represented_mul J hJ,h.idempotent]
    · intro hz
      apply h.nonzero
      apply injective J hJ
      rw [hz,rep_zero]
    · rintro _ ⟨Y,hY,rfl⟩
      change represented J P*represented J Y=represented J Y*represented J P
      rw [represented_mul J hJ,represented_mul J hJ,(h.central Y hY).eq]

theorem minimal_set_image_iff (S : Set (Operator κ)) (J : Matrix ι κ ℂ)
    (hJ : Jᴴ*J=1) (P : Operator κ) :
    MinimalCentralIn (setImage S J) (represented J P) ↔ MinimalCentralIn S P := by
  constructor
  · rintro ⟨hc,hm⟩
    refine ⟨(central_set_image_iff S J hJ P).mp hc,?_⟩
    intro Q hQ hQP
    apply injective J hJ
    apply hm _ ((central_set_image_iff S J hJ Q).mpr hQ)
    rw [represented_mul J hJ,hQP]
  · rintro ⟨hc,hm⟩
    refine ⟨(central_set_image_iff S J hJ P).mpr hc,?_⟩
    intro Q hQ hQP
    obtain ⟨X,hX,he⟩ := hQ.mem
    subst Q
    have hx := (central_set_image_iff S J hJ X).mp hQ
    have hXP : X*P=X := by
      apply injective J hJ
      rw [← represented_mul J hJ]
      exact hQP
    rw [hm X hx hXP]

theorem retained_support_mem (A : StarSubalgebra ℂ EndM) (V : U4) : support A V∈A := by
  classical
  apply A.sum_mem
  intro P hP
  exact (((sectors_spec A).1 P).mp (Finset.mem_filter.mp hP).1).1.mem

theorem retained_support_central (A : StarSubalgebra ℂ EndM) (V : U4)
    (Y : EndM) (hY : Y∈A) : Commute (support A V) Y := by
  classical
  change support A V*Y=Y*support A V
  simp only [support,Matrix.sum_mul,Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro P hP
  exact ((((sectors_spec A).1 P).mp (Finset.mem_filter.mp hP).1).1.central Y hY).eq

theorem actual_retained_minimal (A : StarSubalgebra ℂ EndM) (V : U4) (P : EndM) :
    MinimalCentralIn (cut A (support A V)) P ↔
      IsMinimalCentralSectorProjection A P ∧ P*support A V=P :=
  minimal_cut_iff A _ P (retained_support_mem A V) (support_star A V)
    (support_idem A V) (retained_support_central A V)

theorem represented_retained_minimal (A : StarSubalgebra ℂ EndM) (V : U4) (P : EndM) :
    MinimalCentralIn (setImage (cut A (support A V)) (PartVSourcePauliFrame.pauliInclusion V))
      (represented (PartVSourcePauliFrame.pauliInclusion V) P) ↔
      IsMinimalCentralSectorProjection A P ∧ P*support A V=P := by
  rw [minimal_set_image_iff _ _ (PartVSourcePauliFrame.pauliInclusion_gram V)]
  exact actual_retained_minimal A V P





end
end PartVRetainedSectorMatch
