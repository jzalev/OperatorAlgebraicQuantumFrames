module
public import PartVIncidentInteraction
public import Mathlib.Algebra.Star.NonUnitalSubalgebra
@[expose] public section

/-! The concrete full-record inclusion gives a faithful star-algebra
representation with unit J J-dagger on its range. Its central projections
are derived from that represented algebra, not assigned as new labels. -/
namespace PartVSupportedSectorMatch
open BoundaryV2 ChallengeIV PartVRepresentedResolution
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem recovery (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (X : Operator κ) :
    Jᴴ*represented J X*J=X := by
  calc
    _ = (Jᴴ*J)*X*(Jᴴ*J) := by simp only [represented,Matrix.mul_assoc]
    _ = _ := by rw [hJ,Matrix.one_mul,Matrix.mul_one]

theorem injective (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) :
    Function.Injective (represented J) := by
  intro X Y he
  have h := congrArg (fun Z : Operator ι => Jᴴ*Z*J) he
  simpa only [recovery J hJ] using h

theorem rep_star (J : Matrix ι κ ℂ) (X : Operator κ) :
    represented J Xᴴ=(represented J X)ᴴ := by
  simp only [represented,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem rep_add (J : Matrix ι κ ℂ) (X Y : Operator κ) :
    represented J (X+Y)=represented J X+represented J Y := by
  simp only [represented,Matrix.mul_add,Matrix.add_mul]

theorem rep_smul (J : Matrix ι κ ℂ) (z : ℂ) (X : Operator κ) :
    represented J (z • X)=z • represented J X := by
  simp only [represented,Matrix.mul_smul,Matrix.smul_mul]

theorem rep_zero (J : Matrix ι κ ℂ) : represented J (0:Operator κ)=0 := by
  simp [represented]

def image (A : StarSubalgebra ℂ (Operator κ)) (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) :
    NonUnitalStarSubalgebra ℂ (Operator ι) where
  carrier := {Y | ∃ X∈A,represented J X=Y}
  zero_mem' := ⟨0,A.zero_mem,rep_zero J⟩
  add_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    exact ⟨X+Y,A.add_mem hX hY,rep_add J X Y⟩
  mul_mem' := by
    rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
    exact ⟨X*Y,A.mul_mem hX hY,(represented_mul J hJ X Y).symm⟩
  smul_mem' := by
    rintro z _ ⟨X,hX,rfl⟩
    exact ⟨z • X,A.smul_mem hX z,rep_smul J z X⟩
  star_mem' := by
    rintro _ ⟨X,hX,rfl⟩
    exact ⟨Xᴴ,star_mem hX,rep_star J X⟩

theorem image_unit (A : StarSubalgebra ℂ (Operator κ))
    (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) :
    J*Jᴴ∈image A J hJ ∧
      ∀ X∈image A J hJ,(J*Jᴴ)*X=X ∧ X*(J*Jᴴ)=X := by
  refine ⟨⟨1,A.one_mem,by simp [represented]⟩,?_⟩
  rintro _ ⟨X,_,rfl⟩
  exact ⟨represented_one_left J hJ X,represented_one_right J hJ X⟩

/-- The represented algebra is obtained from the represented generators
and the represented unit. It is not enlarged to the full matrix algebra
of the padded coordinates. -/
theorem image_adjoin (s : Set (Operator κ)) (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) :
    image (StarAlgebra.adjoin ℂ s) J hJ=
      NonUnitalStarAlgebra.adjoin ℂ
        (insert (J*Jᴴ) ((represented J) '' s)) := by
  apply le_antisymm
  · rintro _ ⟨X,hX,rfl⟩
    refine StarAlgebra.adjoin_induction
      (p := fun X _ => represented J X∈NonUnitalStarAlgebra.adjoin ℂ
        (insert (J*Jᴴ) ((represented J) '' s))) ?_ ?_ ?_ ?_ ?_ hX
    · intro X hs
      exact NonUnitalStarAlgebra.mem_adjoin_of_mem ℂ (Set.mem_insert_of_mem _ ⟨X,hs,rfl⟩)
    · intro z
      rw [Algebra.algebraMap_eq_smul_one,rep_smul]
      have hu : represented J (1:Operator κ)=J*Jᴴ := by simp [represented]
      rw [hu]
      exact SMulMemClass.smul_mem z
        (NonUnitalStarAlgebra.mem_adjoin_of_mem ℂ (Set.mem_insert _ _))
    · intro X Y _ _ hx hy
      rw [rep_add]
      exact add_mem hx hy
    · intro X Y _ _ hx hy
      rw [← represented_mul J hJ]
      exact mul_mem hx hy
    · intro X _ hx
      change represented J Xᴴ∈ _
      rw [rep_star]
      exact star_mem hx
  · apply NonUnitalStarAlgebra.adjoin_le
    intro X hX
    rcases hX with rfl | ⟨Y,hY,rfl⟩
    · exact (image_unit (StarAlgebra.adjoin ℂ s) J hJ).1
    · exact ⟨Y,StarAlgebra.mem_adjoin_of_mem ℂ hY,rfl⟩

structure CentralIn (S : Set (Operator ι)) (P : Operator ι) : Prop where
  mem : P∈S
  selfadjoint : Pᴴ=P
  idempotent : P*P=P
  nonzero : P≠0
  central : ∀ X∈S,Commute P X

def MinimalCentralIn (S : Set (Operator ι)) (P : Operator ι) : Prop :=
  CentralIn S P ∧ ∀ Q,CentralIn S Q → Q*P=Q → Q=P

theorem central_iff (A : StarSubalgebra ℂ (Operator κ))
    (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (P : Operator κ) :
    CentralIn (image A J hJ : Set _) (represented J P) ↔ IsCentralSectorProjection A P := by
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

theorem minimal_iff (A : StarSubalgebra ℂ (Operator κ))
    (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (P : Operator κ) :
    MinimalCentralIn (image A J hJ : Set _) (represented J P) ↔
      IsMinimalCentralSectorProjection A P := by
  constructor
  · rintro ⟨hc,hm⟩
    refine ⟨(central_iff A J hJ P).mp hc,?_⟩
    intro Q hQ hQP
    apply injective J hJ
    apply hm _ ((central_iff A J hJ Q).mpr hQ)
    rw [represented_mul J hJ,hQP]
  · rintro ⟨hc,hm⟩
    refine ⟨(central_iff A J hJ P).mpr hc,?_⟩
    intro Q hQ hQP
    obtain ⟨X,hX,he⟩ := hQ.mem
    subst Q
    have hx := (central_iff A J hJ X).mp hQ
    have hXP : X*P=X := by
      apply injective J hJ
      rw [← represented_mul J hJ]
      exact hQP
    rw [hm X hx hXP]

theorem all_minimal (A : StarSubalgebra ℂ (Operator κ))
    (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (Q : Operator ι) :
    MinimalCentralIn (image A J hJ : Set _) Q ↔
      ∃ P,IsMinimalCentralSectorProjection A P ∧ represented J P=Q := by
  constructor
  · intro h
    obtain ⟨P,_,rfl⟩ := h.1.mem
    exact ⟨P,(minimal_iff A J hJ P).mp h,rfl⟩
  · rintro ⟨P,hP,rfl⟩
    exact (minimal_iff A J hJ P).mpr hP

theorem generated_minimal_iff (s : Set (Operator κ))
    (J : Matrix ι κ ℂ) (hJ : Jᴴ*J=1) (Q : Operator ι) :
    MinimalCentralIn
      (NonUnitalStarAlgebra.adjoin ℂ (insert (J*Jᴴ) ((represented J) '' s)) : Set _) Q ↔
      ∃ P,IsMinimalCentralSectorProjection (StarAlgebra.adjoin ℂ s) P ∧
        represented J P=Q := by
  rw [← image_adjoin]
  exact all_minimal _ J hJ Q







end
end PartVSupportedSectorMatch
