module
public import ParentDerivedGeneral
public import R1672ActualActions
@[expose] public section

/-! Reduction to the actual ternary hull from the parent alone. -/
namespace ParentDerivedGeneral
open ChallengeIV BoundaryV2 ActualJointSpectrum RestrictBimodule
open scoped Matrix BigOperators ComplexOrder Kronecker
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def Represents (V : U4) (T : EndM) : Prop :=
  Tᴴ = T ∧ T*T=T ∧ LinearMap.range T.mulVecLin =
    Submodule.map rowVec.toLinearMap (hull V)

theorem represents_of_split {V : U4} (s : Split V) : Represents V s.D :=
  ⟨s.selfadj,s.idem,s.range_eq⟩

theorem defect_supported {V : U4} {T : EndM} (h : Represents V T) (a b : Fin 4) :
    T * defect V a b = defect V a b ∧ defect V a b * T = defect V a b := by
  have hleft (u v : Fin 4) : T * defect V u v = defect V u v := by
    ext ⟨i,j⟩ k
    have hi : rowVec (act (defect V u v) (E k.1 k.2)) ∈ LinearMap.range T.mulVecLin := by
      rw [h.2.2]
      exact ⟨_,R1672ActualActions.image_mem V u v (E k.1 k.2),rfl⟩
    obtain ⟨Y,hY⟩ := hi
    change T *ᵥ Y = defect V u v *ᵥ rowVec (E k.1 k.2) at hY
    rw [← act_matrix_unit_entry (T * defect V u v) k i j,← act_matrix_unit_entry (defect V u v) k i j]
    change ((T * defect V u v) *ᵥ rowVec (E k.1 k.2)) (i,j) =
        (defect V u v *ᵥ rowVec (E k.1 k.2)) (i,j)
    rw [← Matrix.mulVec_mulVec,← hY,Matrix.mulVec_mulVec,h.2.1]
  refine ⟨hleft a b,?_⟩
  have hh := congrArg (fun Y : EndM => Yᴴ) (hleft b a)
  change (T * defect V b a)ᴴ = (defect V b a)ᴴ at hh
  rw [Matrix.conjTranspose_mul,h.1,← defect_reverse] at hh
  exact hh

theorem commutes_with_algebra (V : U4) (T : EndM) (hs : Tᴴ=T)
    (hc : ∀ p q : Face, ∀ x y : ℝ, Commute T (spectralCorner V p q x y))
    (hw : ∀ p : Face, Commute T (barredUnitary (plaquette V p.val.1 p.val.2))) :
    ∀ A ∈ actualSectorAlgebra V, Commute T A := by
  have hm : actualSectorAlgebra V ≤ StarSubalgebra.centralizer ℂ ({T}:Set EndM) := by
    apply StarAlgebra.adjoin_le
    intro S hS
    have ht : Commute T S := by
      rcases hS with ⟨p,q,x,y,rfl⟩ | ⟨p,rfl⟩
      · exact hc p q x y
      · exact hw p
    change S ∈ StarSubalgebra.centralizer ℂ ({T} : Set EndM)
    rw [StarSubalgebra.mem_centralizer_iff]
    intro Y hY
    obtain rfl : Y = T := hY
    exact ⟨ht.eq,by change Commute Yᴴ S; rw [hs]; exact ht⟩
  intro A hA
  exact (((StarSubalgebra.mem_centralizer_iff ℂ).mp (hm hA)) T (Set.mem_singleton _)).1

theorem parent_reduces (V : U4) :
    ∃ T : EndM, Represents V T ∧
      (∀ A ∈ actualSectorAlgebra V, Commute T A) ∧
      (∀ a b, T * defect V a b = defect V a b ∧ defect V a b * T = defect V a b) := by
  have finish (T : EndM) (ht : Represents V T)
      (hc : ∀ p q : Face, ∀ x y : ℝ, Commute T (spectralCorner V p q x y)) :
      ∀ A ∈ actualSectorAlgebra V, Commute T A := by
    apply commutes_with_algebra V T ht.1 hc
    intro p
    obtain ⟨h,g⟩ := defect_supported ht p.val.1 p.val.2
    have hd : Commute T (defect V p.val.1 p.val.2) := h.trans g.symm
    simpa only [defect,sub_add_cancel] using hd.add_right (Commute.one_right T)
  by_cases h0 : hull V = ⊥
  · have ht : Represents V 0 := by simp [Represents,h0]
    exact ⟨0,ht,finish _ ht (fun _ _ _ _ => Commute.zero_left _),defect_supported ht⟩
  by_cases h1 : hull V = ⊤
  · have ht : Represents V 1 := by
      simp [Represents,h1,Submodule.map_top, LinearMap.range_eq_top.mpr rowVec.surjective]
    exact ⟨1,ht,finish _ ht (fun _ _ _ _ => Commute.one_left _),defect_supported ht⟩
  obtain ⟨s⟩ := actual_split V h0 h1
  have ht := represents_of_split s
  refine ⟨s.D,ht,finish _ ht ?_,defect_supported ht⟩
  intro p q x y
  rcases proper_corner V h0 h1 p q x y with hz|ho
  · rw [hz]; exact Commute.zero_right _
  · rw [ho]; exact Commute.one_right _


end
end ParentDerivedGeneral

