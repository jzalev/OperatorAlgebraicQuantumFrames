module
public import OrderedCorners
public import ChallengeIV.ActualSectors
@[expose] public section

/-!
The spectral resolutions in this file are outputs of the actual six
plaquettes of ONE parent. There are no independently selected Hermitian
observables, partitions, or branch directions.
-/
namespace ParentDerivedAlgebra
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
open ChallengeIV BoundaryV2 ActualJointSpectrum
open scoped Matrix BigOperators ComplexOrder

def connection (V : U4) (p q r : Face) (x y x' y' : ℝ) : EndM :=
  spectralCorner V p q x y * defect V r.val.1 r.val.2 *
    spectralCorner V p q x' y'

def transitionAlgebra (V : U4) : StarSubalgebra ℂ EndM :=
  StarAlgebra.adjoin ℂ
    ({S | ∃ (p q : Face) (x y : ℝ), S = spectralCorner V p q x y} ∪
     {S | ∃ (p q r : Face) (x y x' y' : ℝ), S = connection V p q r x y x' y'})

theorem spectral_as_resolution (V : U4) (p q : Face)
    (i : labels V p) (n : labels V q) :
    spectralCorner V p q i.val n.val = cornerProjection (res V p) (res V q) i n := rfl

theorem actual_pair_complete (V : U4) (p q : Face) :
    (∑ i : labels V p, ∑ n : labels V q,
      spectralCorner V p q i.val n.val) = 1 := by
  simp only [spectral_as_resolution]
  exact derived_joint_resolution _ _

theorem recover_actual_defect (V : U4) (p q r : Face) :
    (∑ i : labels V p, ∑ n : labels V q,
     ∑ i' : labels V p, ∑ n' : labels V q,
       connection V p q r i.val n.val i'.val n'.val) = defect V r.val.1 r.val.2 := by
  simp only [connection, ← Matrix.mul_sum, ← Matrix.sum_mul,
    actual_pair_complete, mul_one, one_mul]

theorem actual_transition_algebra (V : U4) :
    transitionAlgebra V = actualSectorAlgebra V := by
  apply le_antisymm
  · apply StarAlgebra.adjoin_le
    intro S hS
    rcases hS with ⟨p,q,x,y,rfl⟩ | ⟨p,q,r,x,y,x',y',rfl⟩
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨p,q,x,y,rfl⟩)
    · have hc (a b : ℝ) : spectralCorner V p q a b ∈ actualSectorAlgebra V :=
        StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨p,q,a,b,rfl⟩)
      have hw : barredUnitary (plaquette V r.val.1 r.val.2) ∈ actualSectorAlgebra V :=
        StarAlgebra.mem_adjoin_of_mem ℂ (Or.inr ⟨r,rfl⟩)
      exact (actualSectorAlgebra V).mul_mem
        ((actualSectorAlgebra V).mul_mem (hc x y)
          ((actualSectorAlgebra V).sub_mem hw (actualSectorAlgebra V).one_mem)) (hc x' y')
  · apply StarAlgebra.adjoin_le
    intro S hS
    rcases hS with ⟨p,q,x,y,rfl⟩ | ⟨r,rfl⟩
    · exact StarAlgebra.mem_adjoin_of_mem ℂ (Or.inl ⟨p,q,x,y,rfl⟩)
    · let p : Face := ⟨(0,1),by decide⟩
      have hd : defect V r.val.1 r.val.2 ∈ transitionAlgebra V := by
        rw [← recover_actual_defect V p p r]
        apply (transitionAlgebra V).sum_mem
        intro i _
        apply (transitionAlgebra V).sum_mem
        intro n _
        apply (transitionAlgebra V).sum_mem
        intro i' _
        apply (transitionAlgebra V).sum_mem
        intro n' _
        exact StarAlgebra.mem_adjoin_of_mem ℂ
          (Or.inr ⟨p,p,r,i.val,n.val,i'.val,n'.val,rfl⟩)
      have hh : defect V r.val.1 r.val.2 + 1 ∈ transitionAlgebra V :=
        (transitionAlgebra V).add_mem hd (transitionAlgebra V).one_mem
      change barredUnitary (plaquette V r.val.1 r.val.2) ∈ transitionAlgebra V
      unfold defect at hh
      rw [sub_add_cancel] at hh
      exact hh

theorem parent_determines_sectors (V : U4) :
    ∃ sectors : Finset EndM,
      (∀ P, P ∈ sectors ↔ IsMinimalCentralSectorProjection (transitionAlgebra V) P) ∧
      (∑ P ∈ sectors, P = 1) ∧
      (∀ P ∈ sectors, ∀ Q ∈ sectors, P ≠ Q → P*Q=0) := by
  rw [actual_transition_algebra]
  exact actual_sector_resolution V

theorem unique_sector_set (V : U4) (s t : Finset EndM)
    (hs : ∀ P, P ∈ s ↔ IsMinimalCentralSectorProjection (transitionAlgebra V) P)
    (ht : ∀ P, P ∈ t ↔ IsMinimalCentralSectorProjection (transitionAlgebra V) P) :
    s = t := by
  ext P
  exact (hs P).trans (ht P).symm






end
end ParentDerivedAlgebra
