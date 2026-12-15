module
public import ParentDerivedScalarLimit
@[expose] public section
namespace WindowSymmetryBound
open ChallengeIV BoundaryV2 ActualJointSpectrum ParentDerivedQuadratic
  ParentDerivedFullCommutant ParentDerivedGeneral ParentDerivedFullCarrier
  ParentDerivedScalar
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

/-- Every simple block of the commutant of the implementing plaquettes
has matrix size at most two, unless the entire defect space vanishes.
This is not a bound on ranks in the 16-dimensional operator space. -/
theorem commutant_size (V : U4) :
    hull V = ⊥ ∨
    ∀ P : M, IsMinimalCentralSectorProjection (commonCommutant V) P →
      ∃ d m : ℕ, 0 < d ∧ d ≤ 2 ∧ 0 < m ∧ P.rank = d*m ∧
        Module.finrank ℂ (fixedBlock V P) = d^2 := by
  by_cases hzero : hull V = ⊥
  · exact Or.inl hzero
  right
  intro P hp
  obtain ⟨d,m,hd,hm,hr,hs⟩ := ParentDerivedRepresentationGeneric.representation hp
  have he : Module.finrank ℂ (fixedBlock V P) = d^2 := hs
  have hu := Matrix.rank_le_card_width P
  norm_num [WindowIndex,Index] at hu
  have hn := fixed_no_three hp
  have hle : d ≤ P.rank := by
    rw [hr]
    exact Nat.le_mul_of_pos_right _ hm
  refine ⟨d,m,hd,?_,hm,hr,he⟩
  by_contra! h
  have h4 : P.rank = 4 := by omega
  have hm1 : m=1 := by
    have hu' : 3*m ≤ d*m := Nat.mul_le_mul_right _ h
    omega
  rw [hm1,mul_one] at hr
  exact hzero (rank_four_forces_zero hp h4 (by rw [he,hr]))

end
end WindowSymmetryBound
