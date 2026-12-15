module
public import PartVMomentumSourceMatch
@[expose] public section

/-! Apply the balance criterion to the full spectral resolutions of the
momentum operators themselves. Central defect-type projectors need not
resolve their internal spectra. No momentum-balance identity is assumed. -/
namespace PartVMomentumSpectralApplication
open BoundaryV2 ChallengeIV PartVInteractionBalance PartV2TraceCoherence
open scoped Matrix BigOperators ComplexOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {κ : Type} [Fintype κ] [DecidableEq κ]

abbrev Level {A : Operator κ} (hA : A.IsHermitian) := ↥(spectralValues hA)

def resolution {A : Operator κ} (hA : A.IsHermitian) :
    ProjectionResolution (Level hA) κ where
  proj a := hermitianSpectralProjector hA a.val
  support := 1
  selfadjoint a := hermitianSpectralProjector_selfadjoint _ _
  orthogonal a b := by
    have he := spectral_product hA a.val b.val
    simpa only [Subtype.val_inj] using he
  sum_eq := (Finset.sum_coe_sort (spectralValues hA)
    (fun a => hermitianSpectralProjector hA a)).trans (spectral_complete hA)

theorem actual_spectral_weights {A : Operator κ} (hA : A.IsHermitian) :
    weighted (resolution hA) (fun a => (a.val:ℂ))=A := by
  change (∑ a : Level hA,(a.val:ℂ) • hermitianSpectralProjector hA a.val)=A
  rw [show (∑ a : Level hA,(a.val:ℂ) • hermitianSpectralProjector hA a.val)=
    ∑ lambda∈spectralValues hA,(lambda:ℂ) • hermitianSpectralProjector hA lambda from
      Finset.sum_coe_sort (spectralValues hA)
        (fun lambda : ℝ => (lambda:ℂ) • hermitianSpectralProjector hA lambda)]
  have he := hermitianSpectralProjector_weighted_sum hA (fun x => (x:ℂ))
  change (∑ lambda∈spectralValues hA,(lambda:ℂ) • hermitianSpectralProjector hA lambda)=A
  unfold spectralValues
  rw [he]
  exact hA.spectral_theorem.symm

/-- The levels and their projectors here are derived from the independent
total observables. This iff is a diagnostic/application theorem, not a
proof that either side holds for the framework's actual momentum totals. -/
theorem total_balance_iff_spectral_blocks
    (U : Matrix.unitaryGroup κ ℂ) (localMinus incidentMinus localPlus incidentPlus : Operator κ)
    (hMinus : (localMinus+incidentMinus).IsHermitian)
    (hPlus : (localPlus+incidentPlus).IsHermitian) :
    adjointAction (U:Operator κ)ᴴ localPlus-localMinus+
      (adjointAction (U:Operator κ)ᴴ incidentPlus-incidentMinus)=0 ↔
      ∀ a : Level hMinus,∀ b : Level hPlus,a.val≠b.val →
        hermitianSpectralProjector hPlus b.val*(U:Operator κ)*
          hermitianSpectralProjector hMinus a.val=0 := by
  have ht := conserved_iff_block_selection (resolution hMinus) (resolution hPlus)
    rfl rfl U (fun a => (a.val:ℂ)) (fun b => (b.val:ℂ))
  rw [actual_spectral_weights,actual_spectral_weights] at ht
  have hleft : adjointAction (U:Operator κ)ᴴ localPlus-localMinus+
      (adjointAction (U:Operator κ)ᴴ incidentPlus-incidentMinus)=0 ↔
      adjointAction (U:Operator κ)ᴴ (localPlus+incidentPlus)=localMinus+incidentMinus := by
    have hs : adjointAction (U:Operator κ)ᴴ localPlus-localMinus+
        (adjointAction (U:Operator κ)ᴴ incidentPlus-incidentMinus)=
        adjointAction (U:Operator κ)ᴴ (localPlus+incidentPlus)-(localMinus+incidentMinus) := by
      simp only [adjointAction,Matrix.mul_add,Matrix.add_mul]
      abel
    rw [hs,sub_eq_zero]
  rw [hleft,ht]
  constructor
  · intro h a b hab
    have he := h b a
    have hn : (b.val:ℂ)-(a.val:ℂ)≠0 := by
      intro hz
      exact hab ((Complex.ofReal_injective (sub_eq_zero.mp hz)).symm)
    exact (smul_eq_zero.mp he).resolve_left hn
  · intro h b a
    by_cases hab : a.val=b.val
    · rw [hab,sub_self,zero_smul]
    · change ((b.val:ℂ)-(a.val:ℂ)) •
        (hermitianSpectralProjector hPlus b.val*(U:Operator κ)*
          hermitianSpectralProjector hMinus a.val)=0
      rw [h a b hab,smul_zero]




end
end PartVMomentumSpectralApplication
