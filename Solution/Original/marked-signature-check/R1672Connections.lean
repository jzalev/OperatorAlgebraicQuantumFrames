module
public import ClosedBimoduleRecord
public import ChallengeIV.SpectralResolution
@[expose] public section

/-!
This calculation retains the maps between the joint spectral spaces, not merely
the generated bimodule or its dimension. This file checks exact recovery
from those maps. A and B are arbitrary Hermitian window operators here;
the parent specialization changes only D to the actual defect of one V.
This does not claim a finite classification of the continuous represented data.
-/
namespace R1672Connections
open ChallengeIV BoundaryV2
open scoped Matrix BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000

def connection {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (D : EndM)
    (i i' : Finset.univ.image hA.eigenvalues)
    (n n' : Finset.univ.image hB.eigenvalues) : EndM :=
  cornerProjection (fullSpectralResolution hA) (fullSpectralResolution hB) i n *
    D * cornerProjection (fullSpectralResolution hA) (fullSpectralResolution hB) i' n'

theorem recover {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian) (D : EndM) :
    (∑ i, ∑ n, ∑ i', ∑ n', connection hA hB D i i' n n') = D := by
  simp only [connection,← Matrix.mul_sum,derived_joint_resolution,mul_one,
    ← Matrix.sum_mul,one_mul]

theorem faithful {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (D D' : EndM) :
    (∀ i i' n n', connection hA hB D i i' n n' =
      connection hA hB D' i i' n n') ↔ D=D' := by
  constructor
  · intro h
    rw [← recover hA hB D,← recover hA hB D']
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ =>
      Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun n' _ => h i i' n n'
  · rintro rfl
    intros
    rfl

theorem parent_recover {A B : M} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (V : U4) (μ ν : Fin 4) :
    (∑ i, ∑ n, ∑ i', ∑ n', connection hA hB (defect V μ ν) i i' n n') =
      defect V μ ν := recover hA hB _




end
end R1672Connections
