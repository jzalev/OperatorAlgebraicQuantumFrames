module
public import PartV6RelativeMotionReconstruction
public import PartVRegionalResponse
@[expose] public section

/-! V.6(iii)(b): combine the already proved numerator and conditional-weight
identities. Incoming and receiving event selections remain different. -/
namespace PartV6SnapshotComparison
open BoundaryV2 PartV6RelativeMotionReconstruction
open scoped Matrix ComplexOrder
noncomputable section
set_option autoImplicit false

variable {i : Type*} [Fintype i] [DecidableEq i]

theorem normalized_three_term_identity
    (rho U Pminus Pplus Ominus Oplus : Operator i)
    (hU : IsMatrixUnitary U)
    (hm : selectedWeight rho Pminus ≠ 0)
    (hp : selectedWeight (adjointAction U rho) Pplus ≠ 0) :
    let wminus := selectedWeight rho Pminus
    let wplus := selectedWeight (adjointAction U rho) Pplus
    let old := selectedValue rho Pminus Ominus / wminus
    let new := selectedValue (adjointAction U rho) Pplus Oplus / wplus
    let P := adjointAction Uᴴ Pplus
    let deltaO := adjointAction Uᴴ Oplus - Ominus
    wplus * (new - old) =
      (rho * (P * deltaO * P)).trace +
      (rho * (P * Ominus * P - Pminus * Ominus * Pminus)).trace -
      (wplus - wminus) * old := by
  dsimp only
  have h := conditioned_change rho U Pminus Pplus Ominus Oplus hm hp
  dsimp only at h
  rw [full_event_numerator rho U Pminus Pplus Ominus Oplus hU] at h
  exact h

omit [DecidableEq i] in
theorem selectedValue_real (rho P O : Operator i)
    (hr : rho.IsHermitian) (hp : P.IsHermitian) (ho : O.IsHermitian) :
    star (selectedValue rho P O) = selectedValue rho P O := by
  rw [selectedValue_pull]
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul,hr.eq,hp.eq,ho.eq]
  simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (P*O*P) rho

omit [DecidableEq i] in
theorem selectedWeight_real (rho P : Operator i)
    (hr : rho.IsHermitian) (hp : P.IsHermitian) :
    star (selectedWeight rho P) = selectedWeight rho P := by
  rw [selectedWeight_pull]
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul,hr.eq,hp.eq]
  exact Matrix.trace_mul_comm (P*P) rho

omit [DecidableEq i] in
theorem conditionalValue_real (rho P O : Operator i)
    (hr : rho.IsHermitian) (hp : P.IsHermitian) (ho : O.IsHermitian) :
    star (selectedValue rho P O / selectedWeight rho P) =
      selectedValue rho P O / selectedWeight rho P := by
  rw [star_div₀,selectedValue_real rho P O hr hp ho,selectedWeight_real rho P hr hp]

omit [DecidableEq i] in
theorem conditionalValue_im_zero (rho P O : Operator i)
    (hr : rho.IsHermitian) (hp : P.IsHermitian) (ho : O.IsHermitian) :
    (selectedValue rho P O / selectedWeight rho P).im=0 := by
  have h := congrArg Complex.im (conditionalValue_real rho P O hr hp ho)
  change -(selectedValue rho P O / selectedWeight rho P).im=
    (selectedValue rho P O / selectedWeight rho P).im at h
  linarith

local instance sourceCopyEq (m : ℕ) :
    DecidableEq (PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m) :=
  PartVOccurrenceProducts.copiesDecidableEq _ m

theorem generated_three_term_identity (W : WindowUnitaryFamily) (k L m : ℕ)
    (j : Word k) (mu : Fin 4)
    (Pm Pp Om Op : Operator (Word L × PartVOccurrenceProducts.Copies PartVOccurrenceProducts.Source m))
    (hm : selectedWeight (PartVRegionalResponse.incomingSource W k j L m mu) Pm≠0)
    (hp : selectedWeight (adjointAction (PartVRegionalResponse.childComparison W k j L m mu).val
      (PartVRegionalResponse.incomingSource W k j L m mu)) Pp≠0) :
    let rho := PartVRegionalResponse.incomingSource W k j L m mu
    let U := (PartVRegionalResponse.childComparison W k j L m mu).val
    let wm := selectedWeight rho Pm
    let wp := selectedWeight (adjointAction U rho) Pp
    let old := selectedValue rho Pm Om/wm
    let new := selectedValue (adjointAction U rho) Pp Op/wp
    let P := adjointAction Uᴴ Pp
    let deltaO := adjointAction Uᴴ Op-Om
    wp*(new-old)=(rho*(P*deltaO*P)).trace+
      (rho*(P*Om*P-Pm*Om*Pm)).trace-(wp-wm)*old :=
  normalized_three_term_identity _ _ _ _ _ _
    (Unitary.mem_iff.mp (PartVRegionalResponse.childComparison W k j L m mu).property) hm hp

end
end PartV6SnapshotComparison
