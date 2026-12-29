import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.CurrentData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.ExteriorCalculus

noncomputable section
open TopologicalSpace MeasureTheory
namespace A056

namespace CurrentData
abbrev Current := @A056.Current
abbrev boundaryD := @A056.boundaryD
abbrev currentBoundary := @A056.currentBoundary
abbrev currentVanishesOn := @A056.currentVanishesOn
abbrev currentSupport := @A056.currentSupport
abbrev currentWeaklyConverges := @A056.currentWeaklyConverges
abbrev currentMassOn := @A056.currentMassOn
abbrev currentMass := @A056.currentMass
abbrev HasLocallyFiniteMass := @A056.HasLocallyFiniteMass
abbrev IsLocallyNormal := @A056.IsLocallyNormal
abbrev IsNormalCurrent := @A056.IsNormalCurrent
abbrev densityCurrent := @A056.densityCurrent
abbrev RepresentsCurrent := @A056.RepresentsCurrent
abbrev restrictRepresented := @A056.restrictRepresented
end CurrentData

theorem current_outside : CurrentDataSpec.current_outside := by
  intro N U m h
  let := testForm_outside (U := U) h
  refine ⟨fun S T => ContinuousLinearMap.ext fun α => ?_⟩
  rw [Subsingleton.elim α 0, map_zero, map_zero]

theorem currentBoundary_degreeZero : CurrentDataSpec.currentBoundary_degreeZero := by
  intro N U T
  let := current_outside (U := U) (m := 0-1) (Or.inl (by decide))
  exact Subsingleton.elim _ _

private theorem consecutiveD {N : ℕ} {U : Opens (E N)} {i j k : ℤ}
    (h : i+1 = j) (g : j+1 = k) (α : TestForm U i) :
    (Eq.mp (congrArg (fun r => TestForm U j →L[ℝ] TestForm U r) g) (formD U j))
      ((Eq.mp (congrArg (fun r => TestForm U i →L[ℝ] TestForm U r) h) (formD U i)) α) = 0 := by
  subst k
  subst j
  exact formD_square α

theorem currentBoundary_square : CurrentDataSpec.currentBoundary_square := by
  intro N U m T
  apply ContinuousLinearMap.ext
  intro α
  change T (boundaryD U m (boundaryD U (m-1) α)) = 0
  exact (congrArg T (consecutiveD (sub_add_cancel (m-1) 1) (sub_add_cancel m 1) α)).trans
    (map_zero T)

set_option maxHeartbeats 1000000 in
theorem densityCurrent_apply : CurrentDataSpec.densityCurrent_apply := by
  intro N m U μ τ h α
  unfold densityCurrent
  rw [TestFunction.integralAgainstBilinCLM_apply, if_pos h]
  rfl

theorem restrictRepresented_apply : CurrentDataSpec.restrictRepresented_apply := by
  intro N U m T μ τ h A hA α
  unfold restrictRepresented
  rw [densityCurrent_apply]

end A056
