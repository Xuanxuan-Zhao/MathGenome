import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Capacity

noncomputable section
open MeasureTheory TopologicalSpace
namespace FourVolumes.AN05.Capacity

abbrev unitCurrent := @FourVolumes.AN05.unitCurrent
abbrev IsMongeAmpere := @FourVolumes.AN05.IsMongeAmpere
abbrev IsCapacityBall := @FourVolumes.AN05.IsCapacityBall
abbrev relativeCapacity := @FourVolumes.AN05.relativeCapacity

theorem unitCurrent_apply {n : ℕ} (Ω : Opens (Cn n)) (φ : TestForm Ω) :
    unitCurrent Ω φ = ∫ z, (topEvaluation φ) z ∂lebesgueVolume n := by
  let h : LocallyIntegrableOn (fun _ => (1 : ℂ)) Ω (lebesgueVolume n) := by
    unfold lebesgueVolume
    exact locallyIntegrableOn_const _
  let D := regularDistribution Ω (fun _ => (1 : ℂ)) h
  calc
    _ = D (topEvaluation φ) := by
      unfold unitCurrent FourVolumes.AN05.unitCurrent topEvaluation evalForm
      simp only [sum_apply, map_sum]
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro J _
      split <;> simp [D]
    _ = _ := by
      unfold D regularDistribution
      rw [TestFunction.integralAgainstBilinCLM_eq_integral h]
      simp

end FourVolumes.AN05.Capacity
