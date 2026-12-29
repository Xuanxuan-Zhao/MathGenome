import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set
open scoped ENNReal

namespace JointExpansions.AN13

/-- Sharp Lebesgue pairing bound. Essential boundedness suffices, so changes
on null sets of either representative are allowed. -/
def KernelSharpness : Prop :=
  ∀ (a b : ℝ), a < b → ∀ (K : ℝ → ℝ) (p q : ℝ≥0∞), ENNReal.HolderConjugate p q →
    let μ := volume.restrict (Icc a b)
    MemLp K ∞ μ →
    IsLeast {C : ℝ | ∀ g : ℝ → ℝ, MemLp g p μ →
      |∫ t, K t * g t ∂μ| ≤ C * lpNorm g p μ} (lpNorm K q μ)

end JointExpansions.AN13
