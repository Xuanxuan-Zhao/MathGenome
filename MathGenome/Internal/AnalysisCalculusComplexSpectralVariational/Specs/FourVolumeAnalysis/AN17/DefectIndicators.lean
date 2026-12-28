import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory ContDiff

namespace Specs.FourVolumeAnalysis.AN17

def defectIndicators : Prop :=
  ∀ {d : ℕ} (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    (∃ K, IsCompact K ∧ μ Kᶜ = 0 ∧ ν Kᶜ = 0) →
    ∀ {q S : ℝ}, 2 < q → 0 < S →
    (∀ φ : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      S * (∫ x, |φ x| ^ q ∂ν) ^ (2 / q) ≤ ∫ x, |φ x| ^ 2 ∂μ) →
    ∀ F, MeasurableSet F → ν.real F ≤ S ^ (-(q / 2)) * μ.real F ^ (q / 2)

end Specs.FourVolumeAnalysis.AN17
