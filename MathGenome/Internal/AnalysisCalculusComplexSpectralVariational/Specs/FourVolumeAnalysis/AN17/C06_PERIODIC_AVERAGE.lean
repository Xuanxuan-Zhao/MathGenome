import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Filter
open scoped Topology

namespace FourVolumeAnalysis.AN17.Specs

/-- Periodic averaging for every bounded interval, with arbitrary endpoint conventions. -/
def periodicAverage : Prop :=
  ∀ (b : ℝ → ℝ) (M : ℝ), AEStronglyMeasurable b volume →
    (∀ᵐ x ∂volume, |b x| ≤ M) → Function.Periodic b 1 →
    ∀ (I : Set ℝ), OrdConnected I → BddBelow I → BddAbove I →
    ∀ (g : ℝ → ℝ), IntegrableOn g I →
      Tendsto (fun ε : ℝ => ∫ x in I, b (x / ε) * g x) (𝓝[>] 0)
        (𝓝 ((∫ y in (0 : ℝ)..1, b y) * ∫ x in I, g x))

end FourVolumeAnalysis.AN17.Specs
