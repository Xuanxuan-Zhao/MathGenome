import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set

namespace FourVolumeAnalysis.AN17.Specs

def periodicIntervalError : Prop :=
  ∀ (b : ℝ → ℝ) (M : ℝ), AEStronglyMeasurable b volume →
    (∀ᵐ x ∂volume, |b x| ≤ M) → Function.Periodic b 1 →
    ∀ (a c ε : ℝ), a ≤ c → 0 < ε →
      |(∫ x in Ioc a c, b (x / ε)) - (c - a) * (∫ y in (0 : ℝ)..1, b y)| ≤
        4 * ε * M

/-- The real span consists of finite linear combinations of interval indicators. -/
def intervalStepsDense : Prop :=
  ∀ (I : Set ℝ), BddBelow I → BddAbove I →
    ∀ (g : ℝ → ℝ), IntegrableOn g I → ∀ δ : ℝ, 0 < δ →
      ∃ s ∈ Submodule.span ℝ {f : ℝ → ℝ | ∃ a c : ℝ, f = (Ioc a c).indicator (fun _ => (1 : ℝ))},
        IntegrableOn s I ∧ (∫ x in I, |g x - s x|) < δ

end FourVolumeAnalysis.AN17.Specs
