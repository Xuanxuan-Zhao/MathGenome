import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.CubeForms
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Lengths
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory

namespace LocalUniformity.LocalGowersSpec

/-- Corollary 14.1 for either Liouville or Möbius, uniformly over all
divergent real lengths with `H ≤ X`. -/
def meanLocalGowersStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ (f : ArithmeticSequence), (f = liouville ∨ f = moebius) →
    Lengths.UniformVanishes 0 (fun X H =>
      (∫ x in Set.Icc X (2 * X), CubeSpec.intervalGowers j ⟨x, H⟩ (zeroExtend f)
        ∂volume) / X)

/-- The periodic-weight part of Corollary 14.1 with an arbitrary fixed
bounded periodic multiplier. -/
def periodicMeanLocalGowersStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ (f : ArithmeticSequence), (f = liouville ∨ f = moebius) →
    ∀ (w : ArithmeticSequence), BoundedPeriodic w →
      Lengths.UniformVanishes 0 (fun X H =>
        (∫ x in Set.Icc X (2 * X), CubeSpec.intervalGowers j ⟨x, H⟩
          (zeroExtend (fun n => f n * w n)) ∂volume) / X)

end LocalUniformity.LocalGowersSpec
