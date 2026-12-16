import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Questions.MaskData

namespace Specs.ShiftLimits.Questions.MaskIntegral

open MeasureTheory
open MaskData

/-- The survivor count is measurable in both the positive parameter and the sample.
The total extension used in `count` is also measurable. -/
def countMeasurable : Prop :=
  Measurable (fun z : ℝ × Sample => count z.1 z.2)

def expectationMeasurable : Prop :=
  Measurable expectation

def expectationBound : Prop :=
  ∀ t : ℝ, 0 < t → expectation t ≤ min 2 (1 / t)

/-- Absolute convergence of the integral defining the mask constant. -/
def integrableMask : Prop :=
  IntegrableOn (fun t : ℝ => t ^ (-(1 / 2 : ℝ)) * expectation t) (Set.Ioi 0)

/-- The constant equals a finite integral of the normalized nonnegative density. -/
def constantFinite : Prop :=
  0 ≤ c ∧
    (∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((2 * Real.log 2)⁻¹ * (t ^ (-(1 / 2 : ℝ)) * expectation t))) < ⊤ ∧
    c = (∫⁻ t in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((2 * Real.log 2)⁻¹ * (t ^ (-(1 / 2 : ℝ)) * expectation t))).toReal

end Specs.ShiftLimits.Questions.MaskIntegral
