import MathGenome.Internal.ComplexShiftLimits.Specs.ComplexShiftLimits.PartitionLaw
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.StickIntensity
import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.StickLaw

open MeasureTheory
open scoped ENNReal

namespace ComplexShiftLimits.FactorialIntensitySpec

open ShiftLimits.ListsSpec (LengthSequence)
open ShiftLimits.StickIntensitySpec (simplexIntensity)
open ShiftLimits.StickLawSpec (tupleSum)

/-- The full factorial moment formula. At cutoff zero the intensity is Lebesgue
measure with density `∏ i, (x i)⁻¹` on the positive open simplex. -/
def factorialIntensityStatement : Prop :=
  ∀ (k : ℕ), 0 < k → ∀ (F : (Fin k → ℝ) → ℝ≥0∞), Measurable F →
    (∫⁻ a, tupleSum k (fun i => a i) F
      ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence)) =
    ∫⁻ x, F x ∂simplexIntensity 0 k

/-- A fixed real endpoint almost surely occurs at no index of the partition. -/
def avoidsEndpointStatement : Prop :=
  ∀ t : ℝ, ∀ᵐ a ∂(NoiseSpec.poissonDirichletOne : Measure LengthSequence), ∀ i, a i ≠ t

end ComplexShiftLimits.FactorialIntensitySpec
