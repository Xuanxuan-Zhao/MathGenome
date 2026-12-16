import MathGenome.Internal.ShiftLimits.Specs.ShiftLimits.Ranked.Lists
import Mathlib.MeasureTheory.Measure.WithDensity

open MeasureTheory
open scoped ENNReal BigOperators

namespace ShiftLimits.StickIntensitySpec

/-- The intensity of ordered distinct pieces above the cutoff. The upper bound
one on each piece follows from positivity and the strict simplex inequality. -/
noncomputable def simplexIntensity (δ : ℝ) (s : ℕ) : Measure (Fin s → ℝ) := by
  classical
  exact volume.withDensity fun x =>
    if (∀ i, δ < x i) ∧ (∑ i, x i) < 1 then
      ∏ i, (ENNReal.ofReal (x i))⁻¹
    else 0

abbrev simplexIntensityType := type_of% @simplexIntensity

/-- The mean factorial counting measure of the ranked uniform stick lengths. -/
def stickIntensityStatement : Prop :=
  ∀ (δ : ℝ) (s : ℕ), 0 < δ → δ < 1 → 0 < s →
    ∀ A : Set (Fin s → ℝ), MeasurableSet A →
      (∫⁻ a, ListsSpec.lengthTupleMeasure δ s a A
        ∂(ListsSpec.poissonDirichletOne : Measure ListsSpec.LengthSequence)) =
        simplexIntensity δ s A

end ShiftLimits.StickIntensitySpec
