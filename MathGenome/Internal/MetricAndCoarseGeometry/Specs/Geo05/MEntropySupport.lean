import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MRadon

open MeasureTheory

namespace Specs.Geo05

universe u

/-- The entropy bound for a probability carried by a measurable set. In particular,
it applies to Borel probabilities and Borel sets in a compact metric space. -/
def powerEntropy_le_measureReal_rpow_of_carried : Prop :=
  ∀ {X : Type u} [MeasurableSpace X] (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (A : Set X),
    MeasurableSet A → μ Aᶜ = 0 → ∀ N' : ℝ, 1 < N' →
      powerEntropy (1 - 1 / N') μ m ≤ (m.real A) ^ (1 / N')

end Specs.Geo05
