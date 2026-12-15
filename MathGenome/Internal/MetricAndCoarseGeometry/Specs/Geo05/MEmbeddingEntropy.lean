import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropy
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Topology.MetricSpace.Isometry

/-! Transport of the density, singular part, and power entropy into a common compact space. -/

open MeasureTheory

namespace Specs.Geo05

universe u v

def entropyDensity_map : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {i : X → Z}, Isometry i → ∀ (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m],
    (fun x ↦ entropyDensity (μ.map i) (m.map i) (i x)) =ᵐ[m] entropyDensity μ m

def entropySingularPart_map : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {i : X → Z}, Isometry i → ∀ (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m],
    entropySingularPart (μ.map i) (m.map i) = (entropySingularPart μ m).map i

def powerEntropy_map : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {i : X → Z}, Isometry i → ∀ (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (p : ℝ), 0 < p → p < 1 →
    powerEntropy p (μ.map i) (m.map i) = powerEntropy p μ m

def entropyDensity_map_of_absolutelyContinuous : Prop :=
  ∀ {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {i : X → Z}, Isometry i → ∀ (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m], μ ≪ m →
    (fun x ↦ entropyDensity (μ.map i) (m.map i) (i x)) =ᵐ[μ] entropyDensity μ m

end Specs.Geo05
