import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.MRadon
import Mathlib.Topology.MetricSpace.Isometry

/-! Power entropy is preserved when compact metric spaces are embedded in a common space. -/

open MeasureTheory

namespace Geo05

universe u v

/-- The density of the pushed measures pulls back to the original density almost everywhere
for the reference measure, including when the original measure has a singular part. -/
theorem entropyDensity_map {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {i : X → Z} (hi : Isometry i) (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] :
    (fun x ↦ entropyDensity (μ.map i) (m.map i) (i x)) =ᵐ[m] entropyDensity μ m := by
  have he : MeasurableEmbedding i := hi.isClosedEmbedding.measurableEmbedding
  filter_upwards [he.rnDeriv_map μ m] with x hx
  exact congrArg ENNReal.toReal hx

/-- The singular part of the pushed measures is the pushforward of the singular part. -/
theorem entropySingularPart_map {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {i : X → Z} (hi : Isometry i) (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] :
    entropySingularPart (μ.map i) (m.map i) = (entropySingularPart μ m).map i :=
  hi.isClosedEmbedding.measurableEmbedding.singularPart_map μ m

/-- Computing the power entropy of probabilities in the ambient space gives its intrinsic value. -/
theorem powerEntropy_map {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {i : X → Z} (hi : Isometry i) (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (p : ℝ) (_hp : 0 < p) (_hp₁ : p < 1) :
    powerEntropy p (μ.map i) (m.map i) = powerEntropy p μ m := by
  change (∫ z, entropyDensity (μ.map i) (m.map i) z ^ p ∂(m.map i)) =
    ∫ x, entropyDensity μ m x ^ p ∂m
  rw [hi.isClosedEmbedding.measurableEmbedding.integral_map]
  apply integral_congr_ae
  filter_upwards [entropyDensity_map hi μ m] with x hx
  exact congrArg (fun r : ℝ ↦ r ^ p) hx

/-- Absolute continuity transfers the density pullback identity to the transported measure
on the original space. -/
theorem entropyDensity_map_of_absolutelyContinuous {X : Type u} {Z : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [CompactSpace Z]
    {i : X → Z} (hi : Isometry i) (μ m : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure m] (hμm : μ ≪ m) :
    (fun x ↦ entropyDensity (μ.map i) (m.map i) (i x)) =ᵐ[μ] entropyDensity μ m :=
  hμm.ae_le (entropyDensity_map hi μ m)

end Geo05
