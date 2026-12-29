import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GSurfacePolar
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GOrthogonalSlices

open MeasureTheory Metric Set Module
open scoped ENNReal InnerProductSpace
namespace A056.Geometry.GSphereSlicesSpec

-- The equatorial surface measure includes the area factor in the slice law.
def slices : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (n : ℕ), finrank ℝ X = n → 2 ≤ n →
    ∀ (u : X), ‖u‖ = 1 → ∀ (f : X → ℝ≥0∞), Measurable f →
    (∫⁻ v, f v.val ∂(volume : Measure X).toSphere) =
      ∫⁻ ξ, ∫⁻ t in Ioo (-1 : ℝ) 1,
        ENNReal.ofReal ((1 - t^2) ^ (((n : ℝ) - 3) / 2)) *
          f (t • u + Real.sqrt (1 - t^2) • (ξ.val : X))
        ∂volume ∂(volume : Measure ↥(ℝ ∙ u)ᗮ).toSphere

-- Here d = n - 1 is the dimension of the ambient space of the equator.
def moment : Prop :=
  ∀ {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    (d : ℕ), finrank ℝ X = d → 1 ≤ d →
    ∀ (u : X), ‖u‖ = 1 → ∀ k : ℕ,
    (∫ v, ⟪u, v.val⟫_ℝ ^ (2*k) ∂(volume : Measure X).toSphere) /
      (volume : Measure X).toSphere.real univ =
      ∏ j ∈ Finset.range k, (2*(j : ℝ)+1) / (d + 2*(j : ℝ))

end A056.Geometry.GSphereSlicesSpec
