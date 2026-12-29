import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Geometry.GLogConcaveMarginals

open MeasureTheory
noncomputable section
namespace A056.Geometry

def LogConcaveEqualitySpec : Prop :=
  ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    (f g h : V → ℝ) (l : ℝ), LogDensity f → LogDensity g → LogDensity h →
    0 < l → l < 1 →
    (∀ x y, f x ^ (1 - l) * g y ^ l ≤ h ((1 - l) • x + l • y)) →
    (∫ x, h x) = (∫ x, f x) ^ (1 - l) * (∫ x, g x) ^ l →
    {y | 0 < g y} = (fun x => x + (densityMean g - densityMean f)) '' {x | 0 < f x}

end A056.Geometry
