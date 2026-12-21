import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityMeasure

open MeasureTheory
open scoped Manifold ContDiff

namespace Specs.GeoEleven.CriticalValuesNull

/-- For a smooth map between manifolds of equal dimension, the image of the
points with noninjective differential is null for a target density measure. -/
def criticalValues_nullType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N] [MeasurableSpace N] [BorelSpace N]
    (_hdim : Module.finrank ℝ E = Module.finrank ℝ F)
    (f : M → N) (_hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f)
    (d : DensityDefs.DensityFieldValue (M := N) 𝓘(ℝ, F)) (μ : Measure N),
    DensityMeasure.IsDensityMeasure d μ →
      μ (f '' {x | ¬ Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x)}) = 0

end Specs.GeoEleven.CriticalValuesNull
