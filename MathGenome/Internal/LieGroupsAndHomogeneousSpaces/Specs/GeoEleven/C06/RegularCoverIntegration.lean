import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.DensityChange
import Mathlib.Analysis.Complex.Basic

open Set MeasureTheory Module
open scoped ContDiff Manifold

namespace Specs.GeoEleven.RegularCoverIntegration

open DensityDefs DensityMeasure

/-- For a smooth map of equal-dimensional compact manifolds, the pushforward of the
Jacobian weight counts the sheets over the regular values. The fiber is counted
as a subtype, so distinct preimages are counted even when they have the same
coordinate in one factor of a product domain. -/
def regularCoverIntegrationType : Prop :=
  ∀ {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [CompactSpace N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    (h : finrank ℝ E = finrank ℝ F) (q : M → N)
    (d : DensityFieldValue (M := M) 𝓘(ℝ, E)) (u : DensityFieldValue (M := N) 𝓘(ℝ, F))
    (μ : Measure M) (ν : Measure N) (m : ℕ),
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ q →
    SmoothFieldValue 𝓘(ℝ, E) d → SmoothFieldValue 𝓘(ℝ, F) u →
    PositiveFieldValue 𝓘(ℝ, E) d → PositiveFieldValue 𝓘(ℝ, F) u →
    IsDensityMeasure d μ → IsDensityMeasure u ν → 0 < m →
    let critical := q '' {x | ¬ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) q x).IsInvertible}
    (∀ y ∉ critical, Nonempty (↥(q ⁻¹' {y}) ≃ Fin m)) →
    (∀ x, q x ∈ critical → ¬ (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) q x).IsInvertible) →
    ν critical = 0 →
    ∀ f : N → ℂ, Continuous f →
      (∫ x, f (q x) * (absJacobianValue 𝓘(ℝ, E) 𝓘(ℝ, F) h q d u x : ℂ) ∂μ) =
        (m : ℂ) * ∫ y, f y ∂ν

end Specs.GeoEleven.RegularCoverIntegration
