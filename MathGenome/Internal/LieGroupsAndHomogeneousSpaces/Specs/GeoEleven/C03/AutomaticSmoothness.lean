import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Analysis.Normed.Module.FiniteDimension

open scoped ContDiff Manifold

namespace Specs.GeoEleven.AutomaticSmoothness

/-- Every continuous homomorphism of finite-dimensional real Lie groups is smooth. -/
def continuousHomomorphism_smoothType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Group K] [TopologicalSpace K] [T2Space K] [SecondCountableTopology K]
    [ChartedSpace F K] [IsManifold 𝓘(ℝ, F) ∞ K] [LieGroup 𝓘(ℝ, F) ∞ K],
    ∀ (f : G →* K), Continuous f → ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f

end Specs.GeoEleven.AutomaticSmoothness
