import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LocalInverse

open scoped ContDiff Manifold

namespace Specs.GeoEleven.SurjectiveImmersion

open _root_.GeoEleven

/-- A surjective smooth immersion onto a nonempty manifold has equal source and
target dimensions and is a local diffeomorphism. -/
def surjectiveImmersionType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N] [Nonempty N]
  {f : M → N}, SmoothImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) f → Function.Surjective f →
    Module.finrank ℝ E = Module.finrank ℝ F ∧ IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f

/-- A bijective smooth immersion is a diffeomorphism with the same underlying map. -/
def bijectiveImmersionType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}, SmoothImmersion 𝓘(ℝ, E) 𝓘(ℝ, F) f → Function.Bijective f →
    ∃ e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M N ∞, ∀ x, e x = f x

end Specs.GeoEleven.SurjectiveImmersion
