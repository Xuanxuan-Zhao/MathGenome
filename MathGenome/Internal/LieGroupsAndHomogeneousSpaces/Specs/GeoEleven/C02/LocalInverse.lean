import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import Mathlib.Geometry.Manifold.LocalDiffeomorph

open Set TopologicalSpace
open scoped ContDiff Manifold

namespace Specs.GeoEleven.LocalInverse

/-- A smooth map with a bijective differential gives a local diffeomorphism on open
neighborhoods, and the differential of its local inverse is the inverse linear map. -/
def localInverseType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N} {x : M}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    Function.Bijective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) →
    ∃ h : IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f x,
      mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) h.localInverse (f x) =
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x).inverse

/-- An injective smooth local diffeomorphism is a diffeomorphism onto its open range,
with the charted structure induced by the open inclusion. -/
def injectiveLocalDiffeomorphType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N}, IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f → Function.Injective f →
    ∃ hOpen : IsOpen (range f),
      ∃ e : Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, F) M (↥(⟨range f, hOpen⟩ : Opens N)) ∞,
        ∀ x, (e x : N) = f x

end Specs.GeoEleven.LocalInverse
