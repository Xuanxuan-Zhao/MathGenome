import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C02.LocalInverse

open Set Filter
open scoped ContDiff Manifold Topology

namespace GeoEleven

/-- Euclidean coordinate blocks for the range and the unused directions. -/
abbrev RankCoordinates (r s : ℕ) :=
  EuclideanSpace ℝ (Fin r) × EuclideanSpace ℝ (Fin s)

section

variable {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace N] [ChartedSpace F N]

/-- Centered smooth coordinates on open neighborhoods, with the map
`(u,v) ↦ (u,0)` throughout the source neighborhood. -/
def RankNormalFormAt (f : M → N) (x : M) (r : ℕ) : Prop :=
  r ≤ min (Module.finrank ℝ E) (Module.finrank ℝ F) ∧
  ∃ (a : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, RankCoordinates r (Module.finrank ℝ E - r)) M
      (RankCoordinates r (Module.finrank ℝ E - r)) ∞)
    (b : PartialDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, RankCoordinates r (Module.finrank ℝ F - r)) N
      (RankCoordinates r (Module.finrank ℝ F - r)) ∞),
    x ∈ a.source ∧ a x = 0 ∧ f x ∈ b.source ∧ b (f x) = 0 ∧
    MapsTo f a.source b.source ∧ ∀ y ∈ a.source, b (f y) = ((a y).1, 0)

end
end GeoEleven

namespace Specs.GeoEleven.RankForms

open _root_.GeoEleven

def constantRankNormalFormType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N} {x : M} {r : ℕ}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    (∀ᶠ y in 𝓝 x, Module.finrank ℝ
      (LinearMap.range (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f y).toLinearMap) = r) →
    RankNormalFormAt (E := E) (F := F) f x r

/-- In the injective case the unused source block has dimension zero. -/
def immersionNormalFormType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N} {x : M}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) →
    RankNormalFormAt (E := E) (F := F) f x (Module.finrank ℝ E)

/-- In the surjective case the unused target block has dimension zero. -/
def submersionNormalFormType : Prop :=
  ∀ {E F M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [ChartedSpace E M]
  [TopologicalSpace N] [T2Space N] [SecondCountableTopology N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, F) ∞ N]
  {f : M → N} {x : M}, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ f →
    Function.Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x) →
    RankNormalFormAt (E := E) (F := F) f x (Module.finrank ℝ F)

end Specs.GeoEleven.RankForms
