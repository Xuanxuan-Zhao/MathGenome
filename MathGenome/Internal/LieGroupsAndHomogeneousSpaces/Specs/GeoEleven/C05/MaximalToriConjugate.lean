import Mathlib.Geometry.Manifold.Algebra.LieGroup
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.MaximalToriConjugate

/-- Any two maximal tori of a compact connected real Lie group are conjugate. -/
def maximalToriConjugateType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T₁ T₂ : Subgroup G), TorusDefs.IsMaximalTorusValue T₁ →
      TorusDefs.IsMaximalTorusValue T₂ →
      ∃ g : G, T₁.map (MulAut.conj g).toMonoidHom = T₂

end Specs.GeoEleven.MaximalToriConjugate
