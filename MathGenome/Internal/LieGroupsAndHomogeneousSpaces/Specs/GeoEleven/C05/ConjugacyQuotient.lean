import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.MaximalToriConjugate
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.WeylDefs

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ConjugacyQuotient

open TorusDefs WeylDefs

/-- Every conjugacy class meets the given maximal torus. -/
def conjugateIntoMaximalTorusType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G), IsMaximalTorusValue T →
    ∀ x : G, ∃ t : T, IsConj x (t : G)

/-- On the maximal torus, ambient conjugacy is precisely Weyl conjugacy. -/
def isConj_iff_weylOrbitType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} (hT : IsMaximalTorusValue T) (s t : T),
    IsConj (s : G) (t : G) ↔ ∃ w : WeylGroupValue T, weylTorusActionValue hT.1 w s = t

/-- The homeomorphism between the orbit spaces is induced by the torus inclusion. -/
def conjugacyQuotient_homeomorphType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    {T : Subgroup G} (hT : IsMaximalTorusValue T),
    ∃ e : WeylOrbitQuotientValue hT.1 ≃ₜ ConjugacyQuotientValue G,
      ∀ t : T, e (weylOrbitProjectionValue hT.1 t) = conjugacyProjectionValue (t : G)

end Specs.GeoEleven.ConjugacyQuotient
