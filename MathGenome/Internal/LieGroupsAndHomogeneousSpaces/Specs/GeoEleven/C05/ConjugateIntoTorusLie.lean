import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C05.TorusLieCentralizer

open scoped ContDiff Manifold

namespace Specs.GeoEleven.ConjugateIntoTorusLie

/-- Every element of the Lie algebra of a compact connected Lie group is
adjoint-conjugate into the embedded Lie algebra of any maximal torus. -/
def conjugateIntoTorusLieType : Prop :=
  ∀ {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Group G] [TopologicalSpace G] [T2Space G]
    [SecondCountableTopology G] [ChartedSpace E G]
    [IsManifold 𝓘(ℝ, E) ∞ G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [CompactSpace G] [ConnectedSpace G]
    (T : Subgroup G), TorusDefs.IsMaximalTorusValue T →
    ∀ X : GroupLieAlgebra 𝓘(ℝ, E) G,
      ∃ g : G, (show GroupLieAlgebra 𝓘(ℝ, E) G from Adjoint.adjointLinearValue (E := E) g X)
        ∈ ClosedDirections.directionsValue T

end Specs.GeoEleven.ConjugateIntoTorusLie
