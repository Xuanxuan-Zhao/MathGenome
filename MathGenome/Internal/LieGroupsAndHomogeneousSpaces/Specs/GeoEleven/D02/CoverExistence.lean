import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.Manifolds
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.CoverDefinitions

namespace GeoElevenSpecs.D02.Expected

universe u v

/-- Every connected boundaryless smooth manifold has a based universal cover
at each chosen point. The topology on the total space is part of the witness. -/
def exists_basedUniversalCover : Prop :=
  ∀ (E : Type u) (M : Type v) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [ConnectedSpace M],
    Specs.GeoEleven.Manifolds.SmoothManifoldValue E M → ∀ b : M,
    ∃ (U : Type v) (_ : TopologicalSpace U) (p : U → M) (e : U),
      BasedUniversalCover p e b

end GeoElevenSpecs.D02.Expected
