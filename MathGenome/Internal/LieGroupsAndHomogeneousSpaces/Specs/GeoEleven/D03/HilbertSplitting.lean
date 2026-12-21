import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C01.LieGroups
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.ComplexActions

namespace Specs.GeoEleven.D03.HilbertSplitting

open AN06.Groups

universe e g v

/-- Every strongly continuous unitary representation of a compact real Lie group
on a complex Hilbert space is an internal orthogonal sum of finite-dimensional
irreducible subrepresentations. -/
def hilbertSplitting : Prop :=
  ∀ {E : Type e} {G : Type g} {V : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace E G] [CompactSpace G]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V],
    Specs.GeoEleven.LieGroups.RealLieGroupValue E G →
    ∀ ρ : UnitaryRepresentation G V, Nonempty (ComplexActions.HilbertDecomposition ρ)

end Specs.GeoEleven.D03.HilbertSplitting
