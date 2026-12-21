import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieIII
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.LieIIIExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D02.MarkedUniqueness

namespace GeoEleven.D02

/-- A finite-dimensional real Lie algebra has a connected, simply connected
marked integration, and any two such integrations have a unique marked isomorphism. -/
theorem lieIII : Specs.GeoEleven.D02.LieIII.lieIIIType :=
  ⟨exists_simplyConnectedIntegration, MarkedUniqueness.existsUnique_markedGroupIso⟩

end GeoEleven.D02
