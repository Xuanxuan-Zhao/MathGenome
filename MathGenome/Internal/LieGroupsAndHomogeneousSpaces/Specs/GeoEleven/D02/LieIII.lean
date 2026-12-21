import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.LieIIIExistence
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D02.MarkedUniqueness

namespace Specs.GeoEleven.D02.LieIII

/-- Lie's third theorem. Every finite-dimensional real Lie algebra has a connected,
simply connected marked integration. Any two such integrations have a unique
smooth group isomorphism whose identity differential intertwines their markings. -/
def lieIIIType.{e, g, f, h, a} : Prop :=
  LieIIIExistence.exists_simplyConnectedIntegrationType.{a} ∧
    Specs.GeoEleven.MarkedUniqueness.existsUnique_markedGroupIsoType.{e, g, f, h, a}

end Specs.GeoEleven.D02.LieIII
