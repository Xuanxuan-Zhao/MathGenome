import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestWeights
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.CompactHighestBijection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.HighestDescent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.GeoEleven.D03.WeightParity

namespace GeoEleven.D03.HighestWeights

/-- Highest-character classification, descent through a connected cover, and
the parity criterion for the spin cover of `SO(3)`. -/
theorem highestWeights.{uE, uG, uF, uL, uA, uB, uV, uW} :
    Specs.GeoEleven.D03.HighestWeights.highestWeightsType.{uE, uG, uF, uL, uA, uB, uV, uW} :=
  ⟨CompactHighestBijection.compactHighestBijection,
    HighestDescent.highestCharacterDescent,
    WeightParity.weightParity⟩

end GeoEleven.D03.HighestWeights
