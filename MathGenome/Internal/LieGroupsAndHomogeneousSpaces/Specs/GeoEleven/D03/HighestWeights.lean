import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.CompactHighestBijection
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.HighestDescent
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D03.WeightParity

namespace Specs.GeoEleven.D03.HighestWeights

/-- D03.07. Highest characters classify the irreducibles of the compact group
by its dominant torus characters. On a connected cover the highest character
tests descent, with parity as the test for the explicit spin cover. -/
def highestWeightsType.{uE, uG, uF, uL, uA, uB, uV, uW} : Prop :=
  CompactHighestBijection.compactHighestBijectionType.{uE, uG} ∧
  HighestDescent.highestCharacterDescentType.{uE, uG, uF, uL, uA, uB, uV} ∧
  WeightParity.weightParityType.{uW}

end Specs.GeoEleven.D03.HighestWeights
