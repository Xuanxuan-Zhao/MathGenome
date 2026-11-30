import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.ThreeElementChainMaps
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Subdirect.Coordinates

namespace UniversalAlgebra.ThreeElementChainSpec

open MajoritySpec
open HomomorphismImageSpec HomomorphismSpec SubdirectCoordinatesSpec

def ProductMapValues : Prop :=
  productMapValue.toFun 0 = ![0, 0] ∧
    productMapValue.toFun 1 = ![0, 1] ∧
    productMapValue.toFun 2 = ![1, 1]

def ProductMapSubdirect : Prop := isSubdirectEmbeddingValue productMapValue

/-- The range is the indicated three-point subdirect subalgebra, and the map
onto it induced by the two collapses is an isomorphism. -/
def ImageRepresentation : Prop :=
  Set.range productMapValue.toFun = {![0, 0], ![0, 1], ![1, 1]} ∧
    isSubdirectProductValue (rangeSubalgebraValue productMapValue) ∧
    ∃ e : AlgIso (latticeAlgebraValue (Fin 3)) (rangeAlgebraValue productMapValue),
      isoHomValue e = toRangeValue productMapValue

end UniversalAlgebra.ThreeElementChainSpec
