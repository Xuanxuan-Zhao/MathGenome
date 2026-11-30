import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Congruences.NonpermutableLattice
import MathGenome.Internal.UniversalAlgebra.Specs.UniversalAlgebra.Products

namespace UniversalAlgebra.ThreeElementChainSpec

open MajoritySpec NonpermutableLatticeSpec ProductSpec

private abbrev factors (_ : Fin 2) := latticeAlgebraValue (Fin 2)

def CoordinatesType := Fin 2 → CollapseHom

def coordinatesValue : CoordinatesType :=
  fun i => if i = 0 then lowerCollapseValue else upperCollapseValue

def ProductMapType := Hom (latticeAlgebraValue (Fin 3)) (algebraValue factors)

def productMapValue : ProductMapType := liftValue coordinatesValue

end UniversalAlgebra.ThreeElementChainSpec
