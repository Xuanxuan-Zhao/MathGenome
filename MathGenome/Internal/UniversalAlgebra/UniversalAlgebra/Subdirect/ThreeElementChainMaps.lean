import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Congruences.NonpermutableLattice
import MathGenome.Internal.UniversalAlgebra.UniversalAlgebra.Products

namespace UniversalAlgebra.ThreeElementChain

/-- The bottom–middle collapse at coordinate 0 and the middle–top collapse at coordinate 1. -/
def coordinates (i : Fin 2) :
    Hom (latticeAlgebra (Fin 3)) (latticeAlgebra (Fin 2)) :=
  if i = 0 then NonpermutableLattice.lowerCollapse else NonpermutableLattice.upperCollapse

/-- The homomorphism into the product induced by the two collapses. -/
def productMap :
    Hom (latticeAlgebra (Fin 3)) (Algebra.pi (fun _ : Fin 2 => latticeAlgebra (Fin 2))) :=
  Hom.piLift coordinates

end UniversalAlgebra.ThreeElementChain
