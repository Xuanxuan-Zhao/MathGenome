import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.MotFilteredTails

open CategoryTheory
universe u
namespace GeoVolumeTwo.MotFilteredLimits.Tails.Expected
open GeoVolumeTwo.Mot

def descent : Prop :=
  ∀ {κ : Cardinal.{u}} [Fact κ.IsRegular] (I : Type u) [SemilatticeSup I]
    [Nonempty I] [IsCardinalFiltered I κ] {K : SSet.{u+1}}
    (_ : HasCardinalLT K.N κ) (F : K ⟶ Spaces.{u}) (c : Vertex (cones F)),
    boundaryCondition (power I) F c → IsLimit F c

end GeoVolumeTwo.MotFilteredLimits.Tails.Expected
