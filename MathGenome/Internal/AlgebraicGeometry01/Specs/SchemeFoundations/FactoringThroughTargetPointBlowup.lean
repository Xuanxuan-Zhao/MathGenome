import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.BlowingUpRegularSurfacePoints
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.FactoringThroughTargetPointBlowup

open BlowingUpRegularSurfacePoints (pointIdeal)
open BlowupOfIdeal (blowup)
open RegularSurfaceBirationalIsomorphismLocus (isomorphismLocusValue regularSurface)

/-- A proper birational morphism of integral regular Noetherian surfaces factors through
the blowup of any point outside its isomorphism locus. -/
def FactorsThroughPointBlowup : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))],
    regularSurface X → regularSurface Y → ∀ y : Y, y ∉ isomorphismLocusValue f →
      ∃ g : X ⟶ (blowup Y (pointIdeal Y y)).left,
        g ≫ (blowup Y (pointIdeal Y y)).hom = f

end Specs.SchemeFoundations.FactoringThroughTargetPointBlowup
