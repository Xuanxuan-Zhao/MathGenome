import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.PrincipalizingRegularSurfaceIdeals
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.RegularSurfaceBirationalIsomorphismLocus

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps

open PrincipalizingRegularSurfaceIdeals (PointBlowupSequence)
open RegularSurfaceBirationalIsomorphismLocus (regularSurface)

/-- A proper birational morphism of integral regular Noetherian surfaces is a
finite sequence of closed-point blowups, up to an isomorphism over the target.
The sequence may have length zero. -/
def FactorsAsPointBlowups : Prop :=
  ∀ {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X] [IsNoetherian Y]
    (f : X ⟶ Y) [IsProper f] [IsDominant f] [IsIso (f.stalkMap (genericPoint X))],
    regularSurface X → regularSurface Y →
    ∃ (Z : Scheme.{u}) (b : Z ⟶ Y) (n : ℕ) (e : X ≅ Z),
      PointBlowupSequence Y Set.univ Z b n ∧ e.hom ≫ b = f

end Specs.SchemeFoundations.FactorizationOfProperBirationalSurfaceMaps
