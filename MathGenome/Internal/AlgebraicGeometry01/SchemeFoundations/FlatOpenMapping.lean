import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory

universe u

namespace SchemeFoundations

/-- A flat, locally finitely presented morphism to a locally Noetherian scheme is open. -/
theorem isOpenMap_of_flat {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S]
    [LocallyOfFinitePresentation f] [Flat f] : IsOpenMap f :=
  @Scheme.Hom.isOpenMap X S f (UniversallyOpen.of_flat f)

end SchemeFoundations
