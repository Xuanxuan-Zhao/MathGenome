import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Noetherian

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations

/-- The open mapping assertion of LOC06. -/
def flatOpenMapping : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsLocallyNoetherian S]
    [LocallyOfFinitePresentation f] [Flat f], IsOpenMap f

end Specs.SchemeFoundations
