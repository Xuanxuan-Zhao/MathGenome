import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations

/-- The proper quasi-finite case of LOC07, over an arbitrary base scheme. -/
def properQuasiFiniteIsFinite : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f] [LocallyQuasiFinite f], IsFinite f

end Specs.SchemeFoundations
