import Mathlib.AlgebraicGeometry.Morphisms.Proper

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations.FiniteProper

/-- Every finite morphism of schemes is proper. -/
def isProperOfIsFinite : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), IsFinite f → IsProper f

/-- Every closed immersion of schemes is proper. -/
def isProperOfIsClosedImmersion : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S), IsClosedImmersion f → IsProper f

end Specs.SchemeFoundations.FiniteProper
