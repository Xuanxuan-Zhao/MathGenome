import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeDimensionAtPoint
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.SchemeDimensionAtPoint

namespace Specs.SchemeFoundations.FiberDimensionOnSource

universe u

/-- At every point of the source of a locally finite type morphism the
dimension in the scheme fibre is a finite nonnegative integer. -/
def finiteFiberDimensionAtType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X),
    ∃ d : ℕ, fiberDimensionAtValue f x = (d : WithBot ℕ∞)

/-- The sublevel sets for dimension at a point of a scheme fibre are open
in the source, over an arbitrary base scheme. -/
def isOpenFiberDimensionLEType : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (d : ℕ),
    IsOpen {x : X | fiberDimensionAtValue f x ≤ (d : WithBot ℕ∞)}

end Specs.SchemeFoundations.FiberDimensionOnSource
