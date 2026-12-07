import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeDimensionAtPoint
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SchemeFibers

open AlgebraicGeometry CategoryTheory
open Specs.SchemeFoundations.SchemeDimensionAtPoint
open Specs.SchemeFoundations.SchemeFibers

namespace Specs.SchemeFoundations.QuasiFiniteFiberTests

universe u

/-- Pointwise quasi-finiteness is detected by the dimension of open neighbourhoods
in the scheme fibre. -/
def quasiFiniteAtIffFiberDimensionAtEqZero : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] (x : X),
    f.QuasiFiniteAt x ↔ fiberDimensionAtValue f x = 0

/-- For a finite type morphism, quasi-finiteness is equivalent to finiteness
of the underlying sets of all scheme fibres. -/
def finiteFibersIffLocallyQuasiFinite : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFiniteType f] [QuasiCompact f],
    (∀ s : S, Finite (fiberValue f s)) ↔ LocallyQuasiFinite f

end Specs.SchemeFoundations.QuasiFiniteFiberTests
