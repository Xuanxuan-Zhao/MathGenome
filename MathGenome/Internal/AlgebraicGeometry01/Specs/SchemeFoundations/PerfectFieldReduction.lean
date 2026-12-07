import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.Perfect

namespace Specs.SchemeFoundations.PerfectFieldReduction

open AlgebraicGeometry CategoryTheory

universe u

/-- A reduced scheme of finite type over a perfect field is geometrically reduced. -/
def GeometricallyReducedOfPerfectField : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X],
    GeometricallyReduced f

end Specs.SchemeFoundations.PerfectFieldReduction
