import Mathlib.AlgebraicGeometry.Geometrically.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

namespace Specs.SchemeFoundations.GeometricReduction

open AlgebraicGeometry CategoryTheory Limits

universe u

/-- For a finite-type scheme over a field, reducedness after scalar extension
to an algebraic closure is equivalent to reducedness after every field test. -/
def GeometricallyReducedIffAlgebraicClosure : Prop :=
  ∀ (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    GeometricallyReduced f ↔
      IsReduced (pullback f
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))))

end Specs.SchemeFoundations.GeometricReduction
