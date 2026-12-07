import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The geometric integrality assertion of GEO-01-01, Proposition 8.2 (LOC02). -/

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Specs.SchemeFoundations.GeometricIntegrality

/-- Geometric integrality of a finite type scheme over a field can be
tested after scalar extension to its algebraic closure. -/
def algebraicClosureCriterion : Prop :=
  ∀ (k : Type u) [Field k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType f] [QuasiCompact f],
    GeometricallyIntegral f ↔
      IsIntegral (pullback f (Spec.map (CommRingCat.ofHom
        (algebraMap k (AlgebraicClosure k)))))

end Specs.SchemeFoundations.GeometricIntegrality
