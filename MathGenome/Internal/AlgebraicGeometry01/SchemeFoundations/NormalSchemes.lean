import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace AlgebraicGeometry.Scheme

universe u

/-- A point is normal if its local ring is a domain integrally closed in its fraction field. -/
def IsNormalAt (X : Scheme.{u}) (x : X) : Prop :=
  IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

/-- A scheme is normal if all its points are normal. -/
def IsNormal (X : Scheme.{u}) : Prop :=
  ∀ x : X, X.IsNormalAt x

/-- The subset of points where the scheme is normal. -/
def normalLocus (X : Scheme.{u}) : Set X :=
  {x | X.IsNormalAt x}

end AlgebraicGeometry.Scheme
