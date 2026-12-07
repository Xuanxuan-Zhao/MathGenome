import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

namespace Specs.SchemeFoundations.NormalSchemes

open AlgebraicGeometry

universe u

def isNormalAtType := (X : Scheme.{u}) → X → Prop

def isNormalType := Scheme.{u} → Prop

def normalLocusType := (X : Scheme.{u}) → Set X

def isNormalAt (X : Scheme.{u}) (x : X) : Prop :=
  IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

def isNormal (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

def normalLocus (X : Scheme.{u}) : Set X :=
  {x : X | IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)}

end Specs.SchemeFoundations.NormalSchemes
