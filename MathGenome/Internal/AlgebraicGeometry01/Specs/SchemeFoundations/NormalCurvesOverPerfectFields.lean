import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.IntegralCurves
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothnessAndGeometricRegularityOverField
import Mathlib.RingTheory.DiscreteValuationRing.Basic

open AlgebraicGeometry CategoryTheory
open SchemeFoundations.Specs.IntegralCurves (isCurve)

universe u

namespace Specs.SchemeFoundations.NormalCurvesOverPerfectFields

/-- Over any field, each stalk of a normal integral curve is a field or a DVR. -/
def stalkIsFieldOrDVRType : Prop :=
  ∀ {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)),
    (h : isCurve f) → Specs.SchemeFoundations.NormalSchemes.isNormal X →
    letI : IsIntegral X := h.1
    ∀ x : X, IsField (X.presheaf.stalk x) ∨ IsDiscreteValuationRing (X.presheaf.stalk x)

/-- Over a perfect field all finite scalar extensions of the curve have regular stalks. -/
def geometricallyRegularType : Prop :=
  ∀ {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)),
    isCurve f → Specs.SchemeFoundations.NormalSchemes.isNormal X →
    Specs.SchemeFoundations.geometricallyRegularOverFieldValue f

/-- Smoothness of normal curves over perfect fields, with no properness assumption. -/
def smoothType : Prop :=
  ∀ {k : Type u} [Field k] [PerfectField k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)),
    isCurve f → Specs.SchemeFoundations.NormalSchemes.isNormal X → Smooth f

end Specs.SchemeFoundations.NormalCurvesOverPerfectFields
