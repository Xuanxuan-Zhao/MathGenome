import Mathlib.AlgebraicGeometry.Fiber
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.SmoothnessAndGeometricRegularityOverField

open AlgebraicGeometry CategoryTheory

universe u

namespace Specs.SchemeFoundations

/-- A locally finitely presented morphism is smooth exactly when it is flat and
each scheme fibre is geometrically regular over its residue field. -/
def smoothIffFlatAndGeometricallyRegularFibers : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f],
    Smooth f ↔ Flat f ∧ ∀ s : S,
      geometricallyRegularOverFieldValue (k := S.residueField s) (f.fiberToSpecResidueField s)

end Specs.SchemeFoundations
