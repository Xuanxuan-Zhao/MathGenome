import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomLocalizedModels
import MathGenome.Internal.AlgebraicGeometry01.Specs.SchemeFoundations.DerivedSheafHomCochainConeTriangles

open AlgebraicGeometry CategoryTheory
open CategoryTheory.Pretriangulated CategoryTheory.Pretriangulated.Opposite
open Specs.SchemeFoundations.DerivedSheafHomCochains
open Specs.SchemeFoundations.DerivedSheafHomLocalizedModels

universe u

namespace Specs.SchemeFoundations.DerivedSheafHomLocalizedTriangles

attribute [local instance] HasDerivedCategory.standard

/-- The first partial functor preserves distinguished triangles with its model shift. -/
def FirstTriangles {H : InternalMaps.{u}} {S : SignedModel H} {sh : ShiftComparisons S}
    {ev : DerivedSheafHomCochains.UnitComparison S} (model : ModelConstruction sh ev) : Prop :=
  ∀ {X : Scheme.{u}} (M : DerivedCategory.Plus X.Modules),
    letI := model.shifts.firstShift M
    (model.localized.first M).IsTriangulated

/-- The second partial functor preserves distinguished triangles with its model shift. -/
def SecondTriangles {H : InternalMaps.{u}} {S : SignedModel H} {sh : ShiftComparisons S}
    {ev : DerivedSheafHomCochains.UnitComparison S} (model : ModelConstruction sh ev) : Prop :=
  ∀ {X : Scheme.{u}} (G : DerivedCategory.Bounded X.Modules),
    letI := model.shifts.secondShift G
    (model.localized.second G).IsTriangulated

/-- Both triangulated structures are on the same localized signed Hom model. -/
def constructionType : Prop :=
  ∀ {H : InternalMaps.{u}} {S : SignedModel H} (sh : ShiftComparisons S)
    (_cone : ConeComparisons S) (ev : DerivedSheafHomCochains.UnitComparison S),
    ∃ model : ModelConstruction sh ev, FirstTriangles model ∧ SecondTriangles model

end Specs.SchemeFoundations.DerivedSheafHomLocalizedTriangles
