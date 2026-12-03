import MathGenome.Internal.AlgebraicKTheory01.Specs.KTheoryFoundations.Homotopy.CoherentDiagramRestriction

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

universe u v w

namespace KTheoryFoundations.CartesianDiagramFibersSpec

open HomotopyColimitSpec TopologyModelSpec

abbrev transitionFiberMap := @CoherentDiagramRestrictionSpec.transitionFiberMap.{u,v,w}

abbrev HasCartesianTransitions := @CoherentDiagramRestrictionSpec.HasCartesianTransitions.{u,v,w}

/-- SC09 for the simplicial replacement of a strict diagram. -/
def strictFiberComparison : Prop :=
  ∀ {J : Type v} [Category.{w} J] {X Y : J ⥤ TopCat.{max u v w}} (α : X ⟶ Y),
    HasCartesianTransitions.{u,v,w} α →
    ∀ (i : J) (y : Y.obj i), IsWeakEquivalence (homotopyColimitFiberMap.{u,v,w} α i y)

abbrev restrictCoherentDiagram := @CoherentDiagramRestrictionSpec.restrictCoherentDiagram

abbrev restrictCoherentMap := @CoherentDiagramRestrictionSpec.restrictCoherentMap

abbrev HasCoherentCartesianTransitions :=
  @CoherentDiagramRestrictionSpec.HasCoherentCartesianTransitions

/-- SC09 for left-fibration presentations of coherent diagrams. -/
def coherentFiberComparison : Prop :=
  ∀ {S : SSet.{u}} {X Y : CoherentSpaceDiagram S} (α : X ⟶ Y),
    HasCoherentCartesianTransitions α →
    ∀ (i : S _⦋0⦌) (y : groupoidCompletion.obj (coherentStage Y i)),
      IsWeakEquivalence (coherentHomotopyColimitFiberMap α i y)

/-- The comparison for the actual ordinary realization of a bisimplicial
diagram. The stage sits at the first vertex of the geometric simplex. -/
def realizedFiberComparison : Prop :=
  ∀ {X Y : SimplicialObject SSet.{u}} (α : X ⟶ Y),
    let β := Functor.whiskerRight α realization
    HasCartesianTransitions.{u,0,0} β →
    ∀ (n : SimplexCategory) (y : (Y ⋙ realization).obj (op n)),
      IsWeakEquivalence (realizedStageFiberMap β n y)

end KTheoryFoundations.CartesianDiagramFibersSpec
