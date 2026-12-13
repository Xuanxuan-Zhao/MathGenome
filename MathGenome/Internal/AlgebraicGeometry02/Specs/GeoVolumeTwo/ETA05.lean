import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaComparisonDescent

open CategoryTheory AlgebraicGeometry
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived

universe u
namespace Specs.GeoVolumeTwo.ETA05

/-- For every cartesian square over a proper map, the derived base-change
map on any torsion abelian étale sheaf is an isomorphism. -/
def properBaseChange : Prop :=
  ∀ (d : continuousChange.{u}) (s : System AddCommGrpCat.{u} d)
    {X S : Scheme.{u}} (f : X ⟶ S) [IsProper f], UniversalComparison s f

end Specs.GeoVolumeTwo.ETA05
