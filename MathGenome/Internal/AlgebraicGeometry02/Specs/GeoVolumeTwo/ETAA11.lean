import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaSectionComponents

open AlgebraicGeometry CategoryTheory
universe u

namespace Specs.GeoVolumeTwo.ETAA11

/-- A jointly surjective family, given by one chart over each point of X.
GeometricallyConnected includes nonemptiness after every field base change. -/
def charts : Prop :=
  ∀ {X S : Scheme.{u}} (f : X ⟶ S) [Smooth f] (x : X),
    ∃ (U V : Scheme.{u}) (_ : IsAffine U) (_ : IsAffine V)
      (p : U ⟶ X) (q : U ⟶ V) (g : V ⟶ S) (s : V ⟶ U),
      Etale p ∧ Etale g ∧ p ≫ f = q ≫ g ∧ Smooth q ∧
      s ≫ q = 𝟙 V ∧ GeometricallyConnected q ∧ x ∈ Set.range p

end Specs.GeoVolumeTwo.ETAA11
