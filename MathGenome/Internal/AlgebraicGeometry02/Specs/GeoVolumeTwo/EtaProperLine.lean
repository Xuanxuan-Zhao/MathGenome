import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.EtaPrimeCriterion
import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.Lines

open CategoryTheory Limits AlgebraicGeometry GeoVolumeTwo
open GeoVolumeTwo.Etale GeoVolumeTwo.Etale.Derived
universe u
attribute [local instance] HasDerivedCategory.standard

namespace Specs.GeoVolumeTwo.EtaProperLine

def comparison : Prop :=
  ∀ (d : continuousChange.{u}) (s : System AddCommGrpCat.{u} d)
    {W T S : Scheme.{u}} {p : W ⟶ (projectiveSpace S 1).left}
    {q : W ⟶ T} {g : T ⟶ S}
    (h : IsPullback p q (projectiveSpace S 1).hom g)
    (F : AbSheaf (projectiveSpace S 1).left), torsionAb F →
      IsIso ((s.bc h.w).app (Low.one F))

end Specs.GeoVolumeTwo.EtaProperLine
