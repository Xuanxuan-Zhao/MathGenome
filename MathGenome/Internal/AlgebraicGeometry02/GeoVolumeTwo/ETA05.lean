import MathGenome.Internal.AlgebraicGeometry02.Specs.GeoVolumeTwo.ETA05
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaProjectiveReduction
import MathGenome.Internal.AlgebraicGeometry02.GeoVolumeTwo.EtaProperLine

universe u
namespace GeoVolumeTwo.ETA05

theorem properBaseChange : Specs.GeoVolumeTwo.ETA05.properBaseChange.{u} := by
  intro d s
  apply EtaProjectiveReduction.reduction d s
  intro S W T p q g h
  exact EtaProperLine.comparison d s h

end GeoVolumeTwo.ETA05
