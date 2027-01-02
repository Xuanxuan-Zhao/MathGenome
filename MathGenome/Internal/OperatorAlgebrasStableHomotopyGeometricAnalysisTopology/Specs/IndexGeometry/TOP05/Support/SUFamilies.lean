import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.TOP05.Support.ThomTower

namespace IndexGeometry.TOP05.SUFamiliesSpec
open ThomTowerSpec

def comparison : Prop :=
  Bott.classification → Bott.naturality → Bott.composition → Bott.comparison

def rankZero : Prop :=
  first → columns → loopFiber → loopLifts →
  Bott.classification → Bott.naturality → Bott.composition → Bott.rankZero

end IndexGeometry.TOP05.SUFamiliesSpec
