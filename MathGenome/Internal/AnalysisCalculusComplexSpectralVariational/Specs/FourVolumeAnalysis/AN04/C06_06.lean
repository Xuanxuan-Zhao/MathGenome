import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HalfZeros
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn

namespace FourVolumeAnalysis.AN04.C06_06
open HalfGrowth HalfZeros

/-- AN04-C06-06, including locally uniform convergence of the product. -/
def example_type : Prop :=
  HalfGrowth.Specs.series ∧ HalfGrowth.Specs.entire ∧ HalfGrowth.Specs.halfOrder ∧
  HalfZeros.Specs.zeros ∧ HalfZeros.Specs.nonzero ∧ HalfZeros.Specs.simple ∧
  HalfZeros.Specs.threshold ∧ HalfZeros.Specs.exponent ∧
  HasProdLocallyUniformlyOn (fun k z => 1 - z / a k) F Set.univ

end FourVolumeAnalysis.AN04.C06_06
