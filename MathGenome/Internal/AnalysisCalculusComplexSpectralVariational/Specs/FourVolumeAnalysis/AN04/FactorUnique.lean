import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN04.HardyFactors

open MeasureTheory
namespace FourVolumeAnalysis.AN04.FactorUniqueSpec
open HardyFactorsSpec

def unique : Prop :=
  ∀ (c d : ℂ) (σ τ : Measure Circle), ‖c‖ = 1 → ‖d‖ = 1 →
    SingularMeasure σ → SingularMeasure τ →
    (∀ z : ℂ, ‖z‖ < 1 → c * singular σ z = d * singular τ z) →
    σ = τ ∧ c = d

end FourVolumeAnalysis.AN04.FactorUniqueSpec
