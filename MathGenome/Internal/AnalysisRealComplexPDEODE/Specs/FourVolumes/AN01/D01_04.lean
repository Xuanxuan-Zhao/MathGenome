import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CantorPath
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D01_06
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.SignedData

open Set MeasureTheory

namespace Specs.FourVolumes.AN01

def cantorStaircaseExample : Prop :=
    ContinuousOn cantorPath (Icc 0 1) ∧ Monotone cantorPath ∧
    MapsTo cantorPath (Icc 0 1) (Icc 0 1) ∧ cantorPath 0 = 0 ∧ cantorPath 1 = 1 ∧
    (∀ᵐ x ∂(volume : Measure ℝ), HasDerivAt cantorPath 0 x) ∧
    BVValue cantorPath 0 1 ∧ variationValue cantorPath 0 1 = 1 ∧ ¬ acValue cantorPath 0 1 ∧
    (let H := compactNormalizationValue cantorPath 0 1
     ∃ μ : Measure ℝ, ∃ _hp : IsProbabilityMeasure μ,
       μ ≠ 0 ∧ NullSingletonClass μ ∧ volume cantorSet = 0 ∧ μ cantorSetᶜ = 0 ∧
       (∀ x : ℝ, μ (Iic x) = ENNReal.ofReal (H x)) ∧
       (∀ a b : ℝ, μ (Ioc a b) = ENNReal.ofReal (H b - H a)) ∧
       μ.toSignedMeasure = dFValue cantorPath 0 1 ∧
       μ (Icc 0 1) = 1 ∧ μ.restrict (Icc 0 1) = μ)

end Specs.FourVolumes.AN01
