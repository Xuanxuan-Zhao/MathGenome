import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.VariationDefs

namespace Specs.FourVolumes.AN01

def localVariationEqualityType : Prop :=
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BVValue F a b → RightContinuousOnValue F a b →
    (variationValue F a b).toReal = (∫ x in a..b, |deriv F x|) →
    ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b →
      (variationValue F u v).toReal = (∫ x in u..v, |deriv F x|) ∧
      |F v - F u| ≤ (∫ x in u..v, |deriv F x|)

end Specs.FourVolumes.AN01
