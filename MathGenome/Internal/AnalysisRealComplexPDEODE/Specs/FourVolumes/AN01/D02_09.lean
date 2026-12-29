import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.VariationDefs
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D01_06

namespace Specs.FourVolumes.AN01

def variation_eq_integral_abs_deriv_iff_acType : Prop :=
  ∀ (F : ℝ → ℝ) {a b : ℝ}, a < b → BVValue F a b → RightContinuousOnValue F a b →
    ((variationValue F a b).toReal = (∫ t in a..b, |deriv F t|) ↔ acValue F a b)

end Specs.FourVolumes.AN01
