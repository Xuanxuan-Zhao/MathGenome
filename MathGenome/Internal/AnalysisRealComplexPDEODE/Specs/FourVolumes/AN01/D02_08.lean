import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.CompactDensity
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D01_02

open Set MeasureTheory
namespace Specs.FourVolumes.AN01

def commonJumpCorrectionType : Prop :=
    ∀ (F G : ℝ → ℝ) (a b : ℝ), a < b → BVValue F a b → BVValue G a b →
      RightContinuousOnValue F a b → RightContinuousOnValue G a b →
      Summable (fun x : Ioc a b => |jumpValue F x * jumpValue G x|) ∧
      (∫ᵛ t, F t ∂•(dFValue G a b)) + (∫ᵛ t, G t ∂•(dFValue F a b)) =
        F b * G b - F a * G a + ∑' x : Ioc a b, jumpValue F x * jumpValue G x

def commonJumpSum_zeroType : Prop :=
    ∀ (F G : ℝ → ℝ) (a b : ℝ), ContinuousOn F (Icc a b) ∨ ContinuousOn G (Icc a b) →
      (∑' x : Ioc a b, jumpValue F x * jumpValue G x) = 0

def ac_integration_by_partsType : Prop :=
    ∀ (F G : ℝ → ℝ) (a b : ℝ), a < b → acValue F a b → acValue G a b →
      IntervalIntegrable (fun t => F t * deriv G t) volume a b ∧
      IntervalIntegrable (fun t => G t * deriv F t) volume a b ∧
      (∫ t in a..b, F t * deriv G t) + (∫ t in a..b, G t * deriv F t) =
        F b * G b - F a * G a

end Specs.FourVolumes.AN01
