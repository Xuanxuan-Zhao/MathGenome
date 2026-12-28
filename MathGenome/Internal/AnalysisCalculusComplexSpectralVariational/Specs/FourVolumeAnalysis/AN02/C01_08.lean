import MathGenome.Internal.AnalysisCalculusComplexSpectralVariational.Specs.FourVolumeAnalysis.AN02.TaggedInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set

namespace Specs.FourVolumeAnalysis.AN02

universe u

/-- AN02-C01-08. Functions on the segment are represented by arbitrary
extensions to ℝ. The tagged limit identifies the integral used throughout. -/
def segmentFundamentalTheorem : Prop :=
  taggedIntervalLimit.{u} ∧
  ∀ {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b : ℝ}, a < b → ∀ v : ℝ → F, ContinuousOn v (Icc a b) →
    (∀ w : ℝ → F, ContinuousOn w (Icc a b) →
      (∫ x in a..b, v x + w x) = (∫ x in a..b, v x) + (∫ x in a..b, w x)) ∧
    (∀ r : ℝ, (∫ x in a..b, r • v x) = r • (∫ x in a..b, v x)) ∧
    (∀ c ∈ Icc a b, (∫ x in a..c, v x) + (∫ x in c..b, v x) = (∫ x in a..b, v x)) ∧
    ‖∫ x in a..b, v x‖ ≤ (∫ x in a..b, ‖v x‖) ∧
    (∀ t ∈ Ioo a b, HasDerivAt (fun y => ∫ x in a..y, v x) (v t) t) ∧
    HasDerivWithinAt (fun y => ∫ x in a..y, v x) (v a) (Ici a) a ∧
    HasDerivWithinAt (fun y => ∫ x in a..y, v x) (v b) (Iic b) b ∧
    (∀ g : ℝ → F, ContinuousOn g (Icc a b) →
      (∀ t ∈ Ioo a b, HasDerivAt g (v t) t) → g b - g a = (∫ x in a..b, v x))

end Specs.FourVolumeAnalysis.AN02
