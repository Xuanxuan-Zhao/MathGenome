import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.Kernels
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Weighted.Muckenhoupt

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Specs.AN06.Weighted

open Specs.AN06.Geometry (Point)
open Specs.AN06.SingularIntegrals
noncomputable section

/-- For every weighted input and every evaluation point, the strict radial
integrals converge absolutely and depend continuously on the positive radius. -/
def SingularWeightedRadialTruncation : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0), StandardKernel T K α A →
    ∀ (p : ℝ) (w : Point d → ℝ), 1 < p → isApValue p w →
    ∀ (f : Point d → ℂ), MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
    ∀ x : Point d,
      (∀ ε : ℝ, 0 < ε → IntegrableOn (fun y => K x y * f y)
        {y | ε < ‖x - y‖} volume) ∧
      ContinuousOn (fun ε => radialTruncation K f ε x) (Ioi 0)

/-- A uniform strong weighted estimate for the actual supremum of the absolute
radial truncation integrals, on all of the weighted input space. -/
def SingularMaximalTruncationBound : Prop :=
  ∀ {d : ℕ}, 0 < d →
    ∀ (T : Operator d) (K : Kernel d) (α : ℝ) (A : ℝ≥0), StandardKernel T K α A →
    ∀ (p : ℝ) (w : Point d → ℝ), 1 < p → isApValue p w →
    ∃ C : ℝ≥0, ∀ (f : Point d → ℂ), MemLp f (ENNReal.ofReal p) (weightMeasureValue w) →
      Measurable (maximalTruncation K f) ∧
      weightedLpNormValue p w (maximalTruncation K f) ≤
        (C : ℝ≥0∞) * weightedLpNormValue p w f

end
end Specs.AN06.Weighted
