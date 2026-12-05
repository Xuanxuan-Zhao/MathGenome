import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.SingularIntegrals.HomogeneousPrincipalValue
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The weak endpoint and principal values on L¹ (AN-06, Theorem 2.3). -/

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Specs.AN06.SingularIntegrals

open Specs.AN06.Fourier (Euclidean)

/-- The actual maximal radial truncation is of weak type (1,1). Every positive
cutoff is absolutely integrable, and the radial integrals converge through all
positive radii, both a.e. and in global Lebesgue measure, to the compatible
weak extension of the initial L² action. -/
def principalValueEndpointType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ (k : Euclidean d → ℂ) (T : Operator d),
    HomogeneousKernel k → SmoothL2Action T k →
    ∃ (Cmax Cweak : ℝ≥0) (S : Extension d), Compatible T S ∧ WeakBound S Cweak ∧
      ∀ (f : Euclidean d → ℂ) (hf : MemLp f 1 volume),
        Measurable (maximalTruncation (convolutionKernel k) f) ∧
        (∀ (ε : ℝ), 0 < ε → ∀ x,
          IntegrableOn (fun y => k (x - y) * f y) {y | ε < ‖x - y‖} volume) ∧
        (∀ (t : ℝ), 0 < t →
          volume {x | ENNReal.ofReal t < maximalTruncation (convolutionKernel k) f x} ≤
            (Cmax : ℝ≥0∞) * eLpNorm f 1 volume / ENNReal.ofReal t) ∧
        (∀ᵐ x ∂volume, Tendsto (fun ε => radialTruncation (convolutionKernel k) f ε x)
          (𝓝[>] 0) (𝓝 (S (hf.toLp f) x))) ∧
        TendstoInMeasure volume (radialTruncation (convolutionKernel k) f)
          (𝓝[>] 0) (S (hf.toLp f) : Euclidean d → ℂ)

end Specs.AN06.SingularIntegrals
