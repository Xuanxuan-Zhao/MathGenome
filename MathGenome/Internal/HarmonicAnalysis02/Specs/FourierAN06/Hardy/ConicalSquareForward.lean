import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.ConicalSquareDefinition
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ReproducingKernels

/-! The forward direction of AN06-C06-09. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Specs.FourierAN06.Hardy.ConicalSquareForward

open RealHardyDefinitions ConicalSquareDefinition
open FourierAN06.Testing.Reproducing (IsReproducingPair)

/-- The scaled convolution on distributions, defined by transposing convolution
of a Schwartz test with the reflected scaled kernel. -/
def convolveDistribution {d : ℕ} (H : Schwartz d) (f : Tempered d) (t : Scale) :
    Tempered d :=
  PointwiseConvergenceCLM.precomp ℂ
    (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
      (ExpandedFA.PartIV.HardyFixedMaximalSpec.kernelTest H t 0)) f

/-- The extended (L^p) quasi-norm of the conical square function. -/
def squareENorm {d : ℕ} (p : ℝ) (ψ : Schwartz d) (f : Tempered d) : ℝ≥0∞ :=
  (∫⁻ x, squareFunction ψ f x ^ p ∂volume) ^ p⁻¹

def ConvolveDistributionType := ∀ {d : ℕ}, Schwartz d → Tempered d → Scale → Tempered d

def SquareENormType := ∀ {d : ℕ}, ℝ → Schwartz d → Tempered d → ℝ≥0∞

/-- The square-function estimate, with a constant independent of the input. -/
def HardySquareBound : Prop :=
  ∀ {d N : ℕ} {p : ℝ}, Admissible d p N →
    ∀ {ψ Φ : Schwartz d}, IsReproducingPair ψ Φ →
      HasVanishingMoments (cancellationOrder d p) ψ →
      ∃ C : ℝ≥0, 0 < C ∧ ∀ f : Tempered d, IsHardy p N f →
        squareENorm p ψ f ≤ (C : ℝ≥0∞) * hardyENorm p N f

/-- The same reproducing cutoff tends to zero in the topology of tempered distributions. -/
def HardyLowFrequencyLimit : Prop :=
  ∀ {d N : ℕ} {p : ℝ}, Admissible d p N →
    ∀ {ψ Φ : Schwartz d}, IsReproducingPair ψ Φ →
      HasVanishingMoments (cancellationOrder d p) ψ →
      ∀ f : Tempered d, IsHardy p N f →
        Tendsto (fun t => convolveDistribution Φ f t)
          (comap (Subtype.val : Scale → ℝ) atTop) (𝓝 0)

end Specs.FourierAN06.Hardy.ConicalSquareForward
