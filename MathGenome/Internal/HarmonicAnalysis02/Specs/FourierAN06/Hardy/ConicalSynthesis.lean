import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.TentDecomposition
import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Testing.ReproducingKernels

/-! The atomic expansion obtained from the conical square function in AN06-C06-09. -/

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Specs.FourierAN06.Hardy.ConicalSynthesis

open RealHardyDefinitions ConicalSquareDefinition
open FourierAN06.Testing.Reproducing (L2 IsNormalizedKernel IsReproducingPair)

/-- The product measure used for synthesis, with one inverse power of the scale. -/
abbrev synthesisMeasure (d : ℕ) : Measure (UpperHalfSpace d) :=
  (volume : Measure (Euclidean d)).prod (scaleMeasure 1)

/-- The actual analysis convolution of an L² class at positive scales. -/
abbrev analysisValue {d : ℕ} (ψ : Schwartz d) (h : L2 d) (z : UpperHalfSpace d) : ℂ :=
  FourierAN06.Testing.Reproducing.convolution
    (FourierAN06.Testing.Reproducing.scale ψ z.2.val) h z.1

/-- Calderón synthesis on L², written with a bilinear pairing in keeping with
complex-linear distribution evaluation. For a real even kernel this is the
Hilbert-space adjoint of the isometric analysis map. -/
def L2Synthesis : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ ψ : Schwartz d, IsNormalizedKernel ψ →
    ∃ S : Lp ℂ 2 (synthesisMeasure d) →L[ℂ] L2 d, ‖S‖ ≤ 1 ∧
      ∀ (G : Lp ℂ 2 (synthesisMeasure d)) (h : L2 d),
        Integrable (fun z => G z * analysisValue ψ h z) (synthesisMeasure d) ∧
        (∫ x, S G x * h x ∂volume) =
          ∫ z, G z * analysisValue ψ h z ∂synthesisMeasure d

/-- For an even low-pass kernel, the large-scale convolution tends to zero
when tested on every Schwartz function. The test here is complex-linear. -/
def LowFrequencyVanishes {d : ℕ} (Φ : Schwartz d) (f : Tempered d) : Prop :=
  ∀ v : Schwartz d,
    Tendsto (fun R : Scale => ∫ x, v x * Q Φ f R x ∂volume)
      (comap (Subtype.val : Scale → ℝ) atTop) (𝓝 0)

/-- The sum of the coefficient p-powers is bounded by a constant times
the p-th power of the conical square function norm. -/
def AtomicExpansionFromSquareFunction : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {p : ℝ}, 0 < p → p ≤ 1 →
    ∀ {ψ Φ : Schwartz d}, IsReproducingPair ψ Φ →
      FourierAN06.Testing.Reproducing.HasVanishingMoments ψ (cancellationOrder d p) →
      ∃ C : ℝ≥0∞, 0 < C ∧ C < ⊤ ∧
        ∀ f : Tempered d,
          (∫⁻ x, squareFunction ψ f x ^ p ∂volume) < ⊤ →
          LowFrequencyVanishes Φ f →
          ∃ (c : ℕ → ℂ) (a : ℕ → Euclidean d → ℂ),
            IsAtomicExpansion p 2 (cancellationOrder d p) c a f ∧
            coefficientPSum p c ≤ C * (∫⁻ x, squareFunction ψ f x ^ p ∂volume)

end Specs.FourierAN06.Hardy.ConicalSynthesis
