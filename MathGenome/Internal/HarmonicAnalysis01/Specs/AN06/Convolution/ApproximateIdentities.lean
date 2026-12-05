import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.ApproximateRecovery
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.ScaledRecovery
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.TranslationContinuity

open Filter MeasureTheory Set
open scoped ENNReal Topology
open Specs.AN06.Fourier (Euclidean)

namespace Specs.AN06.Convolution

/-- AN06-C02-02, including locally uniform recovery for continuous inputs. -/
def translationContinuityAndApproximateIdentitiesType : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜],
    (∀ {p : ℝ≥0∞}, 1 ≤ p → p < ∞ →
      ∀ f : Lp 𝕜 p (volume : Measure (Euclidean d)),
        Tendsto (fun y => ‖lpTranslate y f - f‖) (𝓝 0) (𝓝 0)) ∧
    (∀ {k : ℝ → Euclidean d → 𝕜}, IsApproximateIdentity k →
      (∀ {p : ℝ≥0∞}, 1 ≤ p → p < ∞ →
        ∀ {f : Euclidean d → 𝕜}, MemLp f p volume →
          (∀ ε > 0, (∀ᵐ x ∂volume, convolutionExistsAt (k ε) f x) ∧
            MemLp (convolution (k ε) f) p volume) ∧
          Tendsto (fun ε => lpNorm (fun x => convolution (k ε) f x - f x) p volume)
            (𝓝[>] 0) (𝓝 0)) ∧
      (∀ {f : Euclidean d → 𝕜}, UniformContinuous f →
        (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
          (∀ ε > 0, ∀ x, convolutionExistsAt (k ε) f x) ∧
          TendstoUniformly (fun ε => convolution (k ε) f) f (𝓝[>] 0))) ∧
    (∀ [MeasurableSpace 𝕜] [BorelSpace 𝕜] (k : Euclidean d → 𝕜),
      HasCompactSupport k → (∫ y, k y ∂volume) = 1 →
      (BddAbove (range fun y => ‖k y‖) →
        ∀ (f : Euclidean d → 𝕜) (hf : LocallyIntegrable f volume),
        (∀ ε > 0, ∀ x, convolutionExistsAt (scaledKernel k ε) f x) ∧
        ∀ x, Maximal.IsLebesguePoint f hf x →
          Tendsto (fun ε => convolution (scaledKernel k ε) f x) (𝓝[>] 0) (𝓝 (f x))) ∧
      (∀ f : Euclidean d → 𝕜, Continuous f →
        (∀ ε > 0, ∀ x, convolutionExistsAt (scaledKernel k ε) f x) ∧
        TendstoLocallyUniformly (fun ε => convolution (scaledKernel k ε) f) f (𝓝[>] 0)))

end Specs.AN06.Convolution
