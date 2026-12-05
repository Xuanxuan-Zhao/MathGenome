import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Maximal.LebesguePoint
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

open Filter MeasureTheory Set
open scoped Topology
open Specs.AN06.Fourier (Euclidean)

namespace Specs.AN06.Convolution

noncomputable section

/- `AEMeasurable k volume` allows kernels measurable for the completion of
   Euclidean volume. The dilation and convolution use the original `k`. -/

/-- The dilation of a kernel by the real factor `ε`, with its Lebesgue mass normalization. -/
def scaledKernelType : Type 1 :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜], (Euclidean d → 𝕜) → ℝ → Euclidean d → 𝕜

def scaledKernel : scaledKernelType :=
  fun {d} {_} [_] k ε y => ((ε ^ d)⁻¹ : ℝ) • k (ε⁻¹ • y)

/-- Absolute convergence at every point, for each positive scale. -/
def scaledConvolutionExistsAtType : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (k f : Euclidean d → 𝕜), AEMeasurable k volume →
    BddAbove (range fun y => ‖k y‖) →
    HasCompactSupport k → LocallyIntegrable f volume →
    ∀ ε > 0, ∀ x, convolutionExistsAt (scaledKernel k ε) f x

/-- The scaled error estimate on a ball containing the unscaled kernel's support.
The constant is the essential supremum of the norm of the original kernel. -/
def scaledConvolutionErrorLeType : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (k f : Euclidean d → 𝕜), AEMeasurable k volume →
    BddAbove (range fun y => ‖k y‖) →
    (∫ y, k y ∂volume) = 1 → LocallyIntegrable f volume →
    ∀ R > 0, Function.support k ⊆ Metric.ball 0 R →
    ∀ ε > 0, ∀ x,
      ‖convolution (scaledKernel k ε) f x - f x‖ ≤
        essSup (fun y => ‖k y‖) volume * (ε ^ d)⁻¹ *
          ∫ y in Metric.ball x (R * ε), ‖f y - f x‖ ∂volume

/-- Pointwise recovery at each Lebesgue point of the specified representative. -/
def scaledConvolutionTendstoType : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (k f : Euclidean d → 𝕜), AEMeasurable k volume →
    BddAbove (range fun y => ‖k y‖) →
    HasCompactSupport k → (∫ y, k y ∂volume) = 1 →
    ∀ (hf : LocallyIntegrable f volume) (x : Euclidean d),
      Maximal.IsLebesguePoint f hf x →
      Tendsto (fun ε => convolution (scaledKernel k ε) f x) (𝓝[>] (0 : ℝ)) (𝓝 (f x))

/-- For continuous data the convergence is uniform on each compact set. -/
def scaledConvolutionTendstoUniformlyOnType : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (k f : Euclidean d → 𝕜), AEMeasurable k volume →
    BddAbove (range fun y => ‖k y‖) →
    HasCompactSupport k → (∫ y, k y ∂volume) = 1 → Continuous f →
    ∀ K : Set (Euclidean d), IsCompact K →
      TendstoUniformlyOn (fun ε => convolution (scaledKernel k ε) f) f (𝓝[>] (0 : ℝ)) K

end

end Specs.AN06.Convolution
