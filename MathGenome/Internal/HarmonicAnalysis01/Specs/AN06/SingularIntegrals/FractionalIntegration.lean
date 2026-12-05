import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Fourier.Euclidean
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Interpolation.Rearrangement

/-! AN06-C05-05. The Riesz kernel has coefficient one. All norms, integrals
and almost-everywhere assertions here use native Euclidean volume. -/

open MeasureTheory
open scoped ENNReal NNReal

namespace Specs.AN06.SingularIntegrals.FractionalIntegration

open Specs.AN06.Fourier (Euclidean)
open _root_.AN06.Interpolation.RearrangementSpec (weakSizeValue)

noncomputable section

def KernelType := ∀ {d : ℕ}, ℝ → Euclidean d → ℝ

def kernelValue : KernelType := fun {d} β z => ‖z‖ ^ (β - (d : ℝ))

def PotentialType := ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜],
  ℝ → (Euclidean d → 𝕜) → Euclidean d → 𝕜

def potentialValue : PotentialType := fun β f x =>
  ∫ y, kernelValue β (x - y) • f y ∂volume

def RepresentativeIndependence : Prop :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜] (β : ℝ) (f g : Euclidean d → 𝕜),
    f =ᵐ[volume] g → potentialValue β f = potentialValue β g

def StrongBound : Prop :=
  ∀ (d : ℕ) [NeZero d] (β : ℝ), 0 < β → β < d →
    ∀ (p q : ℝ), 1 < p → p < (d : ℝ) / β →
      1 / q = 1 / p - β / (d : ℝ) →
      ∃ C : ℝ≥0, ∀ {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
        (f : Euclidean d → 𝕜), MemLp f (ENNReal.ofReal p) volume →
        (∀ᵐ x ∂volume, Integrable (fun y => kernelValue β (x - y) • f y) volume) ∧
        MemLp (potentialValue β f) (ENNReal.ofReal q) volume ∧
        eLpNorm (potentialValue β f) (ENNReal.ofReal q) volume ≤
          (C : ℝ≥0∞) * eLpNorm f (ENNReal.ofReal p) volume

def EndpointAbsoluteExistence : Prop :=
  ∀ {d : ℕ} [NeZero d] {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
    (β : ℝ), 0 < β → β < d → ∀ (f : Euclidean d → 𝕜), Integrable f volume →
    ∀ᵐ x ∂volume, Integrable (fun y => kernelValue β (x - y) • f y) volume

def WeakEndpoint : Prop :=
  ∀ (d : ℕ) [NeZero d] (β : ℝ), 0 < β → β < d →
    ∃ C : ℝ≥0, ∀ {𝕜 : Type} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]
      (f : Euclidean d → 𝕜), Integrable f volume →
      (∀ᵐ x ∂volume, Integrable (fun y => kernelValue β (x - y) • f y) volume) ∧
      Measurable (potentialValue β f) ∧
      weakSizeValue volume ((d : ℝ) / ((d : ℝ) - β)) (potentialValue β f) ≤
        (C : ℝ≥0∞) * eLpNorm f 1 volume

end

end Specs.AN06.SingularIntegrals.FractionalIntegration
