import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.Definitions
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter MeasureTheory
open scoped ENNReal Topology
open Specs.AN06.Fourier (Euclidean)

namespace Specs.AN06.Convolution

noncomputable section

def isApproximateIdentityType : Type 1 :=
  ∀ {d : ℕ} {𝕜 : Type} [RCLike 𝕜], (ℝ → Euclidean d → 𝕜) → Prop

/-- Unit mass, uniformly bounded L¹ norms, and vanishing absolute mass
outside each ball as the positive parameter tends to zero. -/
def IsApproximateIdentity : isApproximateIdentityType :=
  fun {d} {_} [_] k =>
    (∀ ε > 0, Integrable (k ε) volume) ∧
    (∀ ε > 0, (∫ y, k ε y ∂volume) = 1) ∧
    (∃ A : ℝ, 0 ≤ A ∧ ∀ ε > 0, (∫ y, ‖k ε y‖ ∂volume) ≤ A) ∧
    ∀ δ > 0, Tendsto
      (fun ε => ∫ y in {y : Euclidean d | δ < ‖y‖}, ‖k ε y‖ ∂volume)
      (𝓝[>] 0) (𝓝 0)

def approximateRecoveryLpType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {𝕜 : Type} [RCLike 𝕜]
    {k : ℝ → Euclidean d → 𝕜}, IsApproximateIdentity k →
    ∀ {p : ℝ≥0∞}, 1 ≤ p → p ≠ ∞ →
    ∀ {f : Euclidean d → 𝕜}, MemLp f p volume →
    (∀ ε > 0, (∀ᵐ x ∂volume, convolutionExistsAt (k ε) f x) ∧
      MemLp (convolution (k ε) f) p volume) ∧
    Tendsto (fun ε => eLpNorm (fun x => convolution (k ε) f x - f x) p volume)
      (𝓝[>] 0) (𝓝 0)

def approximateRecoveryUniformType : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {𝕜 : Type} [RCLike 𝕜]
    {k : ℝ → Euclidean d → 𝕜}, IsApproximateIdentity k →
    ∀ {f : Euclidean d → 𝕜}, UniformContinuous f →
    (∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) →
    (∀ ε > 0, ∀ x, convolutionExistsAt (k ε) f x) ∧
    TendstoUniformly (fun ε => convolution (k ε) f) f (𝓝[>] 0)

end

end Specs.AN06.Convolution
