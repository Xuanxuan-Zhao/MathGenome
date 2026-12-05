import MathGenome.Internal.HarmonicAnalysis01.AN06.Convolution.Definitions
import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Convolution.ApproximateRecovery
import MathGenome.Internal.FourierSobolev.P102.U2.ApproximateIdentities

open Filter MeasureTheory
open scoped ENNReal Topology
open AN06.Fourier (Euclidean)
open P102.U2

namespace AN06.Convolution

noncomputable section

/-- Unit mass, uniformly bounded L¹ norms, and vanishing absolute mass
outside each ball as the positive parameter tends to zero. -/
abbrev IsApproximateIdentity {d : ℕ} {𝕜 : Type} [RCLike 𝕜]
    (k : ℝ → Euclidean d → 𝕜) : Prop :=
  Specs.AN06.Convolution.IsApproximateIdentity k

section ConvolutionOrder

variable {d : ℕ} {𝕜 : Type} [RCLike 𝕜]

private theorem kernelConditions {k : ℝ → Euclidean d → 𝕜} (hk : IsApproximateIdentity k) :
    ApproximateIdentitiesExpected.Conditions volume k := by
  simpa only [ApproximateIdentitiesExpected.Conditions,
    IsApproximateIdentity, Specs.AN06.Convolution.IsApproximateIdentity, dist_zero_right] using hk

/-- Substitute `y ↦ x - y` to write the convolution in the order used by
the approximate identity theorems. -/
private theorem convolution_eq_integral (k f : Euclidean d → 𝕜) :
    convolution k f = fun x => ∫ y, k (x - y) * f y ∂volume := by
  funext x
  change (∫ y, k y • f (x - y) ∂volume) = _
  simpa only [smul_eq_mul] using
    (ApproximateIdentities.convolution_swap volume k f x).symm

private theorem convolutionExistsAt_iff_integrable (k f : Euclidean d → 𝕜) (x : Euclidean d) :
    convolutionExistsAt k f x ↔ Integrable (fun y => k (x - y) * f y) volume := by
  change Integrable (fun y => k y • f (x - y)) volume ↔ _
  simpa only [smul_eq_mul] using
    (ApproximateIdentities.convolution_integrable_swap volume k f x).symm

end ConvolutionOrder

/-- Approximate identities recover each finite Lᵖ input in Lᵖ norm. For every
positive parameter the convolution is absolutely defined almost everywhere
and belongs to Lᵖ. -/
theorem approximateRecoveryLp {d : ℕ} (hd : 0 < d) {𝕜 : Type} [RCLike 𝕜]
    {k : ℝ → Euclidean d → 𝕜} (hk : IsApproximateIdentity k)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ∞)
    {f : Euclidean d → 𝕜} (hf : MemLp f p volume) :
    (∀ ε > 0, (∀ᵐ x ∂volume, convolutionExistsAt (k ε) f x) ∧
      MemLp (convolution (k ε) f) p volume) ∧
    Tendsto (fun ε => eLpNorm (fun x => convolution (k ε) f x - f x) p volume)
      (𝓝[>] 0) (𝓝 0) := by
  simpa only [convolution_eq_integral, convolutionExistsAt_iff_integrable] using
    (ApproximateIdentities.euclidean_lp d hd 𝕜 k (kernelConditions hk) p hp hptop f hf)

/-- Approximate identities recover bounded uniformly continuous inputs
uniformly, and their pointwise convolutions exist at every point. -/
theorem approximateRecoveryUniform {d : ℕ} (hd : 0 < d) {𝕜 : Type} [RCLike 𝕜]
    {k : ℝ → Euclidean d → 𝕜} (hk : IsApproximateIdentity k) {f : Euclidean d → 𝕜}
    (hf : UniformContinuous f) (hbound : ∃ M : ℝ, ∀ x, ‖f x‖ ≤ M) :
    (∀ ε > 0, ∀ x, convolutionExistsAt (k ε) f x) ∧
    TendstoUniformly (fun ε => convolution (k ε) f) f (𝓝[>] 0) := by
  simpa only [convolution_eq_integral, convolutionExistsAt_iff_integrable] using
    (ApproximateIdentities.euclidean_uniform d hd 𝕜 k (kernelConditions hk) f hf hbound)

end

end AN06.Convolution
