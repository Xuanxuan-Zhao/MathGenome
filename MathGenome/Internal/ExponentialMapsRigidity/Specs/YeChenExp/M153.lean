import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Filter Set

namespace Specs.YeChenExp.M153

open Limits MRescale MSingularSet Scales

/-- Theorem 15.3. The limiting singular set through any lag below a positive
cutoff is countable and is the frontier of the complementary component at zero.
In particular the limit set at each positive cutoff is countable. No positive
effective time has the identity as a locally uniform limit on a nonempty disk. -/
def countability_and_exclusion_of_identity_limits_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ),
    MRegime.MRegime c μ → IsScale U r →
    (∀ (δ : ℝ) (n : ℕ → ℕ), 0 < δ →
      (∀ᶠ k in freeFilter U, n k ≤ cutoffTime c r δ k) →
      (singularSet c U r n).Countable ∧
        singularSet c U r n = frontier (singularComplementComponent c U r n)) ∧
    (∀ δ : ℝ, 0 < δ → (cutoffSingularSet c U r δ).Countable) ∧
    (∀ (l : ℕ → ℕ) (z : ℂ) (ρ : ℝ), l ∈ effectiveTimes c U r →
      (∀ᶠ k in freeFilter U, 1 ≤ l k) → 0 < ρ →
      ¬ HolomorphicConvergesOn (freeFilter U) (fun _ => Metric.ball z ρ)
        (Metric.ball z ρ) (rescaledIterate c r l) id)

end Specs.YeChenExp.M153
