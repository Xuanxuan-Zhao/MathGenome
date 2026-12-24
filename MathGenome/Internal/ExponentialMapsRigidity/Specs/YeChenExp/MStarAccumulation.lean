import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

noncomputable section

open Filter
open scoped ENNReal Topology

namespace Specs.YeChenExp.MStarAccumulation

open Exp Limits Scales MSingularSet

/-- Uniform bounds on the first entries at each positive multiple of the scale, and
their consequences for the candidate singular set. -/
def singularCandidateSet_accumulation_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ) (U : FreeUltrafilter) (r : ℕ → ℝ),
    MRegime.MRegime c μ → IsScale U r →
    (∃ κ : ℝ, 0 < κ ∧ ∀ M : ℝ, 0 < M →
      ∃ (j : ℕ → ℕ) (z : ℂ),
        (∀ᶠ n in freeFilter U,
          1 ≤ j n ∧
          (∀ k : ℕ, k < j n → ENNReal.ofReal (M * r n) < b c k) ∧
          κ * M * r n ≤ (b c (j n)).toReal ∧
          (b c (j n)).toReal = ‖a c (j n)‖ ∧
          ‖a c (j n)‖ ≤ M * r n) ∧
        Tendsto (rescaledOrbit c r j) (freeFilter U) (𝓝 z) ∧
        κ * M ≤ ‖z‖ ∧ ‖z‖ ≤ M ∧
        (∀ δ : PositiveRational, (δ.1 : ℝ) < κ * M → z ∈ cutoffSingularSet c U r δ)) ∧
    ¬ Bornology.IsBounded (singularCandidateSet c U r) ∧
    AccPt (0 : ℂ) (𝓟 (singularCandidateSet c U r))

end Specs.YeChenExp.MStarAccumulation
