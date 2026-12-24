import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MRegime
import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MSingularSet

open Filter

namespace Specs.YeChenExp.MStarBound

open CPuzzleDef Exp Limits MRegime MRescale MSingularSet Scales

/-- Equation (16.1). The rational-cutoff union with zero adjoined is countable.
For any puzzle boundary, the two cutoff bounds have constants independent of
the cutoff, the scale sequence, and the base depth. -/
def singular_candidate_set_countable_and_cutoff_bound_type : Prop :=
  ∀ (c : ℂ) (μ : ℂ → ℂ), MRegime c μ →
    (∀ (U : FreeUltrafilter) (r : ℕ → ℝ), IsScale U r →
      (singularCandidateSet c U r).Countable) ∧
    (∀ (Γ : Set ℂ), PuzzleBoundary c Γ →
      ∃ A C : ℝ, 0 < A ∧ 0 < C ∧
        ∀ (U : FreeUltrafilter) (r : ℕ → ℝ), IsScale U r →
          ∀ δ : ℝ, 0 < δ →
            ∀ᶠ n in freeFilter U,
              let N := cutoffTime c r δ n
              1 ≤ N ∧ (∀ m : ℕ, centralRadius c Γ (m + N) ≤ A * (b c N).toReal) ∧
                (b c N).toReal ≤ C * δ * r n)

end Specs.YeChenExp.MStarBound
