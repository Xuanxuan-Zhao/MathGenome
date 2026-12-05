import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Hardy.RealHardyDefinitions

noncomputable section

open scoped ENNReal ContDiff

namespace Specs.FourierAN06.Hardy.LocalizedTests

open RealHardyDefinitions
open ExpandedFA.PartIV.HardyMaximalSpec (coordinatePartial)

/-- The localized test estimate from Lemma 14.1. Smooth tests on the given ball
are evaluated via their canonical Schwartz realization. -/
def LocalizedTestBound : Prop :=
  ∀ (d N : ℕ), 0 < d → ∀ (C : ℝ), 0 < C →
    ∃ K : ℝ, 0 < K ∧
      ∀ (f : Tempered d) (ℓ : ℝ), 0 < ℓ → ∀ (c : Euclidean d) (A : ℝ), 0 ≤ A →
        ∀ (v : Euclidean d → ℂ) (hv : ContDiff ℝ ∞ v)
          (hs : tsupport v ⊆ Metric.closedBall c (C * ℓ)),
          (∀ k ≤ N, ∀ (β : Fin k → Fin d) (z : Euclidean d),
            ‖coordinatePartial β v z‖ ≤ A * (ℓ ^ k)⁻¹) →
          ∀ x : Euclidean d, dist x c ≤ C * ℓ →
            let hc : HasCompactSupport v :=
              (isCompact_closedBall c (C * ℓ)).of_isClosed_subset (isClosed_tsupport v) hs
            ‖pairing f (hc.toSchwartzMap hv)‖ₑ ≤
              ENNReal.ofReal (K * A * ℓ ^ d) * grandMaximal N f x

end Specs.FourierAN06.Hardy.LocalizedTests
