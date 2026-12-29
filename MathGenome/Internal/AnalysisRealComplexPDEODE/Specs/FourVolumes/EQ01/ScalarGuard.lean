import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.Basic

open Filter Topology
namespace FourVolumes.EQ01.ScalarGuard.Spec

/-- The scalar majorant is chosen before any system with these parameters.
Its ordinary Taylor coefficients include the factorial denominator. -/
def guardType : Prop :=
  ∀ (M R : ℝ) (N d : ℕ), 0 < M → 0 < R →
    ∃ (L : ℝ) (w : ℝ → ℝ), 1 ≤ L ∧ w 0 = 0 ∧ AnalyticAt ℝ w 0 ∧
      (∀ n : ℕ, 0 ≤ iteratedDeriv n w 0 / (n.factorial : ℝ)) ∧
      N * (d : ℝ) * deriv w 0 < R ∧
      ∀ᶠ s in 𝓝 (0 : ℝ),
        0 < 1 - (s + N * w s + N * (d : ℝ) * deriv w s) / R ∧
        L * deriv w s = M / (1 - (s + N * w s + N * (d : ℝ) * deriv w s) / R)

end FourVolumes.EQ01.ScalarGuard.Spec
