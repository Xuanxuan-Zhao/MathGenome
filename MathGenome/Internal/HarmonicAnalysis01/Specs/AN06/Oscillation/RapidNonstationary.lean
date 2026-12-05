import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

namespace Specs.AN06.Oscillation

open Set
open scoped ContDiff

/-- Rapid nonstationary phase on a finite interval. The amplitude is represented
on the real line by its zero extension. Smoothness of the phase and amplitude is
only required on the interior, and the derivative need only be nonzero on the
closed support of the amplitude. -/
def RapidNonstationary : Prop :=
  ∀ (a b : ℝ), a ≤ b →
    ∀ (φ : ℝ → ℝ) (u : ℝ → ℂ),
      ContDiffOn ℝ ∞ φ (Ioo a b) →
      ContDiffOn ℝ ∞ u (Ioo a b) →
      HasCompactSupport u →
      tsupport u ⊆ {t ∈ Ioo a b | deriv φ t ≠ 0} →
      ∀ N : ℕ, 1 ≤ N →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ lam : ℝ, lam ≠ 0 →
          ‖∫ t in a..b, Complex.exp ((↑(lam * φ t) : ℂ) * Complex.I) * u t‖ ≤
            C / |lam| ^ N

end Specs.AN06.Oscillation
