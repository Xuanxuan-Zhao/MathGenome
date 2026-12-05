import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.NonstationaryBound
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Set
open scoped Interval

namespace Specs.AN06.Oscillation

open _root_.AN06.Oscillation.NonstationaryBound

/-- AN06-D03-02. The constant depends only on the derivative order.
The lower bound is imposed on the whole closed interval when it is nondegenerate.
On a singleton the integral vanishes, regardless of the convention for derivatives. -/
def van_der_corput_type : Prop :=
  ∀ (k : ℕ), 2 ≤ k →
    ∃ C : ℝ, 0 < C ∧
      ∀ (a b : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (μ freq : ℝ),
        a ≤ b →
        ContDiffOn ℝ k φ (Icc a b) →
        ContDiffOn ℝ 1 u (Icc a b) →
        0 < μ →
        (a < b → ∀ t ∈ Icc a b, μ ≤ |iteratedDerivWithin k φ (Icc a b) t|) →
        freq ≠ 0 →
        ‖∫ t in a..b, Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ)) * u t‖ ≤
          C * (|freq| * μ) ^ (-(1 / (k : ℝ))) *
            (intervalSupNorm u a b + (∫ t in a..b, ‖derivWithin u (Icc a b) t‖))

end Specs.AN06.Oscillation
