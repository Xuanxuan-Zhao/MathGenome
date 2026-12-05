import MathGenome.Internal.HarmonicAnalysis01.Specs.AN06.Oscillation.NonstationaryBound
import Mathlib.Analysis.Asymptotics.Defs

namespace Specs.AN06.Oscillation

open Asymptotics Filter Set _root_.AN06.Oscillation.NonstationaryBound
open scoped ContDiff

/-- Nonstationary phase on a compact interval. For a singleton the integral
vanishes and the within-interval derivative is immaterial. In the smooth case
the amplitude is extended by zero and the phase is smooth on the interior. -/
def nonstationaryPhase_type : Prop :=
  (∀ (a b : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ) (μ freq : ℝ),
    a ≤ b →
    ContDiffOn ℝ 2 φ (Icc a b) →
    ContDiffOn ℝ 1 u (Icc a b) →
    0 < μ →
    (a < b → ∀ t ∈ Icc a b, μ ≤ |derivWithin φ (Icc a b) t|) →
    freq ≠ 0 →
    (‖∫ t in a..b, Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ)) * u t‖ ≤
      bound φ u a b μ freq) ∧
    ((MonotoneOn (derivWithin φ (Icc a b)) (Icc a b) ∨
        AntitoneOn (derivWithin φ (Icc a b)) (Icc a b)) →
      bound φ u a b μ freq ≤
        (3 * intervalSupNorm u a b + (∫ t in a..b, ‖derivWithin u (Icc a b) t‖)) /
          (|freq| * μ))) ∧
  (∀ (a b : ℝ) (φ : ℝ → ℝ) (u : ℝ → ℂ),
    a ≤ b →
    ContDiffOn ℝ ∞ φ (Ioo a b) →
    ContDiffOn ℝ ∞ u (Ioo a b) →
    HasCompactSupport u →
    tsupport u ⊆ {t ∈ Ioo a b | deriv φ t ≠ 0} →
    ∀ N : ℕ, 1 ≤ N →
      (fun freq : ℝ => ∫ t in a..b, Complex.exp (Complex.I * (freq : ℂ) * (φ t : ℂ)) * u t)
        =O[comap (abs : ℝ → ℝ) atTop] (fun freq => (|freq| ^ N)⁻¹))

end Specs.AN06.Oscillation
