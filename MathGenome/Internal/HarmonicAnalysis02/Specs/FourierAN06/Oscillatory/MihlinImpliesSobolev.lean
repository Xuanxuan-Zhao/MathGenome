import MathGenome.Internal.HarmonicAnalysis02.Specs.FourierAN06.Oscillatory.SobolevSymbolData

/-! The classical differentiable symbol condition implies the Sobolev
hypothesis of AN06-D03-12 at the integer Mihlin order. -/

open MeasureTheory
open scoped ENNReal

namespace Specs.FourierAN06.Oscillatory.MihlinImpliesSobolev

open Specs.AN06.Fourier (Euclidean)
open Specs.AN06.Multipliers.Mihlin (IsCutoff SymbolBound order)
open Specs.FourierAN06.Oscillatory.SobolevSymbolData
  (localizedSobolevENormValue symbolSobolevBoundValue)

/-- The comparison is uniform in the symbol, the derivative bound, and every
integer dilation. The constant may depend on the dimension and the fixed cutoff. -/
def mihlin_implies_sobolevType : Prop :=
  ∀ {d : ℕ}, 1 ≤ d → ∀ {χ : Euclidean d → ℝ}, IsCutoff χ →
    (d : ℝ) / 2 < (order d : ℝ) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : Euclidean d → ℂ} {B : ℝ}, SymbolBound m B →
      MemLp m ∞ volume ∧ eLpNormEssSup m volume ≤ ENNReal.ofReal B ∧
      (∀ j : ℤ, localizedSobolevENormValue χ m j (order d : ℝ) ≤ ENNReal.ofReal (C * B)) ∧
      symbolSobolevBoundValue χ m (order d : ℝ) ≤ ENNReal.ofReal ((1 + C) * B) ∧
      symbolSobolevBoundValue χ m (order d : ℝ) < ∞

end Specs.FourierAN06.Oscillatory.MihlinImpliesSobolev
