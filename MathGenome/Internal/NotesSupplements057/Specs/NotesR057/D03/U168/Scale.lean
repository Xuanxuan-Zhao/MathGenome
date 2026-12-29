import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch13.PowerSeries

open SingleVariableAnalysis

namespace Specs.NotesR057.D03.U168

/-- R057-D03-168. Scaling of arbitrary coefficients and both endpoint tests. -/
def scale : Prop :=
  ∀ (a : ℕ → ℝ) (c R : ℝ), 0 < R →
    let b := fun n : ℕ => a n / R ^ n
    (∀ n : ℕ, 0 < n → nonnegativeRoot n |b n| = nonnegativeRoot n |a n| / R) ∧
    realPowerSeriesRootGrowth b = realPowerSeriesRootGrowth a / ENNReal.ofReal R ∧
    realPowerSeriesRadius b = ENNReal.ofReal R * realPowerSeriesRadius a ∧
    (∀ n, realPowerSeriesTerm b c (c - R) n = realPowerSeriesTerm a 0 (-1) n) ∧
    (RealPowerSeriesConverges b c (c - R) ↔ RealPowerSeriesConverges a 0 (-1)) ∧
    (RealPowerSeriesAbsolutelyConverges b c (c - R) ↔
      RealPowerSeriesAbsolutelyConverges a 0 (-1)) ∧
    (∀ n, realPowerSeriesTerm b c (c + R) n = realPowerSeriesTerm a 0 1 n) ∧
    (RealPowerSeriesConverges b c (c + R) ↔ RealPowerSeriesConverges a 0 1) ∧
    (RealPowerSeriesAbsolutelyConverges b c (c + R) ↔
      RealPowerSeriesAbsolutelyConverges a 0 1)

end Specs.NotesR057.D03.U168
