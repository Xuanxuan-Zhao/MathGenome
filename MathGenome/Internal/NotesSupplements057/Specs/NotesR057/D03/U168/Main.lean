import MathGenome.Internal.SingleVariableAnalysis.SingleVariableAnalysis.Ch13.PowerSeries

open SingleVariableAnalysis

namespace Specs.NotesR057.D03.U168

/-- R057-D03-168. The four series centered at c, tested at left and right. -/
def fourSeries (c R left right : ℝ) : Prop :=
  let g := fun n : ℕ => 1 / R ^ n
  let h := fun n : ℕ => (1 / (n : ℝ)) / R ^ n
  let s := fun n : ℕ => (1 / (n : ℝ) ^ 2) / R ^ n
  let f := fun n : ℕ => ((-1 : ℝ) ^ n / (n : ℝ)) / R ^ n
  (realPowerSeriesRadius g = ENNReal.ofReal R ∧
    ¬ RealPowerSeriesConverges g c left ∧ ¬ RealPowerSeriesConverges g c right) ∧
  (h 0 = 0 ∧ realPowerSeriesRadius h = ENNReal.ofReal R ∧
    RealPowerSeriesConverges h c left ∧ ¬ RealPowerSeriesAbsolutelyConverges h c left ∧
    ¬ RealPowerSeriesConverges h c right) ∧
  (s 0 = 0 ∧ realPowerSeriesRadius s = ENNReal.ofReal R ∧
    RealPowerSeriesAbsolutelyConverges s c left ∧
    RealPowerSeriesAbsolutelyConverges s c right) ∧
  (f 0 = 0 ∧ realPowerSeriesRadius f = ENNReal.ofReal R ∧
    ¬ RealPowerSeriesConverges f c left ∧ RealPowerSeriesConverges f c right ∧
    ¬ RealPowerSeriesAbsolutelyConverges f c right)

def scaledEndpoints : Prop :=
  ∀ c R : ℝ, 0 < R → fourSeries c R (c - R) (c + R)

def endpointsTwoThree : Prop := fourSeries 2 3 (-1) 5

end Specs.NotesR057.D03.U168
