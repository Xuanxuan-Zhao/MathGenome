import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.LRecordChart
import MathGenome.Internal.ExponentialMapsRigidity.YeChenExp.Scales

/-! The affine record chart and its local hypotheses in §§24–25. -/

noncomputable section

namespace YeChenExp

abbrev recordChart := Specs.YeChenExp.LRecordChart.recordChart
abbrev recordChartInv := Specs.YeChenExp.LRecordChart.recordChartInv
abbrev recordChartIterate := Specs.YeChenExp.LRecordChart.recordChartIterate
abbrev recordPastPoint := Specs.YeChenExp.LRecordChart.recordPastPoint
abbrev RecordChartBounds := Specs.YeChenExp.LRecordChart.RecordChartBounds
abbrev RecordChartHypotheses := @Specs.YeChenExp.LRecordChart.RecordChartHypotheses

theorem recordChart_leftInverse (r s : ℝ) (w ξ : ℂ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hξ : ξ ≠ 0) :
    Function.LeftInverse (recordChartInv r s w ξ) (recordChart r s w ξ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hunit : (s : ℂ) * ξ ≠ 0 := mul_ne_zero hs' hξ
  intro Z
  change ((r : ℂ) * (w + (s : ℂ) * ξ * Z) / (r : ℂ) - w) / ((s : ℂ) * ξ) = Z
  rw [mul_div_cancel_left₀ _ hr', add_sub_cancel_left, mul_div_cancel_left₀ _ hunit]

theorem recordChart_rightInverse (r s : ℝ) (w ξ : ℂ)
    (hr : r ≠ 0) (hs : s ≠ 0) (hξ : ξ ≠ 0) :
    Function.RightInverse (recordChartInv r s w ξ) (recordChart r s w ξ) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hunit : (s : ℂ) * ξ ≠ 0 := mul_ne_zero hs' hξ
  intro z
  change (r : ℂ) * (w + ((s : ℂ) * ξ) * ((z / (r : ℂ) - w) / ((s : ℂ) * ξ))) = z
  rw [mul_div_cancel₀ _ hunit, add_sub_cancel, mul_div_cancel₀ _ hr']

end YeChenExp
