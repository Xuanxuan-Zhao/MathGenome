import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace LocalUniformity.Width

noncomputable def delta : ℝ := WidthSpec.delta

noncomputable def rho0 : ℝ → ℝ := WidthSpec.rho0

theorem rho0_pos (Δ : ℝ) (hΔ : 0 < Δ) : 0 < rho0 Δ := by
  change 0 < min (Δ / 2) (1 / 16)
  exact lt_min (div_pos hΔ (by norm_num)) (by norm_num)

theorem rho0_at_delta : rho0 delta = 1 / 96 := by
  unfold rho0 delta WidthSpec.rho0 WidthSpec.delta
  rw [min_eq_left (by norm_num : (1 : ℝ) / 48 / 2 ≤ 1 / 16)]
  norm_num

theorem disk_subset_halfPlane (t : ℝ) :
    Metric.closedBall ((2 : ℂ) + (t : ℂ) * Complex.I) (1 + 3 * rho0 delta / 2) ⊆
      {s : ℂ | 1 - delta < s.re} := by
  intro s hs
  have hnorm := mem_closedBall_iff_norm'.mp hs
  rw [rho0_at_delta] at hnorm
  have hre : 2 - s.re ≤ ‖(2 : ℂ) + (t : ℂ) * Complex.I - s‖ := by
    simpa using Complex.re_le_norm ((2 : ℂ) + (t : ℂ) * Complex.I - s)
  have hleft : 1 - 1 / 64 ≤ s.re := by
    linarith
  change 1 - delta < s.re
  unfold delta WidthSpec.delta
  exact lt_of_lt_of_le (by norm_num) hleft

end LocalUniformity.Width
