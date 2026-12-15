import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.KModels
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace Geo05.KChord

/-- The cone chord for nonnegative radii and an angle in `[0, π]`. -/
def chord : ℝ → ℝ → ℝ → ℝ :=
  KModels.oppositeLength 0

theorem chord_eq_sqrt (r s θ : ℝ) :
    chord r s θ = Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ) := by
  unfold chord KModels.oppositeLength Specs.Geo05.KModels.oppositeLengthValue
  exact ite_eq_left (show (0 : ℝ) = 0 from rfl)

theorem chord_sq (r s θ : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    chord r s θ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by
  rw [chord_eq_sqrt]
  apply Real.sq_sqrt
  calc
    0 ≤ (r - s) ^ 2 + (2 * r * s) * (1 - Real.cos θ) :=
      add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hr) hs)
        (sub_nonneg.mpr (Real.cos_le_one θ)))
    _ = _ := by ring

@[simp] theorem chord_zero_left (s θ : ℝ) (hs : 0 ≤ s) : chord 0 s θ = s := by
  rw [chord_eq_sqrt]
  simpa using Real.sqrt_sq hs

@[simp] theorem chord_zero_right (r θ : ℝ) (hr : 0 ≤ r) : chord r 0 θ = r := by
  rw [chord_eq_sqrt]
  simpa using Real.sqrt_sq hr

end Geo05.KChord
