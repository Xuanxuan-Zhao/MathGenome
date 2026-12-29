import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.HausdorffData
import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.OpenBallVolumes
import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.ImageEstimate

open MeasureTheory
open scoped ENNReal NNReal

namespace A056

theorem c_pos (s : ℝ) : 0 < c s := by
  unfold c
  split
  · exact ENNReal.div_pos (ω_pos _).ne' (ENNReal.pow_ne_top (by simp))
  · exact one_pos

theorem c_lt_top (s : ℝ) : c s < ∞ := by
  unfold c
  split
  · exact ENNReal.div_lt_top (ω_lt_top _).ne (pow_ne_zero _ (by simp))
  · exact ENNReal.one_lt_top

variable {X Y : Type*} [EMetricSpace X] [EMetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
  {f : X → Y} {A : Set X} {L α : ℝ≥0} {s : ℝ}

theorem H_image_le_holder (hf : HolderOnWith L α f A) (hα : 0 < α) (hs : 0 ≤ s) :
    H (s / α) (f '' A) ≤ c (s / α) / c s * (L : ℝ≥0∞) ^ (s / (α : ℝ)) * H s A := by
  have ha : 0 < (α : ℝ) := hα
  have h := hf.hausdorffMeasure_image_le hα (div_nonneg hs ha.le)
  rw [mul_div_cancel₀ _ ha.ne'] at h
  simp only [H, Measure.smul_apply, smul_eq_mul]
  refine (mul_le_mul_right h (c (s / α))).trans_eq ?_
  -- Cancel only the finite, positive normalization, even when the mass is infinite.
  rw [mul_mul_mul_comm (c (s / α) / c s), ENNReal.div_mul_cancel (c_pos s).ne' (c_lt_top s).ne]

theorem H_image_le_lipschitz (hf : LipschitzOnWith L f A) (hs : 0 ≤ s) :
    H s (f '' A) ≤ (L : ℝ≥0∞) ^ s * H s A := by
  simp only [H, Measure.smul_apply, smul_eq_mul]
  rw [mul_left_comm ((L : ℝ≥0∞) ^ s)]
  exact mul_le_mul_right (hf.hausdorffMeasure_image_le hs) (c s)

end A056
