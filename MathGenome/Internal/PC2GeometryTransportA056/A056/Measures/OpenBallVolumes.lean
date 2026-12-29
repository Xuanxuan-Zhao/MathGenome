import MathGenome.Internal.PC2GeometryTransportA056.A056.Measures.EuclideanData
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

open MeasureTheory Metric
open scoped ENNReal

namespace A056

theorem ω_pos (d : ℕ) : 0 < ω d :=
  measure_ball_pos (euclideanVolume d) 0 one_pos

theorem ω_lt_top (d : ℕ) : ω d < ∞ :=
  measure_ball_lt_top

theorem lebesgueVolume_ball {d : ℕ} (x : E d) {r : ℝ} (hr : 0 < r) :
    lebesgueVolume d (ball x r : Set (E d)) = ω d * ENNReal.ofReal r ^ d := by
  rw [lebesgueVolume_apply, Measure.addHaar_ball_of_pos _ x hr,
    finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr.le, mul_comm, ω]

theorem lebesgueVolume_closedBall {d : ℕ} (x : E d) {r : ℝ} (hr : 0 ≤ r) :
    lebesgueVolume d (closedBall x r : Set (E d)) = ω d * ENNReal.ofReal r ^ d := by
  rw [lebesgueVolume_apply, Measure.addHaar_closedBall _ x hr,
    finrank_euclideanSpace_fin, ENNReal.ofReal_pow hr, mul_comm, ω]

theorem lebesgueVolume_unitBalls {d : ℕ} (x : E d) :
    lebesgueVolume d (ball x 1 : Set (E d)) = ω d ∧
    lebesgueVolume d (closedBall x 1 : Set (E d)) = ω d := by
  rw [lebesgueVolume_ball x one_pos, lebesgueVolume_closedBall x zero_le_one]
  simp

theorem lebesgueVolume_sphere {d : ℕ} (x : E d) {r : ℝ} (hr : 0 < r) :
    lebesgueVolume d (sphere x r : Set (E d)) = 0 := by
  rw [lebesgueVolume_apply, Measure.addHaar_sphere_of_ne_zero _ x hr.ne']

theorem balls_radius_zero {d : ℕ} (x : E d) :
    ball x 0 = ∅ ∧ closedBall x 0 = {x} ∧
    lebesgueVolume d (ball x 0 : Set (E d)) = 0 ∧
    lebesgueVolume d (closedBall x 0 : Set (E d)) = if d = 0 then 1 else 0 := by
  rw [lebesgueVolume_closedBall x le_rfl, lebesgueVolume_apply, ball_zero, closedBall_zero, measure_empty]
  cases d <;> simp

end A056
