import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Base

namespace Specs.YeChenExp.Koebe

open Base (disk unitDisk UnivalentOn)

def koebe_preSchwarzian_type : Prop :=
  ∀ (f : ℂ → ℂ), UnivalentOn unitDisk f → ∀ z ∈ unitDisk,
    ‖(1 - (‖z‖ : ℂ) ^ 2) * deriv (deriv f) z / (2 * deriv f z) -
      (starRingEnd ℂ) z‖ ≤ 2

def koebe_distortion_type : Prop :=
  ∀ (f : ℂ → ℂ), UnivalentOn unitDisk f → f 0 = 0 → deriv f 0 = 1 →
    ∀ z ∈ unitDisk,
      (1 - ‖z‖) / (1 + ‖z‖) ^ 3 ≤ ‖deriv f z‖ ∧
        ‖deriv f z‖ ≤ (1 + ‖z‖) / (1 - ‖z‖) ^ 3

def koebe_growth_type : Prop :=
  ∀ (f : ℂ → ℂ), UnivalentOn unitDisk f → f 0 = 0 → deriv f 0 = 1 →
    ∀ z ∈ unitDisk,
      ‖z‖ / (1 + ‖z‖) ^ 2 ≤ ‖f z‖ ∧ ‖f z‖ ≤ ‖z‖ / (1 - ‖z‖) ^ 2

def koebe_twoPoint_type : Prop :=
  ∀ q : ℝ, 0 ≤ q → q < 1 →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ (f : ℂ → ℂ) (a : ℂ) (R : ℝ), 0 < R → UnivalentOn (disk a R) f →
        ∀ z ∈ Metric.closedBall a (q * R), ∀ w ∈ Metric.closedBall a (q * R),
          (c * ‖deriv f z‖ ≤ ‖deriv f w‖ ∧ ‖deriv f w‖ ≤ C * ‖deriv f z‖) ∧
          (z ≠ w →
            c * ‖deriv f z‖ ≤ ‖(f w - f z) / (w - z)‖ ∧
            ‖(f w - f z) / (w - z)‖ ≤ C * ‖deriv f z‖)

def koebe_halfDiskQuotients_type : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (f : ℂ → ℂ) (a : ℂ) (R : ℝ), 0 < R → UnivalentOn (disk a R) f →
      ∀ z ∈ Metric.closedBall a (R / 2), ∀ w ∈ Metric.closedBall a (R / 2),
        ‖deriv f w / deriv f z - 1‖ ≤ C * (‖w - z‖ / R) ∧
        (z ≠ w → ‖((f w - f z) / (w - z)) / deriv f z - 1‖ ≤ C * (‖w - z‖ / R))

end Specs.YeChenExp.Koebe
