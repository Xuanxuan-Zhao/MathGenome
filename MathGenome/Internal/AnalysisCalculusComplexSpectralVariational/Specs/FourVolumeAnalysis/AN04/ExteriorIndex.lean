import Mathlib.MeasureTheory.Integral.CircleIntegral

namespace Specs.FourVolumeAnalysis.AN04.ExteriorIndex

def nonnegative_type : Prop :=
  ∀ (g : ℂ → ℂ) (b : ℕ → ℂ),
    DifferentiableOn ℂ g {z | 1 < ‖z‖} →
    Set.InjOn g {z | 1 < ‖z‖} →
    (∀ z : ℂ, 1 < ‖z‖ →
      HasSum (fun n : ℕ => b (n+1) / z^(n+1)) (g z - (z + b 0))) →
    ∀ (r : ℝ), 1 < r → ∀ a : ℂ,
      let w := fun t => g (circleMap 0 r t)
      a ∉ w '' Set.Icc 0 (2 * Real.pi) →
      ∃ n : ℕ, (∫ t in (0 : ℝ)..2 * Real.pi, deriv w t / (w t - a)) /
        (2 * Real.pi * Complex.I : ℂ) = (n : ℂ)

end Specs.FourVolumeAnalysis.AN04.ExteriorIndex
