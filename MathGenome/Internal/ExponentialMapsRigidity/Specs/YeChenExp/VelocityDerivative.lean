import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.WeakData
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

noncomputable section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Specs.YeChenExp.VelocityDerivative

def velocityCircleAverage (V : ℂ → ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  (∫ θ in (0 : ℝ)..2 * Real.pi,
    Complex.exp ((θ : ℂ) * Complex.I) *
      V (z + (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) /
    (((2 * Real.pi) * r : ℝ) : ℂ)

abbrev velocityCircleAverage_type := (ℂ → ℂ) → ℝ → ℂ → ℂ

def velocityCircleAverage_bound_type : Prop :=
  ∀ (V : ℂ → ℂ) (C : ℝ), Continuous V → 0 ≤ C →
    (∀ b c d : ℂ, 0 < ‖c - b‖ → ‖d - b‖ = ‖c - b‖ →
      ‖(V d - V b) / (d - b) - (V c - V b) / (c - b)‖ ≤ C) →
    ∀ (z : ℂ) (r : ℝ), 0 < r → ‖velocityCircleAverage V r z‖ ≤ C

def velocityCircleAverage_tendsto_type : Prop :=
  ∀ (V φ : ℂ → ℂ), Continuous V → WeakData.IsWeakTest Set.univ φ →
    Tendsto (fun r => ∫ z, velocityCircleAverage V r z * φ z ∂Base.planeArea)
      (𝓝[>] (0 : ℝ))
      (𝓝 (-(∫ z, V z * WeakData.wirtingerBar
        ((fderiv ℝ φ z) 1) ((fderiv ℝ φ z) Complex.I) ∂Base.planeArea)))

def velocity_hasWeakDbar_type : Prop :=
  ∀ (V : ℂ → ℂ) (C : ℝ), Continuous V → 0 ≤ C →
    (∀ b c d : ℂ, 0 < ‖c - b‖ → ‖d - b‖ = ‖c - b‖ →
      ‖(V d - V b) / (d - b) - (V c - V b) / (c - b)‖ ≤ C) →
    ∃ ν : ℂ → ℂ, MemLp ν ∞ Base.planeArea ∧
      (∀ᵐ z ∂Base.planeArea, ‖ν z‖ ≤ C) ∧ WeakData.HasWeakDbarOn Set.univ V ν

end Specs.YeChenExp.VelocityDerivative
