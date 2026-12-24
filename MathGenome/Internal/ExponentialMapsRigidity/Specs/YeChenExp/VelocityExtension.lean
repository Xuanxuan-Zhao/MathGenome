import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.MotionQuotients
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Metric

namespace Specs.YeChenExp.VelocityExtension

open Specs.YeChenExp.MotionQuotients

/-- Quantitative continuous extension of the parameter velocity of the periodic motion. -/
def motionVelocity_extension_type : Prop :=
  ∀ (a : ℂ) (r : ℝ) (param₀ : ℂ) (h : ℂ → ℂ → ℂ),
    param₀ ∈ ball a r → param₀ ≠ 0 →
    (∀ n z, Exp.PeriodicPoint param₀ n z → Exp.Repelling param₀ n z) →
    IsPeriodicMotion (ball a r) param₀ h →
    let P := periodicLocus param₀
    let v := motionVelocity h param₀
    (∀ R : ℝ, ∃ B : ℝ, 0 < B ∧ ∀ z ∈ P, ‖z‖ ≤ R → ‖v z‖ ≤ B) ∧
    ∃ V : ℂ → ℂ, Continuous V ∧ Set.EqOn V v P ∧
      (∀ R : ℝ, ∃ A : ℝ, 0 < A ∧
        ∀ x y : ℂ, ‖x‖ ≤ R → ‖y‖ ≤ R → 0 < ‖y - x‖ → ‖y - x‖ < 1 →
          ‖V y - V x‖ ≤ A * ‖y - x‖ * (1 + |Real.log ‖y - x‖|)) ∧
      (∃ A R : ℝ, 0 < A ∧ 1 < R ∧
        ∀ z : ℂ, R ≤ ‖z‖ → ‖V z‖ ≤ A * ‖z‖ * Real.log ‖z‖) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ b c d : ℂ, 0 < ‖c - b‖ → ‖d - b‖ = ‖c - b‖ →
        ‖(V d - V b) / (d - b) - (V c - V b) / (c - b)‖ ≤ C)

end Specs.YeChenExp.VelocityExtension
