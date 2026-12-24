import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.CLossDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open Set Filter
open scoped Topology

namespace Specs.YeChenExp.CLoss

open Base (unitDisk)
open CLossDef

def infiniteLoss_log_type : Prop :=
  ∀ t : ℝ, 0 < t → infiniteLoss t = Real.log (Real.sinh t / t)

def exponentialModel_loss_type : Prop :=
  ∀ w ∈ rightHalfPlane,
    let y := exponentialModel w
    let u := -Real.log ‖y‖
    y ≠ 0 ∧ 0 < u ∧ u = w.re ∧
      hyperbolicDeriv rightHalfPlane unitDisk exponentialModel w = B u ∧
      -Real.log (hyperbolicDeriv rightHalfPlane unitDisk exponentialModel w) = infiniteLoss u

def powerModel_loss_type : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ x ∈ unitDisk, powerModel m x ≠ 0 →
    let u := -Real.log ‖powerModel m x‖
    0 < u ∧ u = (m : ℝ) * (-Real.log ‖x‖) ∧
      -Real.log (hyperbolicDeriv unitDisk unitDisk (powerModel m) x) = finiteLoss m u

def finiteLoss_two_type : Prop :=
  (∀ u : ℝ, 0 < u → finiteLoss 2 u = Real.log (Real.cosh (u / 2))) ∧
  (∀ s : ℝ, 0 < s → finiteLoss 2 (2 * s) = Real.log (Real.cosh s))

def finiteLoss_bounds_type : Prop :=
  ∀ (m : ℕ), 2 ≤ m → ∀ u : ℝ, 0 < u →
    infiniteLoss u / 2 ≤ finiteLoss 2 u ∧
    finiteLoss 2 u ≤ finiteLoss m u ∧ finiteLoss m u ≤ infiniteLoss u

def finiteLoss_mono_type : Prop :=
  ∀ {m n : ℕ}, 2 ≤ m → m ≤ n → ∀ u : ℝ, 0 < u → finiteLoss m u ≤ finiteLoss n u

def loss_taylor_uniform_type : Prop :=
  ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ t : ℝ, |t| ≤ δ →
    |infiniteLoss t - t ^ 2 / 6| ≤ C * t ^ 4 ∧
    ∀ (m : ℕ), 2 ≤ m →
      |finiteLoss m t - (1 - ((m : ℝ)⁻¹) ^ 2) * t ^ 2 / 6| ≤ C * t ^ 4

def H_hasDerivAt_pos_type : Prop :=
  ∀ t : ℝ, 0 < t →
    HasDerivAt H (Real.cosh t / Real.sinh t - 1 / t) t ∧
    0 < Real.cosh t / Real.sinh t - 1 / t

def H_deriv_X_limit_type : Prop :=
  Tendsto (fun t => deriv H t / deriv X t) (𝓝[>] 0) (𝓝 (2 / 3))

def H_deriv_X_pos_on_type : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ c : ℝ, 0 < c ∧
    ∀ t ∈ Icc 0 M, c ≤ if t = 0 then 2 / 3 else deriv H t / deriv X t

def H_quadratic_on_type : Prop :=
  ∀ M : ℝ, 0 ≤ M → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ t ∈ Icc 0 M, c * t ^ 2 ≤ H t ∧ H t ≤ C * t ^ 2

end Specs.YeChenExp.CLoss
