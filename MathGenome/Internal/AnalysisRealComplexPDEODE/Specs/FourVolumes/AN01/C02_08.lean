import Mathlib.Analysis.Complex.Basic

open Filter Topology

namespace Specs.FourVolumes.AN01

def realSequenceLimitUnique : Prop :=
  ∀ (u : ℕ → ℝ) (a b : ℝ), Tendsto u atTop (𝓝 a) → Tendsto u atTop (𝓝 b) → a = b

def realSequenceLimitAlgebra : Prop :=
  ∀ (u v : ℕ → ℝ) (a b : ℝ), Tendsto u atTop (𝓝 a) → Tendsto v atTop (𝓝 b) →
    Tendsto (fun n => u n + v n) atTop (𝓝 (a + b)) ∧
    Tendsto (fun n => u n * v n) atTop (𝓝 (a * b)) ∧
    (∀ c : ℝ, Tendsto (fun n => c * u n) atTop (𝓝 (c * a))) ∧
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖a‖) ∧
    (b ≠ 0 → (∀ᶠ n in atTop, v n ≠ 0) ∧
      Tendsto (fun n => u n / v n) atTop (𝓝 (a / b)))

def complexSequenceLimitUnique : Prop :=
  ∀ (u : ℕ → ℂ) (a b : ℂ), Tendsto u atTop (𝓝 a) → Tendsto u atTop (𝓝 b) → a = b

def complexSequenceLimitAlgebra : Prop :=
  ∀ (u v : ℕ → ℂ) (a b : ℂ), Tendsto u atTop (𝓝 a) → Tendsto v atTop (𝓝 b) →
    Tendsto (fun n => u n + v n) atTop (𝓝 (a + b)) ∧
    Tendsto (fun n => u n * v n) atTop (𝓝 (a * b)) ∧
    (∀ c : ℂ, Tendsto (fun n => c * u n) atTop (𝓝 (c * a))) ∧
    Tendsto (fun n => ‖u n‖) atTop (𝓝 ‖a‖) ∧
    (b ≠ 0 → (∀ᶠ n in atTop, v n ≠ 0) ∧
      Tendsto (fun n => u n / v n) atTop (𝓝 (a / b)))

def realSequenceLimitOrder : Prop :=
  ∀ (u v : ℕ → ℝ) (a b : ℝ), Tendsto u atTop (𝓝 a) → Tendsto v atTop (𝓝 b) →
    (∀ᶠ n in atTop, u n ≤ v n) → a ≤ b

end Specs.FourVolumes.AN01
