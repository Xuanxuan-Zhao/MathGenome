import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic

open Set

namespace Specs.FourVolumes.AN01

def newtonInvariantInterval : Prop :=
  ∀ (f : ℝ → ℝ) (r ρ m L : ℝ) (U : Set ℝ),
    0 < ρ → IsOpen U → Icc (r - ρ) (r + ρ) ⊆ U →
    ContDiffOn ℝ 2 f U → f r = 0 → 0 < m →
    (∀ t ∈ Icc (r - ρ) (r + ρ), m ≤ |deriv f t|) →
    (∀ t ∈ Icc (r - ρ) (r + ρ), |deriv (deriv f) t| ≤ L) →
    L * ρ / (2 * m) < 1 →
    (∀ x₀ ∈ Icc (r - ρ) (r + ρ),
      let x := fun k : ℕ => (fun t => t - f t / deriv f t)^[k] x₀
      ∀ k : ℕ, x k ∈ Icc (r - ρ) (r + ρ) ∧
        deriv f (x k) ≠ 0 ∧
        x (k + 1) = x k - f (x k) / deriv f (x k) ∧
        |x (k + 1) - r| ≤ L / (2 * m) * |x k - r| ^ 2 ∧
        |x k - r| ≤ (L * ρ / (2 * m)) ^ k * |x₀ - r|) ∧
    (∀ t ∈ Icc (r - ρ) (r + ρ), f t = 0 → t = r)

end Specs.FourVolumes.AN01
