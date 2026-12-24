import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Basic

open Filter Set Asymptotics
open scoped Topology BigOperators

namespace YeChenII.PetalSpec

/-- The tangent return in the affine coordinate centered at the parabolic point. -/
def TangentReturn (T : ℂ → ℂ) (l : ℕ) (a : ℂ) : Prop :=
  AnalyticAt ℂ T 0 ∧
    (fun z => T z - z - a * z ^ (l + 1)) =O[𝓝 0] (fun z : ℂ => z ^ (l + 2))

noncomputable def coordinate (l : ℕ) (a z : ℂ) : ℂ :=
  -(1 : ℂ) / ((l : ℂ) * a * z ^ l)

def rightHalfPlane (R : ℝ) : Set ℂ := {w | R < w.re}

/-- A holomorphic inverse of the petal coordinate on the entire half-plane. -/
def InverseBranch (l : ℕ) (a : ℂ) (R : ℝ) (Z : ℂ → ℂ) : Prop :=
  AnalyticOnNhd ℂ Z (rightHalfPlane R) ∧
    ∀ w ∈ rightHalfPlane R, coordinate l a (Z w) = w

noncomputable def step (T : ℂ → ℂ) (l : ℕ) (a : ℂ) (Z : ℂ → ℂ) : ℂ → ℂ :=
  coordinate l a ∘ T ∘ Z

def inverse_branch_type : Prop :=
  ∀ (l : ℕ) (a : ℂ) (R : ℝ), 0 < l → a ≠ 0 → 0 < R →
    ∀ w₀ ∈ rightHalfPlane R, ∀ z₀ : ℂ, coordinate l a z₀ = w₀ →
      ∃ Z : ℂ → ℂ, InverseBranch l a R Z ∧ Z w₀ = z₀

/-- Uniform estimates at the punctured germ, expressed with the derivative in
the reciprocal-power coordinate by dividing by the source coordinate derivative. -/
def coordinate_estimates_type : Prop :=
  ∀ (T : ℂ → ℂ) (l : ℕ) (a : ℂ), 0 < l → a ≠ 0 → TangentReturn T l a →
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < δ →
      T z ≠ 0 ∧ AnalyticAt ℂ (coordinate l a ∘ T) z ∧
      ‖coordinate l a (T z) - coordinate l a z - 1‖ ≤
        C * ‖coordinate l a z‖ ^ (-(1 / (l : ℝ))) ∧
      ‖deriv (coordinate l a ∘ T) z / deriv (coordinate l a) z - 1‖ ≤
        C * ‖coordinate l a z‖ ^ (-1 - 1 / (l : ℝ))

def attracting_petals_type : Prop :=
  ∀ (T : ℂ → ℂ) (l : ℕ) (a : ℂ), 0 < l → a ≠ 0 → TangentReturn T l a →
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧
      ∀ (r : ℝ), R ≤ r → ∀ Z : ℂ → ℂ, InverseBranch l a r Z →
        let H := rightHalfPlane r
        let P := Z '' H
        let W := step T l a Z
        IsOpen P ∧ P.Nonempty ∧ MapsTo T P P ∧ AnalyticOnNhd ℂ W H ∧
          (∀ w ∈ H,
            W w ∈ H ∧ T (Z w) = Z (W w) ∧
            w.re + 1 / 2 ≤ (W w).re ∧
            ‖W w - w - 1‖ ≤ C * ‖w‖ ^ (-(1 / (l : ℝ))) ∧
            ‖deriv W w - 1‖ ≤ C * ‖w‖ ^ (-1 - 1 / (l : ℝ))) ∧
          (∀ w ∈ H, ∃ M : ℝ, ∀ n : ℕ,
            ‖∏ j ∈ Finset.range n, deriv W ((W^[j]) w)‖ ≤ M) ∧
          (∀ z ∈ P, Tendsto (fun n : ℕ => (T^[n]) z) atTop (𝓝 0))

end YeChenII.PetalSpec
