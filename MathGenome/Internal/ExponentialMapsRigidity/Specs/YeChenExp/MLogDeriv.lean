import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry

open Set
open scoped ENNReal

namespace Specs.YeChenExp.MLogDeriv

open Base (UnivalentOn)
open Geometry (conformalRadius hyperbolicDensity hyperbolicLength PiecewiseC1)

/-- The logarithmic derivative bound on a proper simply connected plane domain. -/
def logDeriv_bound_type : Prop :=
  ∀ {U : Set ℂ} {g : ℂ → ℂ} {z : ℂ}, IsSimplyConnected U → U ≠ univ →
    UnivalentOn U g → 0 ∉ g '' U → z ∈ U →
    ‖deriv g z / g z‖ ≤ 4 / conformalRadius U z ∧
      4 / conformalRadius U z = 2 * hyperbolicDensity U z

/-- The total endpoint change in log modulus is bounded by twice the path length. -/
def logModulus_path_bound_type : Prop :=
  ∀ {U : Set ℂ} {g : ℂ → ℂ} {x y : ℂ} (γ : Path x y),
    IsSimplyConnected U → U ≠ univ → UnivalentOn U g → 0 ∉ g '' U →
    range γ ⊆ U → PiecewiseC1 γ →
    ENNReal.ofReal |Real.log ‖g y‖ - Real.log ‖g x‖| ≤ 2 * hyperbolicLength U γ

/-- A finite upper bound on length bounds the modulus ratio in both directions. -/
def modulusRatio_path_bounds_type : Prop :=
  ∀ {U : Set ℂ} {g : ℂ → ℂ} {x y : ℂ} (γ : Path x y) {L : ℝ},
    IsSimplyConnected U → U ≠ univ → UnivalentOn U g → 0 ∉ g '' U →
    range γ ⊆ U → PiecewiseC1 γ → 0 ≤ L → hyperbolicLength U γ ≤ ENNReal.ofReal L →
    Real.exp (-2 * L) ≤ ‖g y‖ / ‖g x‖ ∧ ‖g y‖ / ‖g x‖ ≤ Real.exp (2 * L)

/-- The small-length estimate is uniform even when domains and maps vary. -/
def modulusRatio_uniform_type : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ {U : Set ℂ} {g : ℂ → ℂ} {x y : ℂ} (γ : Path x y),
      IsSimplyConnected U → U ≠ univ → UnivalentOn U g → 0 ∉ g '' U →
      range γ ⊆ U → PiecewiseC1 γ → hyperbolicLength U γ ≤ ENNReal.ofReal δ →
      |‖g y‖ / ‖g x‖ - 1| < ε

end Specs.YeChenExp.MLogDeriv
