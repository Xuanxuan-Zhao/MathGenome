import MathGenome.Internal.ExponentialMapsRigidity.Specs.YeChenExp.Geometry
import Mathlib.Analysis.Real.Pi.Bounds

open Set

namespace Specs.YeChenExp.ArrayMetric

open Geometry (hyperbolicDensity)

/-- The lower bound is uniform over all omissions and all points whose
normalized coordinate belongs to the given compact subset. -/
def hyperbolicDensity_two_omissions_type : Prop :=
  ∀ {K : Set ℂ}, IsCompact K → K ⊆ ({0, 1} : Set ℂ)ᶜ →
    ∃ c : ℝ, 0 < c ∧
      ∀ {U : Set ℂ} {u v z : ℂ}, IsOpen U → u ≠ v → u ∉ U → v ∉ U → z ∈ U →
        (z - u) / (v - u) ∈ K → c / ‖v - u‖ ≤ hyperbolicDensity U z

/-- Omitting an entire vertical array gives a lower bound independent of
the open set, the location of the line, and the vertical offset. -/
def hyperbolicDensity_vertical_array_type : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ {U : Set ℂ} {h α : ℝ}, IsOpen U →
      (∀ n : ℤ, (h : ℂ) + (α + 2 * Real.pi * (n : ℝ) : ℝ) * Complex.I ∉ U) →
      ∀ z ∈ U, c / (1 + |z.re - h|) ≤ hyperbolicDensity U z

end Specs.YeChenExp.ArrayMetric
