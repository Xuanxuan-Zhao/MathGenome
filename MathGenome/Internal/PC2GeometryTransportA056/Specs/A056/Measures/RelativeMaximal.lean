import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData

noncomputable section
open MeasureTheory Metric Set
open scoped ENNReal

namespace A056

/-- Relative maximal function with open balls of radius at most one.
The empty supremum in ℝ≥0∞ is zero. -/
def relativeMaximal {d : ℕ} (μ ν : Measure (E d)) (x : E d) : ℝ≥0∞ :=
  ⨆ r : ℝ, ⨆ (_ : 0 < r ∧ r ≤ 1 ∧ 0 < μ (ball x r)), ν (ball x r) / μ (ball x r)

namespace RelativeMaximalSpec

def maximalType := ∀ {d : ℕ}, Measure (E d) → Measure (E d) → E d → ℝ≥0∞
def maximalValue : maximalType := fun {_} μ ν x =>
  ⨆ r : ℝ, ⨆ (_ : 0 < r ∧ r ≤ 1 ∧ 0 < μ (ball x r)), ν (ball x r) / μ (ball x r)

def measurable_relativeMaximal : Prop :=
  ∀ {d : ℕ} (μ ν : Measure (E d)) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν],
    Measurable (relativeMaximal μ ν)

def relativeMaximal_weak : Prop :=
  ∀ d : ℕ, ∃ N : ℕ, ∀ (μ ν : Measure (E d))
    [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν] (t : ℝ), 0 < t →
    μ {x | ENNReal.ofReal t < relativeMaximal μ ν x} ≤
      N * ν univ / ENNReal.ofReal t

end RelativeMaximalSpec
end A056
