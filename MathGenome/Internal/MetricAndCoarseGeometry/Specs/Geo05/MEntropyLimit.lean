import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MEntropy
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Semicontinuity.Basic

open MeasureTheory Filter
open scoped Topology

namespace Specs.Geo05

universe u

/-- The infimum over strictly positive continuous tests on a compact metric space.
On a compact space pointwise strict positivity gives a positive minimum. -/
def PowerEntropyInfimum : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : ℝ), 0 < p → p < 1 → ∀ μ m : ProbabilityMeasure X,
    powerEntropy p (μ : Measure X) m =
      ⨅ h : {h : C(X, ℝ) // ∀ x, 0 < h x}, powerEntropyTest p (h.val : X → ℝ) (μ : Measure X) m

/-- Joint upper semicontinuity in the product of the narrow topologies. -/
def PowerEntropyUpperSemicontinuous : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : ℝ), 0 < p → p < 1 →
    UpperSemicontinuous (fun q : ProbabilityMeasure X × ProbabilityMeasure X ↦
      powerEntropy p (q.1 : Measure X) q.2)

/-- The entropy of the limiting pair bounds the limsup along narrow convergence. -/
def PowerEntropyLimsup : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : ℝ), 0 < p → p < 1 → ∀ (μ m : ℕ → ProbabilityMeasure X)
    (μ₀ m₀ : ProbabilityMeasure X),
    Tendsto μ atTop (𝓝 μ₀) → Tendsto m atTop (𝓝 m₀) →
    limsup (fun n ↦ powerEntropy p (μ n : Measure X) (m n)) atTop ≤ powerEntropy p (μ₀ : Measure X) m₀

/-- Concavity in the first probability measure with the reference probability fixed. -/
def PowerEntropyConcave : Prop :=
  ∀ {X : Type u} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (p : ℝ), 0 < p → p < 1 → ∀ μ₀ μ₁ m : ProbabilityMeasure X,
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
    a * powerEntropy p (μ₀ : Measure X) m + b * powerEntropy p (μ₁ : Measure X) m ≤
      powerEntropy p (ENNReal.ofReal a • (μ₀ : Measure X) +
        ENNReal.ofReal b • (μ₁ : Measure X)) m

end Specs.Geo05
