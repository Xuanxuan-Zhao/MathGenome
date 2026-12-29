import MathGenome.Internal.PC2GeometryTransportA056.Specs.A056.Measures.EuclideanData
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Function.LpSpace.Basic

open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Topology

namespace A056.OTVelocityFlow

def existsFlowSpec : Prop :=
  ∀ {d : ℕ} {a b : ℝ} (v : ℝ → E d → E d) (K : ℝ≥0),
    ContinuousOn (uncurry v) (Icc a b ×ˢ univ) →
    (∀ t ∈ Icc a b, LipschitzWith K (v t)) →
    ∃ (S : ℝ → ℝ → E d → E d) (C : ℝ≥0),
      (∀ s ∈ Icc a b, ∀ x, S s s x = x) ∧
      (∀ s ∈ Icc a b, ∀ x t, t ∈ Icc a b →
        HasDerivWithinAt (fun r => S s r x) (v t (S s t x)) (Icc a b) t) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, ∀ x,
        S t u (S s t x) = S s u x) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, LeftInverse (S t s) (S s t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, LipschitzWith C (S s t)) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x, ‖S s t x‖ ≤ C * (1 + ‖x‖)) ∧
      (∀ s ∈ Ioo a b, ∀ μ : Measure (E d), IsProbabilityMeasure μ →
        MemLp id 2 μ →
        Tendsto (fun h : ℝ => eLpNorm
          (fun x => h⁻¹ • (S s (s+h) x - x) - v s x) 2 μ) (𝓝[≠] 0) (𝓝 0))

end A056.OTVelocityFlow
