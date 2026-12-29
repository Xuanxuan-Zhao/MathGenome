import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.Polish

open MeasureTheory Filter Set

namespace Specs.A056.Transport

def boundedApprox : Prop :=
  ∀ {X : Type*} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (σ : Measure X) [IsFiniteMeasure σ] {a b : ℝ} (_ : a ≤ b)
    (f : X → ℝ), Measurable f → (∀ x, f x ∈ Icc a b) →
    ∃ g : ℕ → X → ℝ, (∀ n, Continuous (g n)) ∧ (∀ n x, g n x ∈ Icc a b) ∧
      Tendsto (fun n => ∫ x, |f x - g n x| ∂σ) atTop (nhds 0) ∧
      ∀ Φ : ℝ → ℝ, ContinuousOn Φ (Icc a b) →
        Tendsto (fun n => ∫ x, Φ (g n x) ∂σ) atTop (nhds (∫ x, Φ (f x) ∂σ))

end Specs.A056.Transport
