import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MPathImages

/-! Subsequence compactness for optimal dynamical plans in a common realization. -/

open Filter MeasureTheory unitInterval
open scoped Topology

namespace Geo05.Specs.MPathLimit

open MPaths MPathImages

universe u v w

/-- Narrow convergence of the two endpoint laws and Hausdorff convergence of the
embedded spaces give one subsequence for the path, time and endpoint-pair laws. -/
def embeddedSubsequence : Prop :=
  ∀ {Xj : ℕ → Type u} {X : Type v} {Z : Type w}
    [∀ j, MetricSpace (Xj j)] [MetricSpace X] [MetricSpace Z]
    [∀ j, MeasurableSpace (Xj j)] [MeasurableSpace X] [MeasurableSpace Z]
    [∀ j, BorelSpace (Xj j)] [BorelSpace X] [BorelSpace Z]
    [∀ j, CompactSpace (Xj j)] [CompactSpace X] [CompactSpace Z]
    {ij : ∀ j, Xj j → Z} {i : X → Z}
    (hj : ∀ j, Isometry (ij j)) (hi : Isometry i)
    (_hHaus : Tendsto (fun j => Metric.hausdorffDist (Set.range (ij j)) (Set.range i))
      atTop (𝓝 0))
    (μ₀j μ₁j : ∀ j, ProbabilityMeasure (Xj j)) (μ₀ μ₁ : ProbabilityMeasure X)
    (plans : ∀ j, dynamicalPlanValue (Xj j)),
    (∀ j, isOptimalDynamicalPlanValue (μ₀j j) (μ₁j j) (plans j)) →
    Tendsto (fun j => (μ₀j j).map (ij j)) atTop (𝓝 (μ₀.map i)) →
    Tendsto (fun j => (μ₁j j).map (ij j)) atTop (𝓝 (μ₁.map i)) →
    ∃ (sub : ℕ → ℕ) (plan : dynamicalPlanValue X),
      StrictMono sub ∧ isOptimalDynamicalPlanValue μ₀ μ₁ plan ∧
      Tendsto (fun k => (plans (sub k)).map (mapPathValue (hj (sub k))))
        atTop (𝓝 (plan.map (mapPathValue hi))) ∧
      (∀ t : I, Tendsto (fun k => (timeMarginalValue t (plans (sub k))).map (ij (sub k)))
        atTop (𝓝 ((timeMarginalValue t plan).map i))) ∧
      Tendsto (fun k => (endpointLawValue (plans (sub k))).map
        (Prod.map (ij (sub k)) (ij (sub k)))) atTop
        (𝓝 ((endpointLawValue plan).map (Prod.map i i)))

/-- The intrinsic fixed-space case used when approximating the endpoint densities. -/
def intrinsicSubsequence : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (μ₀j μ₁j : ℕ → ProbabilityMeasure X) (μ₀ μ₁ : ProbabilityMeasure X)
    (plans : ℕ → dynamicalPlanValue X),
    (∀ j, isOptimalDynamicalPlanValue (μ₀j j) (μ₁j j) (plans j)) →
    Tendsto μ₀j atTop (𝓝 μ₀) → Tendsto μ₁j atTop (𝓝 μ₁) →
    ∃ (sub : ℕ → ℕ) (plan : dynamicalPlanValue X),
      StrictMono sub ∧ isOptimalDynamicalPlanValue μ₀ μ₁ plan ∧
      Tendsto (fun k => plans (sub k)) atTop (𝓝 plan) ∧
      (∀ t : I, Tendsto (fun k => timeMarginalValue t (plans (sub k)))
        atTop (𝓝 (timeMarginalValue t plan))) ∧
      Tendsto (fun k => endpointLawValue (plans (sub k))) atTop (𝓝 (endpointLawValue plan))

end Geo05.Specs.MPathLimit
