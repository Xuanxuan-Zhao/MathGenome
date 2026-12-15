import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.MCD

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Geo05.Specs.MCDClosure

universe u

/-- The fixed-space limit of CD witnesses under (L^1) approximation
of both endpoint densities by strictly positive continuous densities. -/
def Closure : Prop :=
  ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    (m : ProbabilityMeasure X) (K N : ℝ),
    Nonempty X → SegmentSpec.Geodesic X → m.toMeasure.IsOpenPosMeasure →
    1 < N →
    (0 < K → ENNReal.ofReal (Metric.diam (Set.univ : Set X)) <
      _root_.Specs.Geo05.MDistortion.DValue K N) →
    ∀ (μk : Fin 2 → ℕ → ProbabilityMeasure X) (μ : Fin 2 → ProbabilityMeasure X)
      (fk : Fin 2 → ℕ → C(X, ℝ)) (ρ : Fin 2 → X → ℝ),
    (∀ i k x, 0 < fk i k x) →
    (∀ i, Measurable (ρ i)) →
    (∀ i x, 0 ≤ ρ i x) →
    (∀ i k, (μk i k).toMeasure =
      m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (fk i k x))) →
    (∀ i, (μ i).toMeasure =
      m.toMeasure.withDensity (fun x ↦ ENNReal.ofReal (ρ i x))) →
    (∀ i, Tendsto (fun k ↦ ∫ x, |fk i k x - ρ i x| ∂m.toMeasure) atTop (𝓝 0)) →
    (∀ k, ∃ plan, MCD.isCDPlanValue K N m (μk 0 k) (μk 1 k) plan) →
    ∃ plan, MCD.isCDPlanValue K N m (μ 0) (μ 1) plan

end Geo05.Specs.MCDClosure
