import Mathlib.MeasureTheory.Integral.IntegrableOn
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Gauge
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Operators
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Sobolev

open IndexGeometry.GEO12 MeasureTheory
namespace Specs.IndexGeometry.GEO12.ASD

def volumeData : Prop :=
  ∀ (M : Manifold), Closed M → ∀ g : RiemannianMetric M,
  ∃ (ρ : PositiveDensity M) (_ν : Sobolev.DensityMeasure ρ) (R : Geometry.ChartPartition M),
    (∀ x b, ρ.value x b = Geometry.volumeDensity g x b) ∧
    (∀ (a : M) (f : M → ℝ), Continuous f → tsupport f ⊆ chartDomain a →
      IntegrableOn (fun y => ρ.value ((Sobolev.chart a).symm y)
        (chartBasis a ((Sobolev.chart a).symm y)) • f ((Sobolev.chart a).symm y))
        (Sobolev.chart a).target ∧
      chartIntegral ρ a f = Gauge.integral g R f) ∧
    (∀ (a : M) (f : M → ℂ), Continuous f → tsupport f ⊆ chartDomain a →
      IntegrableOn (fun y => ρ.value ((Sobolev.chart a).symm y)
        (chartBasis a ((Sobolev.chart a).symm y)) • f ((Sobolev.chart a).symm y))
        (Sobolev.chart a).target ∧
      chartIntegral ρ a f = (Gauge.integral g R (fun x => (f x).re) : ℂ) +
        Complex.I * (Gauge.integral g R (fun x => (f x).im) : ℂ)) ∧
    (∀ f h : M → ℝ, Continuous f → Continuous h →
      Gauge.integral g R (fun x => f x + h x) = Gauge.integral g R f + Gauge.integral g R h) ∧
    (∀ (c : ℝ) (f : M → ℝ), Continuous f →
      Gauge.integral g R (fun x => c * f x) = c * Gauge.integral g R f)

end Specs.IndexGeometry.GEO12.ASD
