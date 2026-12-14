import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian

/-! The local Riemannian volume formula used in the weak scalar equations. -/

open Set TopologicalSpace MeasureTheory
open SmoothManifolds.AtlasData SmoothManifolds.BundleOperationsData P202.MetricData
open Geo0701.WeakLaplacianSpec

namespace Geo0701.WeakChartMeasureSpec

universe u

def map_volumeType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M),
    letI : MeasurableSpace M := borel M
    Measure.map (chart c)
      ((P202.CutNullData.volume g).restrict ((chart c).source ∩ (U : Set M))) =
      ((P201Specs.spatialMeasure n).restrict (chartDomain c U)).withDensity
        (fun x => ENNReal.ofReal (chartDensity g c x))

def ae_chart_iffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M)
    (P : M → Prop),
    letI : MeasurableSpace M := borel M
    (∀ᵐ p ∂(P202.CutNullData.volume g).restrict ((chart c).source ∩ (U : Set M)),
      P p) ↔
      ∀ᵐ x ∂(P201Specs.spatialMeasure n).restrict (chartDomain c U), P ((chart c).symm x)

def integrableOn_chart_iffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M) (f : M → ℝ),
    letI : MeasurableSpace M := borel M
    IntegrableOn f ((chart c).source ∩ (U : Set M)) (P202.CutNullData.volume g) ↔
      IntegrableOn (fun x => chartDensity g c x * f ((chart c).symm x))
        (chartDomain c U) (P201Specs.spatialMeasure n)

def integral_chartType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (c : TangentIndex S) (U : Opens M) (f : M → ℝ),
    letI : MeasurableSpace M := borel M
    IntegrableOn f ((chart c).source ∩ (U : Set M)) (P202.CutNullData.volume g) →
      (∫ p in (chart c).source ∩ (U : Set M), f p ∂P202.CutNullData.volume g) =
        ∫ x in (chartDomain c U),
          chartDensity g c x * f ((chart c).symm x) ∂P201Specs.spatialMeasure n

end Geo0701.WeakChartMeasureSpec
