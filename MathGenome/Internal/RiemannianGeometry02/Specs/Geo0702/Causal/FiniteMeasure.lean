import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Volume
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Localization.Partitions

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Causal.FiniteMeasure

open SmoothManifolds.AtlasData SmoothManifolds.ModelData
  SmoothManifolds.MetricVolumeData SmoothManifolds.TangentBundleData
open MeasureTheory P202.MetricData P202.VolumeData
open scoped ENNReal

universe u

/-- A finite Borel measure represented by a smooth strictly positive density.
The chart formula records the local Lebesgue representation of that density. -/
def ExistsFiniteSmoothMeasure : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] (S : SmoothManifold n .euclidean M),
    letI : MeasurableSpace M := borel M
    ∃ (μ : Measure M) (g : RiemannianMetric S) (w : M → ℝ),
      μ Set.univ < ⊤ ∧
      SmoothManifolds.PartitionData.ScalarSmooth S.smoothStructure.val w ∧
      (∀ p, 0 < w p) ∧
      μ = (Specs.Geo0702.Core.Volume.measureValue g).withDensity (fun p => ENNReal.ofReal (w p)) ∧
      IsSmoothDensity (fun p => w p • density g p) ∧
      IsPositiveDensity (fun p => w p • density g p) ∧
      (∀ (K : FiberCoordinates S) (c : ModelChart n .euclidean M)
          (hc : c ∈ S.smoothStructure.val) (f : M → ℝ≥0∞),
        Measurable f → Function.support f ⊆ c.source →
        (∫⁻ p, f p ∂μ) =
          ∫⁻ x, chartLIntegrand g (fun p => ENNReal.ofReal (w p) * f p) K c hc x) ∧
      (∀ U : Set M, IsOpen U → U.Nonempty → 0 < μ U) ∧
      (∀ (c : ModelChart n .euclidean M), c ∈ S.smoothStructure.val →
        ∀ A : Set M, A ⊆ c.source →
          MeasureTheory.volume ((fun p => (c p).val) '' A) = 0 → μ A = 0)

end Specs.Geo0702.Causal.FiniteMeasure
