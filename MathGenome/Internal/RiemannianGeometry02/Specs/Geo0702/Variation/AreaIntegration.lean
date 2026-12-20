import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Volume

set_option autoImplicit false

noncomputable section
open scoped Topology
open Filter MeasureTheory

namespace Specs.Geo0702.Variation.AreaIntegration

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentBundleData _root_.SmoothManifolds.MetricVolumeData
open P202.MetricData P202.VolumeData P202.VolumeVariationData
open Specs.Geo0702.Variation.AreaData (SupportedVariation sliceMetric affectedArea)

universe u
variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N} {F : M → N}

/-- The scalar multiple of the initial metric density represented by the slice density. -/
def densityRatio (V : SupportedVariation S T F) (h : RiemannianMetric T) (s : ℝ) (p : M) : ℝ :=
  let e := _root_.SmoothManifolds.MetricVolumeResults.densityEvaluationEquiv (fiberBasis S p)
  e (density (sliceMetric V h s) p) / e (density (sliceMetric V h 0) p)

/-- The induced coefficients extend smoothly in time and space in local source charts,
also at points on the boundary. -/
def SmoothInducedMetrics : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F) (h : RiemannianMetric T),
    InducedMetrics V.variation h (sliceMetric V h) ∧
    ∀ s ∈ V.variation.domain, ∀ p : M,
      ∃ (c : ModelChart n a M) (hc : c ∈ S.smoothStructure.val), p ∈ c.source ∧
        ∃ (W : Set (ℝ × Euclidean n)) (G : ℝ × Euclidean n → Fin n → Fin n → ℝ),
          IsOpen W ∧ (s, (c p).val) ∈ W ∧ ContDiffOn ℝ (⊤ : ℕ∞) G W ∧
          ∀ t ∈ V.variation.domain, ∀ q : c.source, (t, (c q.val).val) ∈ W →
            gramMatrix (sliceMetric V h t) (tangentStructure S).fiberCoordinates c hc q =
              Matrix.of (G (t, (c q.val).val))

def DensityRatioInCoordinates : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F) (h : RiemannianMetric T)
    (s : ℝ) (K : FiberCoordinates S) (c : ModelChart n a M)
    (hc : c ∈ S.smoothStructure.val) (p : c.source),
    densityRatio V h s p.val =
      Real.sqrt (gramMatrix (sliceMetric V h s) K c hc p).det /
        Real.sqrt (gramMatrix (sliceMetric V h 0) K c hc p).det

def AffectedAreaIntegral : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F) (h : RiemannianMetric T),
    letI : MeasurableSpace M := borel M
    let μ := Specs.Geo0702.Core.Volume.measureValue (sliceMetric V h 0)
    ∀ᶠ s in 𝓝 (0 : ℝ), Integrable (fun p => densityRatio V h s p - 1) μ ∧
      affectedArea V h s = ∫ p, (densityRatio V h s p - 1) ∂μ

def AffectedAreaSecondDerivative : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F) (h : RiemannianMetric T),
    letI : MeasurableSpace M := borel M
    let μ := Specs.Geo0702.Core.Volume.measureValue (sliceMetric V h 0)
    ∀ᶠ s in 𝓝 (0 : ℝ),
      Integrable (fun p => deriv (fun t => densityRatio V h t p) s) μ ∧
      Integrable (fun p => deriv (deriv (fun t => densityRatio V h t p)) s) μ ∧
      HasDerivAt (affectedArea V h)
        (∫ p, deriv (fun t => densityRatio V h t p) s ∂μ) s ∧
      HasDerivAt (deriv (affectedArea V h))
        (∫ p, deriv (deriv (fun t => densityRatio V h t p)) s ∂μ) s

end Specs.Geo0702.Variation.AreaIntegration
