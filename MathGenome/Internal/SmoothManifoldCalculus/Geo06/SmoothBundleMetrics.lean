import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleMetrics
import MathGenome.Internal.SmoothManifoldCalculus.Geo06.SmoothPartitions
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Ch05.BundleMetrics

namespace Geo06.SmoothBundleMetrics

open _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetrics

/-- Apply the partition theorem to the bundle's own trivializing cover, then
average its local Euclidean forms on each fiber. -/
theorem exists_smoothFiberMetric_conditional.{u, v, w} :
    Specs.Geo06.SmoothBundleMetrics.exists_smoothFiberMetricType.{u, v, w} := by
  intro n r a M _ S ι E _ _ _ B
  have openBaseSet (i : ι) : IsOpen (B.baseSet i) :=
    B.trivialization_baseSet i ▸ (B.trivialization i).open_baseSet
  obtain ⟨ρ, hρ, hsub⟩ :=
    Geo06.SmoothPartitions.exists_smooth_partition S B.baseSet openBaseSet B.covers
  exact ⟨metricOfPartition B ρ hρ hsub⟩

end Geo06.SmoothBundleMetrics

universe v8_closure_975f79a375442779_u0 v8_closure_975f79a375442779_u1 v8_closure_975f79a375442779_u2
theorem _root_.«Geo06».«SmoothBundleMetrics».«exists_smoothFiberMetric» : _root_.«Specs».«Geo06».«SmoothBundleMetrics».«exists_smoothFiberMetricType».{v8_closure_975f79a375442779_u0, v8_closure_975f79a375442779_u1, v8_closure_975f79a375442779_u2} :=
  @_root_.«Geo06».«SmoothBundleMetrics».«exists_smoothFiberMetric_conditional».{v8_closure_975f79a375442779_u0, v8_closure_975f79a375442779_u1, v8_closure_975f79a375442779_u2}
