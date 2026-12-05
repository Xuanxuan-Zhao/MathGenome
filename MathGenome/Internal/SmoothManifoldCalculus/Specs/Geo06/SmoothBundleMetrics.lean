import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.SmoothBundleGluing
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Ch05.BundleMetrics

/-! Independent contract for the metric-existence assertion of GEO-06 C02.06(e). -/

namespace Specs.Geo06.SmoothBundleMetrics

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.BundleMetricData Bundle
open Specs.Geo06.SmoothBundleGluing (SmoothVectorBundleValue)

universe u v w

/-- A smooth metric on the given real bundle, with no restriction on its rank
or on the presence of ordinary boundary. -/
def exists_smoothFiberMetricType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    (B : SmoothVectorBundleValue S r ι E), Nonempty (SmoothFiberMetric B)

end Specs.Geo06.SmoothBundleMetrics
