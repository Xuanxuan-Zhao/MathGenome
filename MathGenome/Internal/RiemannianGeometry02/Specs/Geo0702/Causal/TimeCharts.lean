import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.ConeTopology

set_option autoImplicit false

namespace Specs.Geo0702.Causal.TimeCharts

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData
open _root_.P202.MetricData (RiemannianMetric tangentNorm tangentStructure)
open Specs.Geo0702.Causal.Conventions
open Set

universe u

/-- The first coordinate of a relatively compact smooth chart, with bounded
coordinate range, has a uniform positive slope on the closed future cone.
The tangent chart sends a derivation to its values on the chart coordinates. -/
def TimeChartType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : LorentzMetric S}
    (o : TimeOrientation g) (h : RiemannianMetric S) (p : M),
    ∃ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val),
      p ∈ e.source ∧ IsCompact (closure e.source) ∧
      Bornology.IsBounded ((fun q => (e q).val) '' e.source) ∧
      ∃ b > (0 : ℝ), ∀ q (hq : q ∈ e.source) (v : TangentSpace S q),
        v ∈ o.closedFuture q →
          b * tangentNorm h q v ≤
            (tangentStructure S).fiberCoordinates.equiv e he q hq v
              ⟨0, lt_of_lt_of_le (by decide : 0 < 2) g.dimension⟩

end Specs.Geo0702.Causal.TimeCharts
