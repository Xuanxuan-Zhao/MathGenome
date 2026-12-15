import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Pointed
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.UltraFilter
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Ultralimit
import Mathlib.Topology.MetricSpace.Isometry

namespace Specs.Geo05

open _root_.Geo05.UltralimitSpec

universe u v

/-- A proper pointed approximation limit is the pointed metric ultralimit
for every free ultrafilter on the index set. -/
def exists_pointed_ultralimit_isometry : Prop :=
  ∀ {X : ℕ → Type u} {Y : Type v} [∀ i, MetricSpace (X i)] [MetricSpace Y]
    [∀ i, ProperSpace (X i)] [ProperSpace Y] {o : ∀ i, X i} {p : Y}
    (ω : Ultrafilter ℕ), _root_.Geo05.FreeUltrafilter ω →
    PointedApproxConverges X Y o p →
    letI := ultralimitMetricValue ω X o
    ∃ e : ultralimitValue ω X o ≃ᵢ Y, e (ultralimitOriginValue ω o) = p

end Specs.Geo05
