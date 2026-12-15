import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.Coarse
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.NetConnectivity
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.NetLocalFinite

namespace Geo05.GraphApproximationSpec

universe u

/-- C05.02. The inclusion of the threshold graph of a maximal separated net
is a quasi-isometry with explicit constants. Properness implies finite degree. -/
def maximalSeparated_graphApproximation : Prop :=
  ∀ {X : Type u} [MetricSpace X] [Nonempty X] {r : ℝ} {V : Set X},
    SegmentSpec.Geodesic X → ∀ hr : 0 < r, Specs.Geo05.IsMaximalSeparated r V →
      Specs.Geo05.IsNet ⟨r, hr.le⟩ Set.univ V ∧
      ∃ hconn : (NetGraphSpec.graph r V).Connected,
        letI := NetGraphSpec.metric r V hconn
        Specs.Geo05.IsQuasiIsometry (NetGraphSpec.inclusion (r := r) (V := V)) ∧
        Specs.Geo05.IsQuasiIsometricEmbeddingWith (max 1 (max (3 * r) (1 / r))) r
          (NetGraphSpec.inclusion (r := r) (V := V)) ∧
        Specs.Geo05.IsDenseWithin ⟨r, hr.le⟩ Set.univ
          (Set.range (NetGraphSpec.inclusion (r := r) (V := V))) ∧
        (∀ [ProperSpace X], ∀ v : V, ((NetGraphSpec.graph r V).neighborSet v).Finite)

end Geo05.GraphApproximationSpec
