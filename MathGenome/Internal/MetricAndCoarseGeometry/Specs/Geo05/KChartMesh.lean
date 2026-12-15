import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KChartGrid
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KLocalJoins
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.KSmallBalls

/-! A uniform subdivision for the endpoint charts of C04.05. -/

open Set unitInterval
open scoped ENNReal

namespace Geo05.ChartMeshSpec

universe u

/-- The normalized time of a vertex. The formula also gives zero when (n=0). -/
noncomputable def meshTime {n : ℕ} (i : Fin (n + 1)) : I :=
  ⟨(i.val : ℝ) / (n : ℝ), by
    have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    exact ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hi) (by positivity)⟩⟩

def meshTimeType := ∀ {n : ℕ}, Fin (n + 1) → I

def meshExists : Prop :=
  ∀ {X : Type u} [MetricSpace X], Specs.Geo05.Intrinsic.lengthSpaceValue X →
    LocalUpperSpec.locallyCATZero X → ∀ {o : X} (c : LocalSegmentSpec.LocalGeodesic o),
    ∃ (δ : ℝ) (n : ℕ) (G : ChartGridSpec.Grid o δ n),
      (∀ t : I, ∃ (x : X) (r : ℝ), 0 < r ∧
        Metric.ball (c.val t) (6 * δ) ⊆ Metric.ball x r ∧
        SegmentSpec.GeodesicConvex (Metric.ball x r) ∧
        ComparisonSpec.cat 0 (Metric.ball x r)) ∧
      (∀ i, G.vertices i = c.val (meshTime i)) ∧
      ∀ i : Fin n,
        Specs.Geo05.PathOps.lengthValue
          ((⟨c.val, c.property.1, rfl⟩ : Path o (c.val 1)).subpath
            (meshTime i.castSucc) (meshTime i.succ)) < ENNReal.ofReal δ

end Geo05.ChartMeshSpec
