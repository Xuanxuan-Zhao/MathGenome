import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HNearMaximum
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HOppositeSides
import MathGenome.Internal.MetricAndCoarseGeometry.Geo05.HShortSide
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HBoundedSlim

/-! The boundedness step of the localization argument in D02.04. -/

namespace Geo05

open Filter Set
open scoped Topology

universe u

/-- Sublinear perimeter slimness yields a uniform bound on triangle slimness. -/
theorem bddAbove_slimnessFunction_of_tendsto_div
    {X : Type u} [MetricSpace X] [Nonempty X] (hgeo : Geodesic X)
    (hlimit : Tendsto (fun t : ℝ => slimnessFunction X t / t) atTop (𝓝 0)) :
    BddAbove (slimnessFunction X '' Ici 0) := by
  by_contra hunbounded
  obtain ⟨μ, T, δ, x, y, _, hTper, hδ, hδone, hμ, hx, hy, hxy, hinf, hlinear⟩ :=
    exists_near_maximum_triangle hgeo hlimit hunbounded
  obtain ⟨S, r, hSy, _, hshort, hclose, hSper, hsubset, _⟩ :=
    exists_oppositeSidesBridge hgeo T 0 x y δ hδone hx hy hδ.symm hinf hxy hlinear
  let s := (S.side 0).val r
  have hs : s ∈ triangleSide S 0 := ⟨r, rfl⟩
  have hS : triangleSlimness S ≤ δ + 1 :=
    (triangleSlimness_le_slimnessFunction S μ (hSper.trans hTper)).trans hμ
  have hlength : dist (S.v 0) (S.v (0 + 1)) ≤ (7 / 3 : ℝ) * δ := by
    change dist (S.v 0) (S.v 1) ≤ _
    rw [hSy]
    linarith only [hshort]
  have hlocal := shortSide_infDist_le hgeo S 0 (7 / 3) δ (by norm_num)
    (zero_lt_one.trans_le hδone) hS hlength s hs
  have hfirst := hlinear ((4 * (7 / 3) + 4) * δ + 6) (by linarith only [hδone])
  have hsecond := hlinear ((2 * (7 / 3) + 4) * δ + 6) (by linarith only [hδone])
  have htransfer : Metric.infDist s (otherTriangleSides T 0) ≤
      Metric.infDist s (otherTriangleSides S 0) :=
    Metric.infDist_le_infDist_of_subset hsubset (otherTriangleSides_nonempty S 0)
  have htriangle : Metric.infDist x (otherTriangleSides T 0) ≤
      Metric.infDist s (otherTriangleSides T 0) + dist x s :=
    Metric.infDist_le_infDist_add_dist
  change dist x s ≤ 10 * (1 / 100 : ℝ) * δ at hclose
  linarith only [hinf, htriangle, htransfer, hclose, hlocal, hfirst, hsecond, hδone]

end Geo05
