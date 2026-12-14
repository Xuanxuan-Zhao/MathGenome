import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductLine
import MathGenome.Internal.RiemannianGeometry01.Geo0701.GeodesicLines
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ProductCurvature
import MathGenome.Internal.RiemannianGeometry01.Geo0701.ProductDistances
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CompleteLocalIsometry

set_option autoImplicit false

namespace Geo0701.ProductLine

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.GeodesicData P202.CompleteExponentialData
open P202.Geometry.CompleteLocalIsometry (mapPhase localIsometry_geodesic)

universe u

theorem slice_line : Geo0701Specs.ProductLine.sliceLineType.{u} := by
  intro m N _ _ _ S g _ C R _ _ _ P h hprod D hD y
  obtain ⟨v, hgeodesic, hspeed⟩ := ProductCurvature.unitGeodesics S g P h hprod D hD y
  refine ⟨v, hgeodesic, hspeed, ?_⟩
  intro s t
  exact ((ProductDistances.slice_distances hprod).1 y s t).trans (abs_sub_comm s t)

theorem isometry_line : Geo0701Specs.ProductLine.isometryLineType.{u} := by
  intro n X Y _ _ S T g h e he C D hC hD q hq
  change IsUnitLine g C hC q at hq
  let q' := mapPhase g h e he.1 q
  change IsUnitLine h D hD q'
  refine ⟨localIsometry_geodesic g h e he.1 C D hC hD hq.1, ?_, ?_⟩
  · let df := SmoothManifolds.differential S T e he.1.1.1
    obtain ⟨A, hA, hmetric⟩ := he.1.2
    have hdiff : A = df := by
      funext p
      exact (SmoothManifolds.differential_exists S T e he.1.1.1 p).unique (hA p)
        (SmoothManifolds.differential_spec S T e he.1.1.1 p)
    have hdf : IsMetricPreserving g h e df := hdiff ▸ hmetric
    intro t
    change Real.sqrt (pairing h (e (q t).1) (df (q t).1 (q t).2) (df (q t).1 (q t).2)) = 1
    rw [hdf]
    exact hq.2.1 t
  · intro s t
    exact (he.2.2 (q s).1 (q t).1).trans (hq.2.2 s t)

end Geo0701.ProductLine
