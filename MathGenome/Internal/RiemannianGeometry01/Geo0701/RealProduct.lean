import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RealProduct
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.BonnetMyers

set_option autoImplicit false

namespace Geo0701

open SmoothManifolds.AtlasData
open P202.MetricData

universe u

/-- The standard smooth real line with the metric dt ⊗ dt. -/
noncomputable abbrev IsStandardRealLine : Geo0701Specs.RealProduct.standardLineType :=
  Geo0701Specs.RealProduct.standardLineValue

/-- A realization of the Riemannian product of the standard real line with a
smooth boundaryless Riemannian manifold. -/
noncomputable abbrev RealProduct : Geo0701Specs.RealProduct.realProductType.{u} :=
  Geo0701Specs.RealProduct.realProductValue

theorem exists_standard_real_line :
    ∃ (L : SmoothManifold 1 .euclidean ℝ) (g : RiemannianMetric L),
      IsStandardRealLine L g := by
  obtain ⟨L, g, _, _, hchart, hmetric, _⟩ := P202.Geometry.BonnetMyers.euclidean_line
  exact ⟨L, g, hchart, hmetric⟩

end Geo0701
