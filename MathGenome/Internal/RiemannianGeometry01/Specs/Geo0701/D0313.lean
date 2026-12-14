import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.LineLimits
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ProductLine

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

namespace Specs.Geo0701.D0313

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.CurvatureData P202.RicciData P202.KillingHopfData

universe u

/-- Cheeger–Gromoll splitting along a specified line. The ambient dimension is
written as `1 + m` with `1 ≤ m`. The factor is the forward Busemann zero level. -/
def splittingType : Prop :=
  ∀ {m : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M], 1 ≤ m →
    {S : SmoothManifold (1 + m) .euclidean M} → (g : RiemannianMetric S) →
    LengthMetricComplete g →
    ∀ {C : Connection (tangentBundle S)} (hC : IsLeviCivita g C)
      {R : CurvatureTensor S}, RepresentsCurvature C R →
      (∀ (x : M) (v : TangentSpace S x), 0 ≤ ricci R x v v) →
    ∀ (q : ℝ → Phase S), GeodesicLines.isUnitLineValue g C hC q →
      let N := LineLimits.busemannValue g q true ⁻¹' ({0} : Set ℝ)
      ∃ (T : SmoothManifold m .euclidean N) (k : RiemannianMetric T)
        (P : SmoothManifold (1 + m) .euclidean (ℝ × N)) (h : RiemannianMetric P)
        (e : (ℝ × N) ≃ₜ M) (y : N),
        ConnectedSpace N ∧ LengthMetricComplete k ∧
        (∃ (D : Connection (tangentBundle T)) (Q : CurvatureTensor T),
          IsLeviCivita k D ∧ RepresentsCurvature D Q ∧
          ∀ (z : N) (w : TangentSpace T z), 0 ≤ ricci Q z w w) ∧
        Geo0701Specs.RealProduct.realProductValue T k P h ∧
        IsRiemannianIsometry h g e ∧ y.val = (q 0).1 ∧
        ∀ t : ℝ, e (-t, y) = (q t).1

/-- Conversely, through each point of the factor the real slice is a unit
geodesic minimizing between any two of its points. -/
def product_has_lineType : Prop :=
  Geo0701Specs.ProductLine.sliceLineType.{u}

end Specs.Geo0701.D0313
