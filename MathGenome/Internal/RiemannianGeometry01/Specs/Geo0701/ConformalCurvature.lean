import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConformalConnection

/-! The conformal curvature identity in the slot order of C02.13. -/

namespace Geo0701.ConformalCurvature.Specs

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData
open Geo0701.PseudoMetricData.Specs
open Geo0701.MetricTensorAlgebra.Specs (kulkarniNomizu)

universe u

/-- The full covariant curvature transforms on every tangent fiber. -/
def curvatureForm_rescaleType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : PseudoMetric S) (f : GlobalSmooth S) (C Ĉ : Connection (tangentBundle S)),
    IsLeviCivita g C → IsLeviCivita (ConformalMetric.Specs.rescale g f) Ĉ →
    ∀ p, curvatureForm (ConformalMetric.Specs.rescale g f) Ĉ p =
      Real.exp (2 * f.val p) •
        (curvatureForm g C p - kulkarniNomizu (conformalCorrection g C f p) (g.form p))

end Geo0701.ConformalCurvature.Specs
