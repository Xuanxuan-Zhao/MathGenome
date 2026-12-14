import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.CalibratingRay
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0109

set_option autoImplicit false

namespace Specs.Geo0701.UnitGradient

open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GeodesicData
  P202.CompletenessData P202.ScalarData

universe u

/-- The smooth forward Busemann function has unit gradient everywhere.
On the line the phase velocity is the negative gradient. -/
def unitGradientType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C),
    LengthMetricComplete g →
    ∀ (q : ℝ → Phase S), GeodesicLines.isUnitLineValue g C hC q →
    ∀ hb : LineLimits.busemannValue g q true ∈ globalSmoothAlgebra S,
    let b : GlobalSmooth S := ⟨LineLimits.busemannValue g q true, hb⟩
    (∀ x : M, tangentNorm g x ((gradient g b).val x) = 1) ∧
    (∀ t : ℝ, (q t).2 = -(gradient g b).val (q t).1)

end Specs.Geo0701.UnitGradient
