import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutLocusNull

/-! Local polar integration for the normal neighborhoods used in C05.02. -/

set_option autoImplicit false

open scoped ENNReal
open Set MeasureTheory
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.ExponentialData

namespace Specs.Geo0701.NormalPolarIntegral

universe u

/-- The volume of the exponential image of the open metric ball in the
tangent fiber is the integral of its radial density over the corresponding
radii and the metric unit sphere. The normal chart supplies the actual
exponential domain on this ball. -/
def volume_exp_ballType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S), 2 ≤ n →
    ∀ (C : Connection (tangentBundle S))
      (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n),
      IsOrthonormalCoordinates g p E →
    ∀ (r : ℝ) (c : ModelChart n .euclidean M), IsNormalChart g F p E r c →
    ∀ ρ : ℝ, 0 < ρ → ρ < r →
      P202.CutNullData.volume g (fiberExponential F p '' {w | tangentNorm g p w < ρ}) =
        ∫⁻ t in Ioo 0 ρ, ∫⁻ v, ENNReal.ofReal (_root_.Geo0701Specs.RadialData.radialDensity g F p v t)
          ∂_root_.Geo0701Specs.RadialData.sphereMeasure g p

end Specs.Geo0701.NormalPolarIntegral
