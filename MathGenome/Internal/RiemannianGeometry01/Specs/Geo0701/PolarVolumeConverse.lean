import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.OpenIsometry
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ModelRadius
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0511

set_option autoImplicit false

noncomputable section
open scoped ENNReal

namespace Specs.Geo0701.PolarVolumeConverse

open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.CompletenessData P202.GeodesicData P202.PolarIntegrationData
open P202.SpaceFormData P202.HyperboloidData P202.ModelPolarData
open P202.ConnectionData P202.LeviCivitaData
open Geo0701.Specs.OpenIsometry (CenteredPolarIsometryValue)

universe u v

/-- The comparison applies to every concentric subball, including the original open ball. -/
def ModelBallConverse {n : ℕ} {M : Type u} {X : Type v}
    [TopologicalSpace M] [TopologicalSpace X] [ConnectedSpace M] [ConnectedSpace X]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X}
    (g : RiemannianMetric S) (h : RiemannianMetric T) (p : M) (k r : ℝ) : Prop :=
  ∀ (o : X) (F : CurveFamily (Phase S)) (G : CurveFamily (Phase T))
    (f : M → X) (j : X → M),
    CenteredPolarIsometryValue g h F G p o r f j →
    ∀ s : ℝ, 0 < s → s ≤ r →
      ballVolume g p s = modelVolume h o s ∧
      (ballVolume g p s).toReal = (omega n).toReal *
        (∫ t in (0 : ℝ)..s, P202.ConstantCurvaturePolarData.s k t ^ (n - 1))

/-- The literal flat, round, and induced hyperboloid models. -/
def volume_converseType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ (p : M) (r : ℝ), 0 < r →
    (∀ (L : EuclideanModel n) (hL : L.Conclusion),
      letI := hL.1
      ModelBallConverse g L.metric p 0 r) ∧
    (∀ (a : ℝ), 0 < a → ENNReal.ofReal r < rho (a ^ 2)⁻¹ →
      ∀ (L : EuclideanModel (n + 1)) (B : SphericalModel n a L) (hB : B.Conclusion),
        letI := hB.1
        ModelBallConverse g B.metric p (a ^ 2)⁻¹ r) ∧
    (∀ (a : ℝ), 0 < a →
      ∀ (T : SmoothManifold n .euclidean (Hyperboloid n a))
        (h : RiemannianMetric T) (D : Connection (tangentBundle T)),
        HasProjectionChart T → IsInduced h → IsLeviCivita h D →
        LengthMetricComplete h → ∀ [ConnectedSpace (Hyperboloid n a)],
          ModelBallConverse g h p (-(a ^ 2)⁻¹) r)

end Specs.Geo0701.PolarVolumeConverse
