import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.WeakLaplacian
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0210Fixed
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PolarVolumeDensity

/-! The distance gradient tested in polar coordinates in C05.01. -/

set_option autoImplicit false

namespace Specs.Geo0701.PolarGradientTest

open Set TopologicalSpace MeasureTheory
open scoped ENNReal
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
open P202.CutTimeData P202.PolarVolumeData
open Geo0701.WeakLaplacianSpec

universe u

/-- The distance from any pole has a global weak gradient. -/
def exists_weak_gradientType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ p : M,
    ∃ G : (x : M) → TangentSpace S x, isWeakGradient g ⊤ (lengthDistance g p) G

/-- The open interval from zero to the smaller of the cutoff and cut time.
This expression also treats infinite cut time as an upper bound. -/
def rayInterval {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (F : CurveFamily (Phase S)) (p : M) (L : ℝ) (v : UnitDirection g p) : Set ℝ :=
  Ioo 0 L ∩ {t | ENNReal.ofReal t < cutTime g F p v}

/-- The radial derivative here is a derivative along the entire maximal
geodesic, including at finite cut times. Only the integration is truncated. -/
def integral_formulaType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ p : M,
    letI : MeasurableSpace M := borel M
    let μ := P202.CutNullData.volume g
    let ω := sphereMeasure g p
    ∀ (G : (x : M) → TangentSpace S x), isWeakGradient g ⊤ (lengthDistance g p) G →
    ∀ (φ : GlobalSmooth S) (L : ℝ), 0 < L →
      HasCompactSupport φ.val → tsupport φ.val ⊆ {x | lengthDistance g p x < L} →
      let ray := fun (v : UnitDirection g p) (t : ℝ) => (F.curve ⟨p, v.val⟩ t).1
      let h := fun (v : UnitDirection g p) (t : ℝ) =>
        deriv (φ.val ∘ ray v) t * radialDensity g F p (t, v)
      Integrable (testPairing g G φ) μ ∧
      Integrable (fun tv : ℝ × UnitDirection g p =>
        (rayInterval g F p L tv.2).indicator (h tv.2) tv.1) ((volume : Measure ℝ).prod ω) ∧
      (∀ᵐ v ∂ω, IntegrableOn (h v) (rayInterval g F p L v) volume) ∧
      (∫ x, testPairing g G φ x ∂μ) =
        ∫ v, ∫ t in rayInterval g F p L v, h v t ∂volume ∂ω

end Specs.Geo0701.PolarGradientTest
