import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PolarVolumeDensity
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CutLocusNull
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false

namespace Specs.Geo0701.PolarIntegration

open scoped ENNReal
open MeasureTheory Filter
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.GeodesicData
open P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData
open P202.CutTimeData P202.CutPolarData P202.PolarVolumeData

universe u

/-- The full Riemannian volume is the pushforward of the weighted polar measure. -/
def polar_measureType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ p : M,
    letI : MeasurableSpace M := borel M
    let μ := P202.CutNullData.volume g
    let ω := sphereMeasure g p
    let ν := (volume : Measure ℝ).prod ω
    let P := polarMap g F p
    let j := truncatedDensity g F p
    MeasurePreserving P (ν.withDensity fun tv => ENNReal.ofReal (j tv)) μ

/-- The radial coordinate is the distance on the strict polar domain. -/
def polar_distanceType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ p : M,
    ∀ tv ∈ polarDomain g F p, lengthDistance g p (polarMap g F p tv) = tv.1

/-- Polar integration for extended nonnegative functions in both Fubini orders.
Lebesgue measure can be taken on all of ℝ because the density vanishes
at nonpositive radii and at and beyond each finite cut time. -/
def lintegral_formulaType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ p : M,
    letI : MeasurableSpace M := borel M
    let μ := P202.CutNullData.volume g
    let ω := sphereMeasure g p
    let ν := (volume : Measure ℝ).prod ω
    let P := polarMap g F p
    let j := truncatedDensity g F p
    ∀ (f : M → ℝ≥0∞), AEMeasurable f μ →
      let h := fun tv => f (P tv) * ENNReal.ofReal (j tv)
      (∫⁻ x, f x ∂μ) = (∫⁻ tv, h tv ∂ν) ∧
      (∫⁻ x, f x ∂μ) = (∫⁻ t, ∫⁻ v, h (t, v) ∂ω) ∧
      (∫⁻ x, f x ∂μ) = (∫⁻ v, ∫⁻ t, h (t, v) ∂volume ∂ω)

/-- Integrability transfers to the real density-weighted pullback. -/
def integrable_iffType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ p : M,
    letI : MeasurableSpace M := borel M
    let μ := P202.CutNullData.volume g
    let ω := sphereMeasure g p
    let ν := (volume : Measure ℝ).prod ω
    let P := polarMap g F p
    let j := truncatedDensity g F p
    ∀ (f : M → ℝ), AEStronglyMeasurable f μ →
      (Integrable f μ ↔ Integrable (fun tv => f (P tv) * j tv) ν)

/-- Signed polar integration, with integrable sections almost everywhere
and equality in both Fubini orders. -/
def integral_formulaType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ p : M,
    letI : MeasurableSpace M := borel M
    let μ := P202.CutNullData.volume g
    let ω := sphereMeasure g p
    let ν := (volume : Measure ℝ).prod ω
    let P := polarMap g F p
    let j := truncatedDensity g F p
    ∀ (f : M → ℝ), Integrable f μ →
      let h := fun tv => f (P tv) * j tv
      (∀ᵐ t ∂(volume : Measure ℝ), Integrable (fun v => h (t, v)) ω) ∧
      (∀ᵐ v ∂ω, Integrable (fun t => h (t, v)) volume) ∧
      (∫ x, f x ∂μ) = (∫ tv, h tv ∂ν) ∧
      (∫ x, f x ∂μ) = (∫ t, ∫ v, h (t, v) ∂ω) ∧
      (∫ x, f x ∂μ) = (∫ v, ∫ t, h (t, v) ∂volume ∂ω)

/-- A change of representative on the manifold preserves the weighted
integrands almost everywhere for the unweighted polar product measure. -/
def ae_eq_pullbackType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g → ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F → ∀ p : M,
    letI : MeasurableSpace M := borel M
    let μ := P202.CutNullData.volume g
    let ω := sphereMeasure g p
    let ν := (volume : Measure ℝ).prod ω
    let P := polarMap g F p
    let j := truncatedDensity g F p
    (∀ (f₁ f₂ : M → ℝ≥0∞), f₁ =ᵐ[μ] f₂ →
      (fun tv => f₁ (P tv) * ENNReal.ofReal (j tv)) =ᵐ[ν]
        (fun tv => f₂ (P tv) * ENNReal.ofReal (j tv))) ∧
    (∀ (f₁ f₂ : M → ℝ), f₁ =ᵐ[μ] f₂ →
      (fun tv => f₁ (P tv) * j tv) =ᵐ[ν] (fun tv => f₂ (P tv) * j tv))

end Specs.Geo0701.PolarIntegration
