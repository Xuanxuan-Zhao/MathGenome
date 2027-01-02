import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.Geometry
import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.AtlasComparison
import MathGenome.Internal.SmoothManifolds.Specs.SmoothManifolds.Integration.DensityIntegral
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.DivergenceGreen

noncomputable section
open scoped Manifold ContDiff
open SmoothManifolds.TangentData SmoothManifolds.BoundaryData
open P202.ConnectionData P202.ScalarData P202.GreenData P202.LeviCivitaData

namespace IndexGeometry.GEO12.Integration
variable {M : Manifold} {K : Type} [RCLike K] {E : SmoothBundle M K}

/-- Test the metric Leibniz rule with real components, also for Hermitian metrics. -/
def Compatible (D : E.Connection) (h : E.Metric) : Prop :=
  ∀ (s t : E.Section) (L : K →L[ℝ] ℝ) (x : M) (v : Tangent M x),
    Geometry.d (fun y => L (h.h y (s.val y) (t.val y))) x v =
      L (h.h x (Geometry.covD D s.val x v) (t.val x)) +
      L (h.h x (s.val x) (Geometry.covD D t.val x v))

def coefficient (h : E.Metric) (s t : E.Section) (L : K →L[ℝ] ℝ) (x : M) :=
  L (h.h x (s.val x) (t.val x))

def parts (C : Connection (tangentBundle M.presentation)) (X : Field M.presentation)
    (D : E.Connection) (h : E.Metric) (s t : E.Section) (L : K →L[ℝ] ℝ) (x : M) :=
  let v := (Atlas.tangentEquiv M x).symm (X.val x)
  L (h.h x (Geometry.covD D s.val x v) (t.val x)) +
  L (h.h x (s.val x) (Geometry.covD D t.val x v)) +
  coefficient h s t L x * divergence C X x

end IndexGeometry.GEO12.Integration

namespace Specs.IndexGeometry.GEO12.Integration
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Integration
open Specs.SmoothManifolds.Integration
open P202Specs.Geometry.DivergenceGreen

/-- Uniformly over smooth presentations, in particular every M.presentation. -/
def density : Prop :=
  DensityIntegral.integral_exists_uniqueType.{0} ∧
  DensityIntegral.finite_localizationType.{0} ∧
  DensityIntegral.locally_finite_localizationType.{0,0} ∧
  DensityIntegral.diffeomorphismType.{0}

def stokes : Prop :=
  Global.exists_integralType.{0} ∧ Global.substitutionType.{0} ∧
  Stokes.stokesType.{0} ∧ Stokes.compact_supportType.{0} ∧
  Stokes.empty_boundary_integralType.{0}

def green : Prop :=
  P202Specs.Geometry.LeviCivita.exists_uniqueType.{0} ∧
  boundary_geometry_existsType.{0} ∧ divergence_theoremType.{0} ∧
  divergence_compactType.{0} ∧ divergence_boundarylessType.{0} ∧
  green_firstType.{0} ∧ green_secondType.{0} ∧ green_first_boundarylessType.{0} ∧
  oriented_stokesType.{0}

def derivative : Prop :=
  ∀ (M : Manifold) (f : M → ℝ), ScalarOn M Set.univ f → ∀ x (v : Tangent M x),
    scalarDerivative M.presentation f x (Atlas.tangentEquiv M x v) = Geometry.d f x v

/-- The support condition is on the product current. Closed manifolds require
no support restriction. The two real projections recover the complex formula. -/
def covariant : Prop :=
  ∀ (M : Manifold) (g : P202.MetricData.RiemannianMetric M.presentation)
    (C : Connection (tangentBundle M.presentation)), IsLeviCivita g C →
    ∀ (X : Field M.presentation) (K : Type) [RCLike K] (E : SmoothBundle M K)
      (D : E.Connection) (h : E.Metric), Compatible D h →
    ∀ (s t : E.Section) (L : K →L[ℝ] ℝ),
    (CompactSpace M ∨ IsCompact (closure {x : M | coefficient h s t L x • X.val x ≠ 0})) →
    (∀ b : BoundaryGeometry g, IntegralIdentity g b.metric (parts C X D h s t L)
      (fun p => coefficient h s t L p.val * flux g b X p)) ∧
    (intrinsicBoundary M.presentation = ∅ → IntegralZero g (parts C X D h s t L))
end Specs.IndexGeometry.GEO12.Integration

open scoped CompactlySupported
open SmoothManifolds
namespace IndexGeometry.GEO12.Integration
open Geometry

def chartSum {M : Manifold} (P : ChartPartition M) (w : M → M → ℝ) :=
  ∑' i : P.indices,
    let a := P.center i
    let e := extChartAt M.model a
    ∫ z in e '' P.piece i, w a (e.symm z)

def weight {M : Manifold} (g : RiemannianMetric M) (a x : M) :=
  Real.sqrt (Matrix.of (fun i j => g.g x (chartFrame a x i) (chartFrame a x j))).det

def SameMetric {M : Manifold} (g : RiemannianMetric M)
    (G : P202.MetricData.RiemannianMetric M.presentation) : Prop :=
  ∀ x v w, P202.MetricData.pairing G x (Atlas.tangentEquiv M x v)
    (Atlas.tangentEquiv M x w) = g.g x v w

end IndexGeometry.GEO12.Integration

namespace Specs.IndexGeometry.GEO12.Integration
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Integration
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.Atlas
open TangentBundleData DensityIntegrationData LocalIntegrationData

def volumeComparison : Prop :=
  ∀ (M : Manifold) (g : RiemannianMetric M)
    (G : P202.MetricData.RiemannianMetric M.presentation), SameMetric g G →
    ∀ (P : ChartPartition M) (f : C_c(M, ℝ)),
    P202.VolumeData.integral G f = chartSum P (fun a x => f x * weight g a x)

def divergenceComparison : Prop :=
  ∀ (M : Manifold) (g : RiemannianMetric M)
    (G : P202.MetricData.RiemannianMetric M.presentation), SameMetric g G →
    ∀ (C : Connection (tangentBundle M.presentation)) (X : Field M.presentation)
      (Y : TangentField M), (∀ x v, pointDerivative C X.val x (tangentEquiv M x v) =
        tangentEquiv M x (leviCivita g Y x v)) →
    ∀ x, P202.ScalarData.divergence C X x = Geometry.divergence g Y x

def densityComparison : Prop :=
  ∀ (M : Manifold) (K : FiberCoordinates M.presentation)
    (ρ : CompactDensity M.presentation) (P : ChartPartition M) (w : M → M → ℝ),
    (∀ a x (hx : x ∈ (chart M a).source), w a x =
      MetricVolumeData.densityCoefficient K (chart M a) (M.compatible (chart_mem_atlas _ a))
        ⟨x,hx⟩ (ρ.field x)) →
    P202.VolumeData.densityIntegral M.presentation ρ = chartSum P w

def formComparison : Prop :=
  ∀ (M : Manifold) (o : Orientation M) (O : OrientationData.Orientation M.presentation)
    (s : OrientationData.SignedCharts M.presentation), OrientationData.RepresentsSignedCharts O.val s →
    ∀ (I : CompactTopForm M.presentation → ℝ), GlobalIntegrationData.IsIntegral O I →
    ∀ (K : FiberCoordinates M.presentation) (omega : CompactTopForm M.presentation)
      (α : ∀ x : M, FormAt x ℝ M.dim) (P : ChartPartition M),
    (∀ a x (hx : x ∈ (chart M a).source), chartSign o a x =
      OrientationData.signValue (s.sign (chart M a) (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩)) →
    (∀ a x (hx : x ∈ (chart M a).source), α x (chartFrame a x) =
      FormPullbackData.topCoefficient K (chart M a) (M.compatible (chart_mem_atlas _ a)) x hx omega.field) →
    I omega = integrateForm o P α

def complexFormComparison : Prop :=
  ∀ (M : Manifold) (o : Orientation M) (O : OrientationData.Orientation M.presentation)
    (s : OrientationData.SignedCharts M.presentation), OrientationData.RepresentsSignedCharts O.val s →
    ∀ (I : CompactTopForm M.presentation → ℝ), GlobalIntegrationData.IsIntegral O I →
    ∀ (K : FiberCoordinates M.presentation) (u v : CompactTopForm M.presentation)
      (α : ∀ x : M, FormAt x ℂ M.dim) (P : ChartPartition M),
    (∀ a x (hx : x ∈ (chart M a).source), chartSign o a x =
      OrientationData.signValue (s.sign (chart M a) (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩)) →
    (∀ a x (hx : x ∈ (chart M a).source), (α x (chartFrame a x)).re =
      FormPullbackData.topCoefficient K (chart M a) (M.compatible (chart_mem_atlas _ a)) x hx u.field) →
    (∀ a x (hx : x ∈ (chart M a).source), (α x (chartFrame a x)).im =
      FormPullbackData.topCoefficient K (chart M a) (M.compatible (chart_mem_atlas _ a)) x hx v.field) →
    (I u : ℂ) + (I v : ℂ) * Complex.I = integrateForm o P α
end Specs.IndexGeometry.GEO12.Integration

namespace Specs.IndexGeometry.GEO12.Integration
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Integration
open _root_.IndexGeometry.GEO12.Geometry _root_.IndexGeometry.GEO12.Atlas
open TangentBundleData DensityIntegrationData LocalIntegrationData
open BundleOperationsData ExteriorDerivativeData
set_option maxHeartbeats 1200000
def restriction : Prop := Specs.SmoothManifolds.Ch07.FormPullback.pullback_applyType.{0}

/-- The frame change law computes the density on the preferred coordinate vectors. -/
def positiveDensity : Prop :=
  ∀ (M : Manifold) (μ : PositiveDensity M) (f : C_c(M, ℝ))
    (K : FiberCoordinates M.presentation), ∃ ρ : CompactDensity M.presentation,
    ∀ a x (hx : x ∈ (chart M a).source),
      MetricVolumeData.densityCoefficient K (chart M a) (M.compatible (chart_mem_atlas _ a))
        ⟨x,hx⟩ (ρ.field x) =
      f x * (|(Matrix.of fun i j => (basis x).repr (chartFrame a x j) i).det| *
        μ.value x (basis x))

def signedCharts : Prop :=
  ∀ (M : Manifold) (o : Orientation M),
    ∃ (O : OrientationData.Orientation M.presentation) (s : OrientationData.SignedCharts M.presentation),
    OrientationData.RepresentsSignedCharts O.val s ∧
    ∀ a x (hx : x ∈ (chart M a).source), chartSign o a x =
      OrientationData.signValue (s.sign (chart M a) (M.compatible (chart_mem_atlas _ a)) ⟨x,hx⟩)

/-- Transport every real component, including the real and imaginary parts.
The last identity computes the actual Stokes derivative on arbitrary tuples
by differentiating on constant coordinate extensions. -/
 
def formTransport : Prop :=
  ∀ (M : Manifold) (C : CotangentBundle M.presentation) (k : ℕ)
    (V : Type) [RCLike V] (L : V →L[ℝ] ℝ) (α : ∀ x : M, FormAt x V k),
    (∀ U, IsOpen U → ∀ X : Fin k → TangentField M, (∀ i, VectorFieldOn M U (X i)) →
      ScalarOn M U (fun x => α x (fun i => X i x))) →
    ∃ omega : ExteriorData.Field M.presentation k,
      IsRegularField C 1 k omega ∧ ModelData.sectionSupport omega ⊆ ModelData.sectionSupport α ∧
      (∀ x v, ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) k (omega x) v =
        L (α x (fun i => (tangentEquiv M x).symm (v i)))) ∧
      ∀ η, HasExteriorDerivative C omega η → ∀ x (v : Fin (k+1) → Tangent M x),
      ExteriorData.evaluate (TangentData.TangentSpace M.presentation x) (k+1) (η x) (fun i => tangentEquiv M x (v i)) =
        L (∑ i : Fin (k+1), (-1 : ℝ)^i.val •
          mfderiv M.model 𝓘(ℝ, V)
            (fun y => α y (fun j => Geometry.extend x (i.removeNth v j) y)) x (v i))
end Specs.IndexGeometry.GEO12.Integration
