import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.CurvatureTransport
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0105
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0106
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0107
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0206
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0207
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0301
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MinimizingIndexForm
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Transport

noncomputable section
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
open SmoothManifolds.MaximalFlowData SmoothManifolds.BundleOperationsData
open P202.ConnectionData P202.LeviCivitaData P202.GeodesicData P202.ExponentialData
open P202.ConvexNormalData P202.CompletenessData P202.CompleteExponentialData
open P202.CurvatureData (CurvatureTensor RepresentsCurvature)
open Set
namespace Specs.IndexGeometry.GEO12.Geodesics
open _root_.IndexGeometry.GEO12 _root_.IndexGeometry.GEO12.Atlas
open _root_.IndexGeometry.GEO12.Transport
set_option maxHeartbeats 1200000

/-- Identify the metric, covariant derivative and curvature used by the flow. -/
def realization : Prop :=
  ∀ (M : Manifold) (g : RiemannianMetric M),
  ∃ (m : P202.MetricData.RiemannianMetric M.presentation)
    (C : Connection (tangentBundle M.presentation)) (T : CurvatureTensor M.presentation),
    Matches g m ∧ IsLeviCivita m C ∧ RepresentsCurvature C T ∧
    (∀ U : Set M, IsOpen U → ∀ Y, VectorFieldOn M U Y → ∀ x ∈ U, ∀ v,
      pointDerivative C (field Y) x (tangentEquiv M x v) =
        tangentEquiv M x (Geometry.leviCivita g Y x v)) ∧
    ∀ x u v w, T.val x (tangentEquiv M x u) (tangentEquiv M x v) (tangentEquiv M x w) =
      tangentEquiv M x (RAt g x u v w)

/-- Realize every real connection in the very frames used for transport.
Complex connections enter via the real form and its transported derivative. -/
def bundleConnection : Prop :=
  ∀ (M : Manifold) (B : SmoothBundle M ℝ) (D : B.Connection),
  ∃ (V : M → Type) (_grp : ∀ x, AddCommGroup (V x)) (_mod : ∀ x, Module ℝ (V x))
    (_top : TopologicalSpace (Bundle.TotalSpace (Euclidean B.rank) V))
    (G : SmoothManifolds.BundleData.SmoothVectorBundle M.presentation B.rank M V)
    (e : ∀ x, B.fiber x ≃ₗ[ℝ] V x) (C : Connection G),
    G.baseSet = B.patch ∧
    (∀ a x, x ∈ B.patch a → ∀ v, (G.trivialization a ⟨x, e x v⟩).2 = B.coord a x v) ∧
    ∀ (X : Field M.presentation) (s : Section G) (x : M),
      (C.cov X s).val x = e x (D.D (fun y => (e y).symm (s.val y)) x
        ((tangentEquiv M x).symm (X.val x)))

def parallel : Prop :=
  Geo0701.Specs.C0104.parallelExistsUnique.{0,0,0} ∧
  Geo0701.Specs.C0104.transportLinear.{0,0,0} ∧
  Geo0702.Core.Transport.SmoothTransportStatement.{0,0,0,0} ∧
  Geo0702.Core.Transport.ParallelFrameStatement.{0,0,0}

/-- The boundaryless smooth atlas convention of GEO-07. All flow assertions
use the maximal family, with no global existence assumption. -/
def flow : Prop :=
  Geo0701.C0105.family_existsType.{0} ∧ Geo0701.C0105.maximal_uniqueType.{0} ∧
  Geo0701.C0105.domain_open_smoothType.{0} ∧ Geo0701.C0105.affine_geodesicType.{0} ∧
  Geo0701.C0105.constant_speedType.{0} ∧ Geo0701.C0106.smooth.{0} ∧
  Geo0701.C0106.radialIdentity.{0} ∧ Geo0701.C0106.derivativeZero.{0} ∧
  Geo0701.C0106.normalChartExists.{0} ∧ Geo0701.C0106.normalChartIdentities.{0} ∧
  Geo0701.C0107.gaussNormalType.{0} ∧ Geo0701.C0106.differentialEqGauss.{0} ∧
  Geo0701.C0206.radialJacobiField.{0}

def variation : Prop :=
  Geo0701Specs.C0207.smoothType.{0} ∧ Geo0701Specs.C0207.fixedEndpointsType.{0} ∧
  Geo0701Specs.C0207.piecewiseType.{0} ∧
  P202Specs.Geometry.MinimizingIndexForm.indexForm_nonnegType.{0}

/-- One radius for all centers, with a joint smooth logarithm locally
around every closed tangent disk, also for disconnected compact bases. -/
def uniformRadius : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X]
    (S : SmoothManifold n .euclidean X) (g : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)) (F : CurveFamily (Phase S)),
    IsLeviCivita g C → P202.GeodesicData.IsMaximalFamily S C F →
    ∃ r : ℝ, 0 < r ∧ ∀ p : X,
    ∃ h : OpenPartialHomeomorph (Phase S) (X × X),
      h.source ⊆ exponentialDomain F ∧ EqOn h (endpointMap S F) h.source ∧
      ManifoldSmoothOn (phaseManifold S).smoothStructure.val (endpointAtlas S) h h.source ∧
      ManifoldSmoothOn (endpointAtlas S) (phaseManifold S).smoothStructure.val h.symm h.target ∧
      ∀ v : SmoothManifolds.TangentData.TangentSpace S p, P202.MetricData.tangentNorm g p v ≤ r →
        (⟨p, v⟩ : Phase S) ∈ h.source

def complete : Prop :=
  ∀ {n : ℕ} {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (S : SmoothManifold n .euclidean X) (g : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)), IsLeviCivita g C →
    (CompactSpace X → LengthMetricComplete g) ∧
    (LengthMetricComplete g →
      (∀ p r, IsCompact {q | lengthDistance g p q ≤ r} ∧
        IsCompact (closure {q | lengthDistance g p q < r})) ∧
      ∀ F, P202.GeodesicData.IsMaximalFamily S C F → ∀ p, MinimizingGeodesicsFrom g C F p)

/-- Change the presentation, without restricting the kind of the original
atlas. The isometry to the original tangent spaces is the identity map's
actual differential followed by the inverse tangent comparison. -/
def boundaryless : Prop :=
  ∀ (M : Manifold) (g : RiemannianMetric M), M.model.boundary M = ∅ →
  ∃ (S : SmoothManifold M.dim .euclidean M)
    (m : P202.MetricData.RiemannianMetric S)
    (C : Connection (tangentBundle S)) (T : CurvatureTensor S)
    (F : CurveFamily (Phase S))
    (e : ∀ p, SmoothManifolds.TangentData.TangentSpace S p ≃ₗ[ℝ]
      SmoothManifolds.TangentData.TangentSpace M.presentation p),
    IsSmoothMap M.presentation S id ∧ IsSmoothMap S M.presentation id ∧
    (∀ p, SmoothManifolds.DifferentialData.IsDifferential S M.presentation id p
      (e p).toLinearMap) ∧
    (∀ p v w, P202.MetricData.pairing m p v w =
      g.g p ((tangentEquiv M p).symm (e p v)) ((tangentEquiv M p).symm (e p w))) ∧
    IsLeviCivita m C ∧ RepresentsCurvature C T ∧ P202.GeodesicData.IsMaximalFamily S C F

end Specs.IndexGeometry.GEO12.Geodesics
