import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Causal.Conventions
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ConvexNormalNeighborhoods
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialJacobi
import Mathlib.Analysis.Convex.Star

set_option autoImplicit false

namespace Specs.Geo0702.Causal.NormalData

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.MapData
  SmoothManifolds.TangentData SmoothManifolds.TangentBundleData SmoothManifolds.MaximalFlowData
open P202.ConnectionData P202.GeodesicData P202.ExponentialData
open P202.ExponentialJacobiData (castTangent fiberDifferential selectedCoordinates)
open P202.ConvexNormalData (endpointAtlas)
open P202.MetricData (RiemannianMetric tangentNorm tangentStructure)
open _root_.Geo0701.PseudoMetricData.Specs (PseudoMetric)
open Specs.Geo0702.Causal.Conventions (LorentzMetric TimeOrientation fiberTopology)
open Set
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M}

/-- The phase curve on the closed unit interval is the restriction of an affine
geodesic on an open interval. Only the restricted curve must stay in the neighborhood. -/
def IsAffineSegmentIn (C : Connection (tangentBundle S)) (U : Set M)
    (p q : M) (γ : ℝ → Phase S) : Prop :=
  (γ 0).1 = p ∧ (γ 1).1 = q ∧
  MapsTo (fun t => (γ t).1) (Icc 0 1) U ∧
  ∃ (J : D13Unified.OpenTimeInterval) (η : ℝ → Phase S),
    Icc 0 1 ⊆ J.carrier ∧ IsGeodesicOn S C J.carrier η ∧ EqOn γ η (Icc 0 1)

/-- Smoothness in the original base charts and linear tangent-fiber coordinates.
The source domains are open subsets of the base and the fiber, respectively. -/
def SmoothFiberInversePair (p : M) (U : Set M) (V : Set (TangentSpace S p))
    (L : M → TangentSpace S p) (E : TangentSpace S p → M) : Prop :=
  @ContinuousOn _ _ inferInstance (fiberTopology S p) L U ∧
  @ContinuousOn _ _ (fiberTopology S p) inferInstance E V ∧
  (∀ c ∈ S.smoothStructure.val, ∀ q ∈ U ∩ c.source,
    LocalCoordinateExtension (⊤ : ℕ∞) (fun z => (c z).val)
      (fun z => selectedCoordinates S p (L z)) q) ∧
  ∀ d ∈ S.smoothStructure.val, ∀ v ∈ V, E v ∈ d.source →
    ContDiffAt ℝ (⊤ : ℕ∞)
      (fun x : Euclidean n => (d (E ((selectedCoordinates S p).symm x))).val)
      (selectedCoordinates S p v)

/-- Convex normal data for a connection. The values of the ambient representative
of the logarithm off the open set of endpoint pairs are immaterial. -/
structure ConvexNormalNeighborhood (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)) (U : Set M) where
  maximalFamily : IsMaximalFamily S C F
  isOpen : IsOpen U
  log : (p : M) → M → TangentSpace S p
  logSmooth : ManifoldSmoothOn (endpointAtlas S) (phaseManifold S).smoothStructure.val
    (fun z : M × M => (⟨z.1, log z.1 z.2⟩ : Phase S)) (U ×ˢ U)
  timeOne : ∀ p ∈ U, ∀ q ∈ U, (⟨p, log p q⟩ : Phase S) ∈ exponentialDomain F
  segment : ∀ p ∈ U, ∀ q ∈ U, IsAffineSegmentIn C U p q (F.curve ⟨p, log p q⟩)
  segment_unique : ∀ p ∈ U, ∀ q ∈ U, ∀ γ, IsAffineSegmentIn C U p q γ →
    EqOn γ (F.curve ⟨p, log p q⟩) (Icc 0 1)
  fiberOpen : ∀ p ∈ U, @IsOpen _ (fiberTopology S p) (log p '' U)
  fiberZero : ∀ p ∈ U, 0 ∈ log p '' U
  fiberStarConvex : ∀ p ∈ U, StarConvex ℝ 0 (log p '' U)
  fiberSmooth : ∀ p ∈ U,
    SmoothFiberInversePair p U (log p '' U) (log p) (fiberExponential F p)

variable {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}

namespace ConvexNormalNeighborhood

def fiberDomain (N : ConvexNormalNeighborhood C F U) (p : U) : Set (TangentSpace S p.val) :=
  N.log p '' U

/-- Squared radial energy, represented by a total function for use in ambient
derivative expressions at points of the open neighborhood. -/
def logEnergy (N : ConvexNormalNeighborhood C F U) (g : PseudoMetric S) (p q : M) : ℝ :=
  g.form p (N.log p q) (N.log p q)

/-- The fiber differential takes values at the endpoint of the exponential.
Transport along the segment's endpoint equality places it in the tangent fiber at q. -/
noncomputable def radialVector (N : ConvexNormalNeighborhood C F U) (p q : U) :
    TangentSpace S q.val :=
  castTangent S (N.segment p p.property q q.property).2.1
    (fiberDifferential S F p (N.log p q) (N.log p q))

def futureTimelikeLog (N : ConvexNormalNeighborhood C F U)
    {g : LorentzMetric S} (o : TimeOrientation g) (p : U) : Set U :=
  {q | N.log p q ∈ o.future p}

def closedFutureLog (N : ConvexNormalNeighborhood C F U)
    {g : LorentzMetric S} (o : TimeOrientation g) (p : U) : Set U :=
  {q | N.log p q ∈ o.closedFuture p}

noncomputable def radialTime (N : ConvexNormalNeighborhood C F U)
    {g : LorentzMetric S} (o : TimeOrientation g) (p : U) (q : N.futureTimelikeLog o p) : ℝ :=
  Real.sqrt (-N.logEnergy g.toPseudoMetric p q.val)

noncomputable def radialLength (N : ConvexNormalNeighborhood C F U)
    {g : LorentzMetric S} (o : TimeOrientation g) (p : U) (q : N.closedFutureLog o p) : ℝ :=
  Real.sqrt (-N.logEnergy g.toPseudoMetric p q.val)

end ConvexNormalNeighborhood

/-- For causal comparison the convex normal set lies within a relatively compact
chart with a coordinate whose differential has the uniform future cone bound. -/
def IsInTimeChart {g : LorentzMetric S} (o : TimeOrientation g) (h : RiemannianMetric S)
    (U : Set M) : Prop :=
  ∃ (c : ModelChart n .euclidean M) (hc : c ∈ S.smoothStructure.val),
    U ⊆ c.source ∧ IsCompact (closure c.source) ∧
    ∃ (i : Fin n) (b : ℝ), 0 < b ∧
      ∀ (p : M) (hp : p ∈ c.source) (v : TangentSpace S p),
        v ∈ o.closedFuture p →
        b * tangentNorm h p v ≤
          ((tangentStructure S).fiberCoordinates.equiv c hc p hp v) i

def FiberInverseLaws : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {C : Connection (tangentBundle S)} {F : CurveFamily (Phase S)} {U : Set M}
    (N : ConvexNormalNeighborhood C F U) (p : U),
    MapsTo (fiberExponential F p) (N.fiberDomain p) U ∧
    LeftInvOn (fiberExponential F p) (N.log p) U ∧
    LeftInvOn (N.log p) (fiberExponential F p) (N.fiberDomain p) ∧
    ∀ v ∈ N.fiberDomain p, (⟨p.val, v⟩ : Phase S) ∈ exponentialDomain F

abbrev IsAffineSegmentInType := type_of% (@IsAffineSegmentIn)
abbrev SmoothFiberInversePairType := type_of% (@SmoothFiberInversePair)
abbrev ConvexNormalNeighborhoodType := type_of% (@ConvexNormalNeighborhood)
abbrev convexNormalNeighborhoodValue : ConvexNormalNeighborhoodType :=
  @ConvexNormalNeighborhood
abbrev ConvexNormalNeighborhood.fiberDomainType := type_of% (@ConvexNormalNeighborhood.fiberDomain)
abbrev ConvexNormalNeighborhood.logEnergyType := type_of% (@ConvexNormalNeighborhood.logEnergy)
abbrev ConvexNormalNeighborhood.radialVectorType := type_of% (@ConvexNormalNeighborhood.radialVector)
abbrev ConvexNormalNeighborhood.futureTimelikeLogType := type_of% (@ConvexNormalNeighborhood.futureTimelikeLog)
abbrev ConvexNormalNeighborhood.closedFutureLogType := type_of% (@ConvexNormalNeighborhood.closedFutureLog)
abbrev ConvexNormalNeighborhood.radialTimeType := type_of% (@ConvexNormalNeighborhood.radialTime)
abbrev ConvexNormalNeighborhood.radialLengthType := type_of% (@ConvexNormalNeighborhood.radialLength)
abbrev IsInTimeChartType := type_of% (@IsInTimeChart)

end Specs.Geo0702.Causal.NormalData
