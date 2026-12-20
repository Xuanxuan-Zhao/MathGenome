import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Base
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PseudoMetricData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.PiecewiseCurves
import Mathlib.Topology.Connected.Basic

set_option autoImplicit false

namespace Specs.Geo0702.Causal.Conventions

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.TangentBundleData
open _root_.SmoothManifolds.PathIntegrationData
  _root_.Geo0701.PseudoMetricData.Specs _root_.P202.MetricData
open _root_.P202.CurveData (HasVelocityAt velocity)
open Set MeasureTheory
open scoped Topology

universe u

variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- A single index describes the signature on every fiber, including across components. -/
def HasSignature (g : PseudoMetric S) (index : ℕ) : Prop :=
  index ≤ n ∧ ∀ p : M, ∃ e : Module.Basis (Fin n) ℝ (TangentSpace S p),
    ∀ i j, g.form p (e i) (e j) =
      if i = j then (if i.val < index then -1 else 1) else 0

structure PseudoRiemannianMetric (S : SmoothManifold n .euclidean M) where
  toPseudoMetric : PseudoMetric S
  fixedSignature : ∃ index, HasSignature toPseudoMetric index

structure LorentzMetric (S : SmoothManifold n .euclidean M) where
  toPseudoMetric : PseudoMetric S
  dimension : 2 ≤ n
  signature : HasSignature toPseudoMetric 1

def IsTimelike (g : PseudoMetric S) {p : M} (v : TangentSpace S p) : Prop :=
  v ≠ 0 ∧ g.form p v v < 0

def IsNull (g : PseudoMetric S) {p : M} (v : TangentSpace S p) : Prop :=
  v ≠ 0 ∧ g.form p v v = 0

def IsSpacelike (g : PseudoMetric S) {p : M} (v : TangentSpace S p) : Prop :=
  v ≠ 0 ∧ 0 < g.form p v v

def IsCausal (g : PseudoMetric S) {p : M} (v : TangentSpace S p) : Prop :=
  IsTimelike g v ∨ IsNull g v

/-- Pull back the finite-dimensional topology through an actual tangent chart. -/
@[instance_reducible]
noncomputable def fiberTopology (S : SmoothManifold n .euclidean M) (p : M) :
    TopologicalSpace (TangentSpace S p) :=
  let cover := S.smoothStructure.property.1.1 p
  let e := Classical.choose cover
  let he := Classical.choose_spec cover
  TopologicalSpace.induced
    ((tangentStructure S).fiberCoordinates.equiv e he.1 p he.2)
    (inferInstance : TopologicalSpace (Euclidean n))

/-- Continuity of the choice is openness in the canonical tangent total space. -/
structure TimeOrientation (g : LorentzMetric S) where
  future : (p : M) → Set (TangentSpace S p)
  component : ∀ p, ∃ v : TangentSpace S p, IsTimelike g.toPseudoMetric v ∧
    future p = @connectedComponentIn _ (fiberTopology S p)
      {w | IsTimelike g.toPseudoMetric w} v
  open_future : @IsOpen (TotalSpace S) (tangentStructure S).topology
    {z | z.2 ∈ future z.1}

def TimeOrientation.past {g : LorentzMetric S} (o : TimeOrientation g) (p : M) :
    Set (TangentSpace S p) :=
  {v | -v ∈ o.future p}

def TimeOrientation.closedFuture {g : LorentzMetric S} (o : TimeOrientation g) (p : M) :
    Set (TangentSpace S p) :=
  @closure _ (fiberTopology S p) (o.future p)

def TimeOrientation.futureCausal {g : LorentzMetric S} (o : TimeOrientation g) (p : M) :
    Set (TangentSpace S p) :=
  o.closedFuture p \ {0}

structure Spacetime (S : SmoothManifold n .euclidean M) where
  metric : LorentzMetric S
  timeOrientation : TimeOrientation metric
  connected : ConnectedSpace M

/-- Relative local Lipschitz continuity tested inside a chart of the given atlas. -/
def LocallyLipschitzInChartsOn (S : SmoothManifold n .euclidean M)
    (c : ℝ → M) (J : Set ℝ) : Prop :=
  ContinuousOn c J ∧
    ∀ t ∈ J, ∃ e ∈ S.smoothStructure.val, c t ∈ e.source ∧
      ∃ U ∈ 𝓝[J] t, MapsTo c U e.source ∧
        ∃ K, LipschitzOnWith K (fun s => (e (c s)).val) U

/-- The endpoints are irrelevant to the velocity test, but are included in the
relative local Lipschitz condition. The closed cone allows pauses. -/
def IsFutureCausalOn {g : LorentzMetric S} (o : TimeOrientation g)
    (c : ℝ → M) (a b : ℝ) : Prop :=
  a ≤ b ∧ LocallyLipschitzInChartsOn S c (Icc a b) ∧
    ∀ᵐ t ∂(volume.restrict (Ioo a b)),
      HasVelocityAt S c t (velocity S c t) ∧ velocity S c t ∈ o.closedFuture (c t)

/-- Causality on a general interval is imposed on each compact subinterval. -/
def IsFutureCausalOnInterval {g : LorentzMetric S} (o : TimeOrientation g)
    (c : ℝ → M) (J : Set ℝ) : Prop :=
  OrdConnected J ∧ ∀ a b : ℝ, a ≤ b → Icc a b ⊆ J → IsFutureCausalOn o c a b

noncomputable def lorentzianSpeed (g : PseudoMetric S) (c : ℝ → M) (t : ℝ) : ℝ :=
  Real.sqrt (-g.form (c t) (velocity S c t) (velocity S c t))

noncomputable def lorentzianLength (g : PseudoMetric S) (c : ℝ → M) (a b : ℝ) : ℝ :=
  ∫ t in a..b, lorentzianSpeed g c t

/-- A single subdivision witnesses smoothness and the future timelike derivative
on each piece. The derivative at a corner is tested from both adjacent pieces. -/
def IsFutureTimelikeOn {g : LorentzMetric S} (o : TimeOrientation g)
    (c : ℝ → M) (a b : ℝ) : Prop :=
  a < b ∧ ContinuousOn c (Icc a b) ∧
    ∃ s : Subdivision a b, ∀ i < s.count,
      SmoothOnInterval S c (s.point i) (s.point (i + 1)) ∧
        ∀ t ∈ Icc (s.point i) (s.point (i + 1)),
          ∃ v ∈ o.future (c t), CurveRepresentsDerivation S (c t)
            (sideAt (s.point i) (s.point (i + 1)) t) (fun h => c (t + h)) v

/-- The future timelike connector condition on the common based-path data. -/
def IsFutureTimelikeConnector {g : LorentzMetric S} (o : TimeOrientation g)
    {a b : ℝ} {p q : M} (c : _root_.Geo0702.BasedPath S a b p q) : Prop :=
  IsFutureTimelikeOn o (IccExtend c.val.ordered c.val.toFun) a b

abbrev HasSignatureType := type_of% (@HasSignature)
abbrev PseudoRiemannianMetricType := type_of% (@PseudoRiemannianMetric)
abbrev PseudoRiemannianMetricValue : PseudoRiemannianMetricType := @PseudoRiemannianMetric
abbrev LorentzMetricType := type_of% (@LorentzMetric)
abbrev LorentzMetricValue : LorentzMetricType := @LorentzMetric
abbrev IsTimelikeType := type_of% (@IsTimelike)
abbrev IsNullType := type_of% (@IsNull)
abbrev IsSpacelikeType := type_of% (@IsSpacelike)
abbrev IsCausalType := type_of% (@IsCausal)
abbrev fiberTopologyType := type_of% (@fiberTopology)
abbrev TimeOrientationType := type_of% (@TimeOrientation)
abbrev TimeOrientationValue : TimeOrientationType := @TimeOrientation
abbrev TimeOrientation.pastType := type_of% (@TimeOrientation.past)
abbrev TimeOrientation.closedFutureType := type_of% (@TimeOrientation.closedFuture)
abbrev TimeOrientation.futureCausalType := type_of% (@TimeOrientation.futureCausal)
abbrev SpacetimeType := type_of% (@Spacetime)
abbrev SpacetimeValue : SpacetimeType := @Spacetime
abbrev LocallyLipschitzInChartsOnType := type_of% (@LocallyLipschitzInChartsOn)
abbrev IsFutureCausalOnType := type_of% (@IsFutureCausalOn)
abbrev IsFutureCausalOnIntervalType := type_of% (@IsFutureCausalOnInterval)
abbrev lorentzianSpeedType := type_of% (@lorentzianSpeed)
abbrev lorentzianLengthType := type_of% (@lorentzianLength)
abbrev IsFutureTimelikeOnType := type_of% (@IsFutureTimelikeOn)
abbrev IsFutureTimelikeConnectorType := type_of% (@IsFutureTimelikeConnector)

end Specs.Geo0702.Causal.Conventions
