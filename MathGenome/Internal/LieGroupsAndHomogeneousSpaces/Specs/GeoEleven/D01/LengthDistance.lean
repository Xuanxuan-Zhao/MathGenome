import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GenomeMetrics
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CompleteExponentialMinimizers
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.MetricGeodesicCompleteness

open Set Filter
open scoped Manifold ContDiff Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.CurveData P202.CompleteExponentialData P202.CompletenessData
open P202.MetricData (tangentStructure)
open _root_.GeoEleven (RiemannianMetricData)
open _root_.GeoEleven.GenomeAtlas _root_.GeoEleven.GenomeTangent
open Specs.GeoEleven.GenomeMetrics Specs.GeoEleven.RiemannianDefs

namespace Specs.GeoEleven.LengthDistance

universe u
variable {E F : Type*} {M N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  {n m : ℕ} {A : E ≃L[ℝ] Euclidean n} {B : F ≃L[ℝ] Euclidean m}
  {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
  {a b : ℝ}

local notation "IE" => 𝓘(ℝ, E)
local notation "IF" => 𝓘(ℝ, F)
local notation "IR" => 𝓘(ℝ, ℝ)
local notation "Metric" => P202.MetricData.RiemannianMetric

/-- On each closed piece the chart representative has a local C¹ extension at
every parameter, including each endpoint. Different pieces may give different
derivatives at a common endpoint. -/
def coordinateC1OnDef (c : ℝ → M) (J : Set ℝ) : Prop :=
  ∀ t ∈ J, ∃ e ∈ IsManifold.maximalAtlas IE ∞ M, c t ∈ e.source ∧
    ∃ x : ℝ → E, ContDiffAt ℝ 1 x t ∧ x t = e (c t) ∧
      (fun s => e (c s)) =ᶠ[𝓝[J] t] x

def piecewiseC1Def (a b : ℝ) (c : ℝ → M) : Prop :=
  a ≤ b ∧ ContinuousOn c (Icc a b) ∧
    ∃ (k : ℕ) (node : Fin (k + 1) → ℝ), Monotone node ∧
      node 0 = a ∧ node (Fin.last k) = b ∧
      ∀ i : Fin k, coordinateC1OnDef (E := E) c (Icc (node i.castSucc) (node i.succ))

noncomputable def speedDef (g : RiemannianMetricData (M := M) IE)
    (c : ℝ → M) (t : ℝ) : ℝ :=
  let v := mfderiv IR IE c t (1 : ℝ)
  Real.sqrt (g.inner (c t) v v)

noncomputable def lengthDef (g : RiemannianMetricData (M := M) IE)
    (a b : ℝ) (c : ℝ → M) : ℝ :=
  ∫ t in a..b, speedDef g c t

noncomputable def distanceDef (g : RiemannianMetricData (M := M) IE) (p q : M) : ℝ :=
  sInf {L : ℝ | ∃ (a b : ℝ) (c : ℝ → M), piecewiseC1Def (E := E) a b c ∧
    c a = p ∧ c b = q ∧ L = lengthDef g a b c}

def completeDef (g : RiemannianMetricData (M := M) IE) : Prop :=
  ∃ d : MetricSpace M, d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) ∧
    (∀ p q, @dist M d.toDist p q = distanceDef g p q) ∧ @CompleteSpace M d.toUniformSpace

def coordinateC1OnType := type_of% @coordinateC1OnDef
def piecewiseC1Type := type_of% @piecewiseC1Def
def speedType := type_of% @speedDef
def lengthType := type_of% @lengthDef
def distanceType := type_of% @distanceDef
def completeType := type_of% @completeDef

def coordinateC1OnValue : coordinateC1OnType := @coordinateC1OnDef
def piecewiseC1Value : piecewiseC1Type := @piecewiseC1Def
noncomputable def speedValue : speedType := @speedDef
noncomputable def lengthValue : lengthType := @lengthDef
noncomputable def distanceValue : distanceType := @distanceDef
def completeValue : completeType := @completeDef

def coordinateC1On_iffAt : Prop :=
  Matches A S → ∀ (c : ℝ → M) (J : Set ℝ),
    coordinateC1OnDef (E := E) c J ↔ CoordinateC1On S c J

def piecewiseC1_iffAt : Prop :=
  Matches A S → ∀ (a b : ℝ) (c : ℝ → M),
    piecewiseC1Def (E := E) a b c ↔ ∃ d : PiecewiseC1Curve S a b, d.toFun = c

/-- Compare the tangent represented by a chart derivative within a nontrivial
closed interval to the Mathlib derivative within that same interval. -/
def velocityWithin_agreesAt : Prop :=
  Matches A S → ∀ (L : FiberComparison E S), (∀ p, Evaluates p (L p)) →
  ∀ (c : ℝ → M) (a b : ℝ) (t : ℝ), a < b → t ∈ Icc a b →
    ContinuousWithinAt c (Icc a b) t →
    ∀ (e : ModelChart n .euclidean M) (he : e ∈ S.smoothStructure.val)
      (hp : c t ∈ e.source) (v : SmoothManifolds.TangentData.TangentSpace S (c t)),
      HasDerivWithinAt (fun s => (e (c s)).val)
        ((tangentStructure S).fiberCoordinates.equiv e he (c t) hp v) (Icc a b) t →
      v = L (c t) (mfderivWithin IR IE c (Icc a b) t (1 : ℝ))

def length_agreesAt : Prop :=
  Matches A S → ∀ (L : FiberComparison E S), (∀ p, Evaluates p (L p)) →
  ∀ (g : RiemannianMetricData (M := M) IE) (G : Metric S), PairingsAgree L g G →
  ∀ (a b : ℝ) (c : PiecewiseC1Curve S a b),
    lengthDef g a b c.toFun = P202.CurveData.length G c

def distance_agreesAt : Prop :=
  Matches A S → ∀ (L : FiberComparison E S), (∀ p, Evaluates p (L p)) →
  ∀ (g : RiemannianMetricData (M := M) IE) (G : Metric S), PairingsAgree L g G →
  ∀ p q, distanceDef g p q = lengthDistance G p q

def complete_iffAt : Prop :=
  Matches A S → ∀ (L : FiberComparison E S), (∀ p, Evaluates p (L p)) →
  ∀ (g : RiemannianMetricData (M := M) IE) (G : Metric S), PairingsAgree L g G →
    (completeDef g ↔ LengthMetricComplete G)

def distance_metricAt [PreconnectedSpace M] [FiniteDimensional ℝ E]
    [T2Space M] [SecondCountableTopology M] : Prop :=
  ∀ g : RiemannianMetricData (M := M) IE,
    ∃ d : MetricSpace M, d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace M) ∧
      ∀ p q, @dist M d.toDist p q = distanceDef g p q

def distance_isometryAt [PreconnectedSpace M] [PreconnectedSpace N]
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    [T2Space M] [SecondCountableTopology M] [T2Space N] [SecondCountableTopology N] : Prop :=
  ∀ (g : RiemannianMetricData (M := M) IE) (h : RiemannianMetricData (M := N) IF)
    (f : RiemannianIsometryValue g h) (p q : M),
    distanceDef h (f.val p) (f.val q) = distanceDef g p q

def coordinateC1On_iffType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {A : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    coordinateC1On_iffAt (A := A) (S := S)

def piecewiseC1_iffType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {A : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    piecewiseC1_iffAt (A := A) (S := S)

def velocityWithin_agreesType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {A : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    velocityWithin_agreesAt (A := A) (S := S)

def length_agreesType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {A : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    length_agreesAt (A := A) (S := S)

def distance_agreesType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {A : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    distance_agreesAt (A := A) (S := S)

def complete_iffType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    {n : ℕ} {A : E ≃L[ℝ] Euclidean n} {S : SmoothManifold n .euclidean M},
    complete_iffAt (A := A) (S := S)

def distance_metricType : Prop :=
  ∀ {E : Type*} {M : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [PreconnectedSpace M] [FiniteDimensional ℝ E] [T2Space M] [SecondCountableTopology M],
    distance_metricAt (E := E) (M := M)

def distance_isometryType : Prop :=
  ∀ {E F : Type*} {M N : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
    [PreconnectedSpace M] [PreconnectedSpace N] [FiniteDimensional ℝ E]
    [FiniteDimensional ℝ F] [T2Space M] [SecondCountableTopology M]
    [T2Space N] [SecondCountableTopology N],
    distance_isometryAt (E := E) (F := F) (M := M) (N := N)

end Specs.GeoEleven.LengthDistance
