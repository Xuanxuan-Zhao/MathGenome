import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Geodesics
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0301
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0302

set_option autoImplicit false

namespace Specs.Geo0702.Core.Complete

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData SmoothManifolds.MaximalFlowData
open P202.MetricData (RiemannianMetric pairing tangentNorm)
open P202.CurveData (PiecewiseC1Curve length)
open P202.GeodesicData (Phase)
open P202.CompletenessData (LengthMetricComplete)
open P202.HopfRinowData (GeodesicallyComplete)
open P202.CompleteExponentialData (FullExponentialAt lengthDistance)
open P202.CoveringMetricData (SmoothCovering ComponentwiseComplete)
open P202.CompleteLocalIsometryData (SmoothEvenlyCovered)
open Specs.Geo0702.Core.Geodesics

universe u v

abbrev lengthMetricCompleteValue := @LengthMetricComplete
def LengthMetricCompleteType := type_of% (@lengthMetricCompleteValue.{u})

abbrev geodesicallyCompleteValue := @GeodesicallyComplete
def GeodesicallyCompleteType := type_of% (@geodesicallyCompleteValue.{u})

abbrev componentwiseCompleteValue := @ComponentwiseComplete
def ComponentwiseCompleteType := type_of% (@componentwiseCompleteValue.{u})

abbrev smoothCoveringValue := @SmoothCovering
def SmoothCoveringType := type_of% (@smoothCoveringValue.{u})

def CompleteIffGeodesicallyComplete : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, ∀ g : RiemannianMetric S,
    LengthMetricComplete g ↔ GeodesicallyComplete S (leviCivitaConnectionValue g)

def CompleteIffClosedBoundedCompact : Prop :=
  ∀ {n : ℕ} {M : Type u} [t : TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, ∀ g : RiemannianMetric S,
    LengthMetricComplete g ↔
      ∃ d : MetricSpace M, d.toUniformSpace.toTopologicalSpace = t ∧
        (∀ p q, @dist M d.toDist p q = lengthDistance g p q) ∧
        (∀ K : Set M, IsClosed K → @Bornology.IsBounded M d.toBornology K → IsCompact K)

def CompleteOfFullExponential : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, ∀ (g : RiemannianMetric S) (p : M),
    FullExponentialAt (riemannianGeodesicFamilyValue g) p → LengthMetricComplete g

/-- Every phase of the canonical family has all real times in its actual domain. -/
def CompleteGeodesicDomain : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, ∀ g : RiemannianMetric S, LengthMetricComplete g →
    ∀ w : Phase S, ((riemannianGeodesicFamilyValue g).interval w).carrier = univ

/-- An initial vector in the time-one domain attains the distance. -/
def MinimizingInitialVectorExists : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, ∀ g : RiemannianMetric S, LengthMetricComplete g → ∀ p q : M,
    ∃ v : {v : TangentSpace S p //
      (⟨p, v⟩ : Phase S) ∈ exponentialDomainValue (riemannianGeodesicFamilyValue g)},
      exponentialAtValue (riemannianGeodesicFamilyValue g) p v = q ∧
        tangentNorm g p v.val = lengthDistance g p q

/-- The compact affine segment joins the given endpoints and its position
curve realizes the length distance, with the constant segment at equal endpoints. -/
def MinimizingGeodesicSegmentExists : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, ∀ g : RiemannianMetric S, LengthMetricComplete g → ∀ p q : M,
    ∃ (γ : Segment (leviCivitaConnectionValue g) 0 1) (c : PiecewiseC1Curve S 0 1),
      (γ.phase γ.left).1 = p ∧ (γ.phase γ.right).1 = q ∧
      (∀ s : Icc (0 : ℝ) 1, c s.val = (γ.phase s).1) ∧
      length g c = lengthDistance g p q ∧
      (q = p → (γ.phase γ.left).2 = 0 ∧ ∀ s, (γ.phase s).1 = p)

def ComponentwiseCompleteIff : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M}, ∀ g : RiemannianMetric S, ComponentwiseComplete g ↔ LengthMetricComplete g

def CoveringIff : Prop :=
  ∀ {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Y),
    P202Specs.Topology.Covering f ↔ IsCoveringMap f ∧ Function.Surjective f

/-- The smooth covering convention uses exactly the supplied maximal atlases. -/
def SmoothCoveringIff : Prop :=
  ∀ {n : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (S : SmoothManifold n .euclidean X) (T : SmoothManifold n .euclidean Y) (f : X → Y),
      SmoothCovering S T f ↔
        Function.Surjective f ∧ SmoothManifolds.CoveringData.IsSmoothCovering S T f

def CompleteLocalIsometry : Prop :=
  ∀ {n m : ℕ} {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    [ConnectedSpace X] [ConnectedSpace Y]
    {S : SmoothManifold n .euclidean X} {T : SmoothManifold m .euclidean Y}
    {g : RiemannianMetric S} {h : RiemannianMetric T} {f : X → Y},
    Specs.Geo0702.Core.Metric.localIsometryValue g h f → LengthMetricComplete g →
      IsCoveringMap f ∧ Function.Surjective f ∧
        ∀ y : Y, ∃ U : Set Y, y ∈ U ∧ SmoothEvenlyCovered S T f U

def CoveringComplete : Prop :=
  ∀ {n : ℕ} {E B : Type u} [TopologicalSpace E] [TopologicalSpace B]
    (T : SmoothManifold n .euclidean E) (S : SmoothManifold n .euclidean B)
    (p : E → B) (hp : SmoothCovering T S p) (g : RiemannianMetric S),
    ComponentwiseComplete g →
      ∃ h : RiemannianMetric T, Specs.Geo0702.Core.Metric.localIsometryValue h g p ∧
        (∀ x v w, pairing h x v w = pairing g (p x)
          (SmoothManifolds.differential T S p hp.2.1 x v)
          (SmoothManifolds.differential T S p hp.2.1 x w)) ∧
        ComponentwiseComplete h

end Specs.Geo0702.Core.Complete
