import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HSequenceSurjection
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HConvergence
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HOpenDense

/-! Canonical changes of origin for the boundary and compactification in D01.04. -/

namespace Geo05.ChangeOriginSpec

open Filter Metric
open scoped Topology
open EndpointSpaceSpec (EndpointSpace ofPoint ofBoundary)
open RayClassSpec (RayBoundary rayClass)
open SegmentSpec (Geodesic GeodesicRay)
open HSlimSpec (ProductInequality)
open HTripodSpec (UniformTripodFiberBound)
open HMixedProductsSpec (PointOrRay MixedProductsDiverge extendedGromovProduct)
open SequenceClassSpec (raySamples)

universe u

variable {X : Type u} [MetricSpace X] {o p : X}

/-- Representatives match when their finite points coincide or their ray samples
have mutually diverging products. -/
def Matches (a : PointOrRay o) (b : PointOrRay p) : Prop :=
  match a, b with
  | .inl x, .inl y => x = y
  | .inr r, .inr s => MixedProductsDiverge o (raySamples r) (raySamples s)
  | _, _ => False

def extendedProduct_tendsto_iff : Prop :=
  ∀ {X : Type u} [MetricSpace X] {o p : X} {κ : ℝ},
    ProductInequality o κ →
    ∀ (a : ℕ → PointOrRay o) (b : ℕ → PointOrRay p)
      (r : GeodesicRay o) (s : GeodesicRay p),
      (∀ n, Matches (a n) (b n)) → Matches (.inr r) (.inr s) →
      (Tendsto (fun n => extendedGromovProduct o (a n) (.inr r)) atTop (𝓝 ⊤) ↔
       Tendsto (fun n => extendedGromovProduct p (b n) (.inr s)) atTop (𝓝 ⊤))

def exists_changeOrigin : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o p : X} {κ τ : ℝ},
    Geodesic X → ProductInequality o κ → ProductInequality p κ →
    UniformTripodFiberBound X τ →
    letI := EndpointSpaceSpec.topology o
    letI := EndpointSpaceSpec.topology p
    letI := EndpointSpaceSpec.boundaryTopology o
    letI := EndpointSpaceSpec.boundaryTopology p
    ∃ (e : EndpointSpace o ≃ₜ EndpointSpace p) (f : RayBoundary o ≃ₜ RayBoundary p),
      (∀ x : X, e (ofPoint x) = ofPoint x) ∧
      (∀ b : RayBoundary o, e (ofBoundary b) = ofBoundary (f b)) ∧
      ∀ (r : GeodesicRay o) (s : GeodesicRay p),
        (f (rayClass r) = rayClass s ↔
          MixedProductsDiverge o (raySamples r) (raySamples s)) ∧
        (f (rayClass r) = rayClass s ↔
          hausdorffEDist (Set.range r.val) (Set.range s.val) < ⊤) ∧
        (f (rayClass r) = rayClass s →
          ∀ t : Set.Ici (0 : ℝ), dist (r.val t) (s.val t) ≤ 3 * dist o p + 4 * κ)

def changeOrigin_unique : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o p : X} {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    letI := EndpointSpaceSpec.topology o
    letI := EndpointSpaceSpec.topology p
    ∀ (e f : EndpointSpace o ≃ₜ EndpointSpace p),
      (∀ x : X, e (ofPoint x) = ofPoint x) →
      (∀ x : X, f (ofPoint x) = ofPoint x) → e = f

def changeOrigin_trans : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] {o p q : X} {τ : ℝ},
    Geodesic X → UniformTripodFiberBound X τ →
    letI := EndpointSpaceSpec.topology o
    letI := EndpointSpaceSpec.topology p
    letI := EndpointSpaceSpec.topology q
    ∀ (e : EndpointSpace o ≃ₜ EndpointSpace p) (f : EndpointSpace p ≃ₜ EndpointSpace q)
      (g : EndpointSpace o ≃ₜ EndpointSpace q),
      (∀ x : X, e (ofPoint x) = ofPoint x) →
      (∀ x : X, f (ofPoint x) = ofPoint x) →
      (∀ x : X, g (ofPoint x) = ofPoint x) → e.trans f = g

end Geo05.ChangeOriginSpec
