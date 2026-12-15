import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HChangeOrigin
import MathGenome.Internal.MetricAndCoarseGeometry.Specs.Geo05.HProductLimits

/-! The ray boundary and proper compactification, D01.04. -/

namespace Geo05.HBoundarySpec

open Filter TopologicalSpace
open scoped Topology
open SegmentSpec (GeodesicRay)
open HSlimSpec (Hyperbolic ProductInequality)
open HTripodSpec (UniformTripodFiberBound)
open EndpointSpaceSpec (EndpointSpace endpoint ofPoint ofBoundary)
open RayClassSpec (RayBoundary rayClass)
open HMixedProductsSpec (GromovSequence MixedProductsDiverge PointOrRay extendedGromovProduct)
open SequenceClassSpec (SequenceBoundary sequenceClass raySamples)

universe u

/-- Common hyperbolicity constants give the ray and sequence descriptions of the
boundary, the stopped-path compactification, and its canonical basepoint changes. -/
def rayBoundaryCompactification : Prop :=
  ∀ {X : Type u} [MetricSpace X] [ProperSpace X] [Nonempty X], Hyperbolic X →
    ∃ κ τ : ℝ, UniformTripodFiberBound X τ ∧ (∀ o : X, ProductInequality o κ) ∧
      (∀ o : X,
        letI := EndpointSpaceSpec.topology o
        letI := StoppedPathSpec.stoppedPathTopology o
        (∃ f : RayBoundary o ≃ SequenceBoundary o,
          ∀ (r : GeodesicRay o) (a : GromovSequence o),
            f (rayClass r) = sequenceClass a ↔ MixedProductsDiverge o (raySamples r) a.val) ∧
        Topology.IsQuotientMap (endpoint (o := o)) ∧
        (CompactSpace (EndpointSpace o) ∧ T2Space (EndpointSpace o) ∧
          MetrizableSpace (EndpointSpace o)) ∧
        Topology.IsOpenEmbedding (ofPoint (o := o)) ∧
        DenseRange (ofPoint (o := o)) ∧
        (∀ a b : PointOrRay o,
          Tendsto (fun (st : Set.Ici (0 : ℝ) × Set.Ici (0 : ℝ)) =>
            ENNReal.ofReal (Metric.gromovProduct o (a.sample st.1) (b.sample st.2)))
            (atTop ×ˢ atTop) (𝓝 (extendedGromovProduct o a b))) ∧
        ∀ (a : ℕ → PointOrRay o) (r : GeodesicRay o),
          Tendsto (fun n => (a n).elim ofPoint (fun s => ofBoundary (rayClass s)))
            atTop (𝓝 (ofBoundary (rayClass r))) ↔
          Tendsto (fun n => extendedGromovProduct o (a n) (.inr r)) atTop (𝓝 ⊤)) ∧
      ∀ o p : X,
        letI := EndpointSpaceSpec.topology o
        letI := EndpointSpaceSpec.topology p
        letI := EndpointSpaceSpec.boundaryTopology o
        letI := EndpointSpaceSpec.boundaryTopology p
        ∃ (e : EndpointSpace o ≃ₜ EndpointSpace p) (f : RayBoundary o ≃ₜ RayBoundary p),
          (∀ x : X, e (ofPoint x) = ofPoint x) ∧
          (∀ b : RayBoundary o, e (ofBoundary b) = ofBoundary (f b)) ∧
          (∀ (r : GeodesicRay o) (s : GeodesicRay p),
            f (rayClass r) = rayClass s ↔ MixedProductsDiverge o (raySamples r) (raySamples s)) ∧
          ∀ g : EndpointSpace o ≃ₜ EndpointSpace p,
            (∀ x : X, g (ofPoint x) = ofPoint x) → g = e

end Geo05.HBoundarySpec
