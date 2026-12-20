import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.ModelGeometry
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Complete

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Specs.Geo0702.Focal.ShapeModel

open Set
open SmoothManifolds.AtlasData SmoothManifolds.TangentData
open P202.MetricData P202.GeodesicData
open Specs.Geo0702.Core.Models (SpaceForm)
open Specs.Geo0702.Immersion.ImmersionData (Geometry NormalFiber)

universe u

/-- A local embedded hypersurface with its induced geometry and a prescribed scalar shape. -/
def LocalScalarShape : Prop :=
  ∀ {d : ℕ} {k : ℝ} (Q : SpaceForm.{u} d k), 2 ≤ d → ∀ a : ℝ,
    letI := Q.topology
    ∀ p : Q.carrier,
      ∃ (M : Type u) (τ : TopologicalSpace M),
        letI := τ
        ∃ (S : SmoothManifold (d - 1) .euclidean M) (f : M → Q.carrier)
          (i : SmoothImmersion S Q.manifold f) (g : RiemannianMetric S)
          (G : Geometry i g Q.metric) (x : M) (ν : NormalFiber i G.ambientMetric x),
          Topology.IsEmbedding f ∧ f x = p ∧
          tangentNorm Q.metric (f x) ν.val = 1 ∧
          ∀ v : TangentSpace S x, G.shape x ν v = a • v

/-- The radial comparison geodesic is defined for all real times, in particular on
every segment starting at zero. The statement applies to the hypersurface's unit normal. -/
def CompleteUnitRadial : Prop :=
  ∀ {d : ℕ} {k : ℝ} (Q : SpaceForm.{u} d k),
    letI := Q.topology
    ∀ (p : Q.carrier) (ν : TangentSpace Q.manifold p),
      tangentNorm Q.metric p ν = 1 →
      ∃ q : ℝ → Phase Q.manifold,
        IsGeodesicOn Q.manifold Q.connection univ q ∧
        q 0 = ⟨p, ν⟩ ∧
        (∀ t : ℝ, tangentNorm Q.metric (q t).1 (q t).2 = 1) ∧
        ∀ (t : ℝ) (v : TangentSpace Q.manifold (q t).1),
          pairing Q.metric (q t).1 v (q t).2 = 0 →
          Q.curvature.val (q t).1 v (q t).2 (q t).2 = k • v

end Specs.Geo0702.Focal.ShapeModel
