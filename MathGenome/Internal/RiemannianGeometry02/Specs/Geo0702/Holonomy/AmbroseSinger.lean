import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.CurvatureDistribution
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.HolonomyLieGroups

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.AmbroseSinger

open Bundle Set
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.LieBracketData
open P202.ConnectionData _root_.Geo0702.FrameData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim)
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents)
open Specs.Geo0702.Holonomy.Accessible Specs.Geo0702.Holonomy.Horizontal
  Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.LeafBundle
  Specs.Geo0702.Holonomy.HolonomyLieGroups
open scoped Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

universe u v

/-- From matrices in the orthonormal frame to endomorphisms of the based fibre. -/
def matrixToFiber {r : ℕ} {V : Type u} [AddCommGroup V] [Module ℝ V]
    (e : Euclidean r ≃ₗ[ℝ] V) : Mat r ≃ₗ[ℝ] (V →ₗ[ℝ] V) :=
  ((LinearMap.toMatrix (Pi.basisFun ℝ (Fin r)) (Pi.basisFun ℝ (Fin r))).symm).trans
    (e.arrowCongr e)

/-- Restricted holonomy uses the open identity component of the immersed
full holonomy group. Its identity tangent is sent into fibre endomorphisms
by differentiating the inclusion in the orthogonal group in frame coordinates. -/
def AmbroseSingerType : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form),
    ∃ R : Tensor B, Represents C R ∧
    ∀ p : M,
    (∀ A ∈ CurvatureSpan.spanValue C R p, ∀ z w,
      g.form p (A z) w + g.form p z (A w) = 0) ∧
    ∃ (e : MetricFrame (r := r) (g.form p))
      (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
        g (fun _ => True) L H)
      (ω : FrameConnection F C) (X : CoordinateLiftFamily F ω),
      letI := F.topology
      let q₀ : {_q : FrameTotal g // True} := ⟨⟨p, e⟩, trivial⟩
      ∃ (D : OrbitAtlas.Atlas X.field q₀) (K : FiberGroup hC X q₀ D),
        Nonempty (LeafPrincipal hC X q₀ D K) ∧
        letI := K.topology
        let U := connectedComponent (1 : K.subgroup)
        (∀ k : K.subgroup, k ∈ U ↔ k.val ∈ restrictedMatrices hC q₀) ∧
        ∃ (hU : IsOpen U)
          (hi : IsSmoothMap (openManifold K.manifold U hU) L
            (fun k : U => k.val.val)),
          let unit : U := ⟨1, mem_connectedComponent⟩
          LinearMap.range ((matrixToFiber e.val).toLinearMap.comp
            ((LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
              (ω.lieMatrix.toLinearMap.comp
                (differential (openManifold K.manifold U hU) L
                  (fun k : U => k.val.val) hi unit)))) =
            CurvatureSpan.spanValue C R p

end Specs.Geo0702.Holonomy.AmbroseSinger
