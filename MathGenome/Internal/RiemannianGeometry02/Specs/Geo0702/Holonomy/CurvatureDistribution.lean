import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.VerticalAlgebra
import MathGenome.Internal.SmoothManifoldCalculus.Specs.Geo06.DistributionInvolutivity

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.CurvatureDistribution

open Bundle
open _root_.SmoothManifolds (differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleMetricData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.LieBracketData
open P202.ConnectionData
open _root_.Geo0702.FrameData
open Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat O dim Skew)
open Specs.Geo0702.Core.BundleCurvature (Tensor Represents)
open Specs.Geo0702.Holonomy.Horizontal Specs.Geo0702.Holonomy.Accessible
  Specs.Geo0702.Holonomy.ImmersedGroup Specs.Geo0702.Holonomy.LeafBundle
  Specs.Geo0702.Holonomy.VerticalAlgebra

open _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.DistributionData
open scoped Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
universe u v

variable {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
  {g : SmoothFiberMetric B} {C : Connection B}
  [TopologicalSpace (ULift.{u} (O r))]
  {L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r))}
  {H : LieGroupStructure L}
  {F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
    g (fun _ => True) L H}
  {ω : FrameConnection F C}


variable {hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form}
  {X : CoordinateLiftFamily F ω} {u₀ : {_p : FrameTotal g // True}}
  {D : @OrbitAtlas.Atlas _ {_p : FrameTotal g // True} F.topology _ _ X.field u₀}

/-- The Lie algebra parameters for the actual fundamental directions used by
the curvature distribution. -/
def curvatureParameters (K : FiberGroup hC X u₀ D) (R : Tensor B) :
    letI := K.topology
    Submodule ℝ (PrincipalLieAlgebra K.manifold) :=
  (curvatureSpanInFrame C R u₀).comap
    ((LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
      (ω.lieMatrix.toLinearMap.comp (groupInclusionDifferential K)))

/-- Normality of the transported curvature span in the matrix Lie algebra of
the immersed holonomy group. -/
def CurvatureIdeal (K : FiberGroup hC X u₀ D) (R : Tensor B) : Prop :=
  ∀ a ∈ holonomyLieAlgebra K, ∀ b ∈ curvatureSpanInFrame C R u₀,
    a * b - b * a ∈ curvatureSpanInFrame C R u₀

/-- On the original accessible leaf, the horizontal subspaces and the
fundamental directions with coefficients in the curvature span form an
involutive smooth distribution of the stated rank. -/
def HasCurvatureDistribution {K : FiberGroup hC X u₀ D}
    (Q : LeafPrincipal hC X u₀ D K) (R : Tensor B) : Prop :=
  letI := F.topology
  letI := D.topology
  letI := K.topology
  ∃ (hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val)
    (conn : PrincipalConnection Q.bundle),
    (∀ q, (horizontalSpace Q.bundle conn q).map
      (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
        horizontalSpace F.bundle ω.connection q.val) ∧
    ∃ (cot : CotangentBundle Q.bundle.totalManifold)
      (dist : SmoothDistribution cot (n + Module.finrank ℝ (curvatureSpanInFrame C R u₀))),
      (∀ q, dist.fiber q = horizontalSpace Q.bundle conn q ⊔
        (curvatureParameters K R).map (principalFundamental Q.bundle q)) ∧
      IsInvolutive dist

def CurvatureDistributionExists : Prop :=
  ∀ {n r : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)] {B : SmoothVectorBundle S r ι E}
    (g : SmoothFiberMetric B) (C : Connection B)
    (hC : Specs.Geo0702.Core.Bundles.IsMetricCompatibleValue C g.form)
    (R : Tensor B), Represents C R →
    ∃ (L : SmoothManifold (dim r) .euclidean (ULift.{u} (O r)))
      (H : LieGroupStructure L)
      (F : FramePrincipal (fun k : ULift.{u} (O r) => (k.down : Mat r))
        g (fun _ => True) L H)
      (ω : FrameConnection F C) (X : CoordinateLiftFamily F ω),
      letI := F.topology
      ∀ u₀ : {_p : FrameTotal g // True},
        ∃ (D : OrbitAtlas.Atlas X.field u₀) (K : FiberGroup hC X u₀ D)
          (Q : LeafPrincipal hC X u₀ D K),
          VerticalTangent Q ∧ curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K ∧
          CurvatureIdeal K R ∧ HasCurvatureDistribution Q R

end Specs.Geo0702.Holonomy.CurvatureDistribution
