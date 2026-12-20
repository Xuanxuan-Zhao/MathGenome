import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.LeafBundle
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.CurvatureSpan
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false
noncomputable section

namespace Specs.Geo0702.Holonomy.VerticalAlgebra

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
  Specs.Geo0702.Holonomy.CurvatureSpan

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

/-- The differential of the inclusion of the actual holonomy subgroup, at its unit. -/
def groupInclusionDifferential (K : FiberGroup hC X u₀ D) :
    letI := K.topology
    PrincipalLieAlgebra K.manifold →ₗ[ℝ] PrincipalLieAlgebra L :=
  letI := K.topology
  differential K.manifold L Subtype.val K.immersion.1 1

/-- The immersed holonomy Lie algebra in the matrix coordinates of the initial frame. -/
def holonomyLieAlgebra (K : FiberGroup hC X u₀ D) : Submodule ℝ (Mat r) :=
  LinearMap.range ((LieAlgebra.Orthogonal.so (Fin r) ℝ).toSubmodule.subtype.comp
    (ω.lieMatrix.toLinearMap.comp (groupInclusionDifferential K)))

/-- The vertical part of the leaf tangent image is precisely the fundamental
image of the immersed subgroup's identity tangent space. -/
def VerticalTangent {K : FiberGroup hC X u₀ D} (Q : LeafPrincipal hC X u₀ D K) : Prop :=
  letI := F.topology
  letI := D.topology
  letI := K.topology
  ∃ hj : IsSmoothMap Q.bundle.totalManifold F.bundle.totalManifold Subtype.val,
    ∀ q, (LinearMap.ker
        (differential Q.bundle.totalManifold S Q.bundle.proj Q.bundle.smooth_proj q)).map
      (differential Q.bundle.totalManifold F.bundle.totalManifold Subtype.val hj q) =
        LinearMap.range ((principalFundamental F.bundle q.val).comp
          (groupInclusionDifferential K))

/-- The transported curvature span written in the initial orthonormal frame. -/
def curvatureSpanInFrame (C : Connection B) (R : Tensor B) (u₀ : {_p : FrameTotal g // True}) :
    Submodule ℝ (Mat r) :=
  let e := u₀.val.2.val
  let basis := Pi.basisFun ℝ (Fin r)
  ((spanValue C R u₀.val.1).map (e.symm.arrowCongr e.symm).toLinearMap).map
    (LinearMap.toMatrix basis basis).toLinearMap

/-- The accessible principal bundle gives the vertical identification and contains
the transported curvature span in its immersed Lie algebra. -/
def VerticalAlgebraExists : Prop :=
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
          VerticalTangent Q ∧ curvatureSpanInFrame C R u₀ ≤ holonomyLieAlgebra K

end Specs.Geo0702.Holonomy.VerticalAlgebra
