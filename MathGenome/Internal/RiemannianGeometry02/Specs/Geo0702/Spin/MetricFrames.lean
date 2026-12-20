import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Frames
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import Mathlib.Analysis.Matrix.PosDef

set_option autoImplicit false

namespace Specs.Geo0702.Spin.MetricFrames

open Set Filter Bundle
open _root_.SmoothManifolds (ModelKind)
open SmoothManifolds.AtlasData SmoothManifolds.BundleData SmoothManifolds.BundleMetricData
  SmoothManifolds.FrameData SmoothManifolds.MapData SmoothManifolds.ModelData
  SmoothManifolds.LieBracketData
open Geo0702.FrameData Specs.Geo0702.Core.Frames Specs.Geo0702.Core.Principal
open Specs.Geo0702.Core.OrthogonalGroup (Mat SO dim CayleyGroupAtlas)
open scoped Topology Matrix.Norms.Elementwise

universe u v

/-- The positive definite square root has a smooth local extension in the ambient
matrix space at each positive definite matrix. -/
def positiveSquareRootType : Prop :=
  ∀ r : ℕ, ∃ root : Mat r → Mat r,
    ∀ A : Mat r, A.PosDef →
      (root A).PosDef ∧ root A * root A = A ∧
      ∃ f : Mat r → Mat r, ContDiffAt ℝ (⊤ : ℕ∞) f A ∧
        f =ᶠ[𝓝[{A : Mat r | A.PosDef}] A] root

section Bundle

variable {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (TotalSpace (Euclidean r) E)]
  {B : SmoothVectorBundle S r ι E}

/-- Smoothness of the matrix of a fiber endomorphism in every smooth local frame. -/
def SmoothEndomorphism (B : SmoothVectorBundle S r ι E)
    (A : ∀ p, E p →ₗ[ℝ] E p) : Prop :=
  ∀ (U : Set M) (hU : IsOpen U) (b : LocalFrame B U hU),
    VectorSmooth (openSubsetAtlas S.smoothStructure.val U hU)
      (fun x : U => fun i j : Fin r => (b.basis x).repr (A x.val (b.basis x j)) i)

/-- The fiber maps relating the metrics and performing the change of frames. -/
def IsMetricChange (g h : SmoothFiberMetric B)
    (A : ∀ p, E p →ₗ[ℝ] E p) (T : ∀ p, E p ≃ₗ[ℝ] E p) : Prop :=
  SmoothEndomorphism B A ∧ SmoothEndomorphism B (fun p => (T p).toLinearMap) ∧
    ∀ p,
      (∀ x y, h.form p x y = g.form p (A p x) y) ∧
      (∀ x y, g.form p (A p x) y = g.form p x (A p y)) ∧
      (∀ x ≠ 0, 0 < g.form p (A p x) x) ∧
      (∀ x y, g.form p (T p x) y = g.form p x (T p y)) ∧
      (∀ x ≠ 0, 0 < g.form p (T p x) x) ∧
      (∀ x, (T p).symm ((T p).symm x) = A p x)

/-- The smooth principal isomorphism of oriented orthonormal frames is induced
by the positive inverse square root on the original fibers. -/
def metricFrameIsoType : Prop :=
  ∀ {n r : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} {ι : Type v} {E : M → Type u}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (TotalSpace (Euclidean r) E)]
    {B : SmoothVectorBundle S r ι E} (g h : SmoothFiberMetric B)
    (o : BundleOrientation B)
    (C : CayleyGroupAtlas r (Matrix.specialOrthogonalGroup (Fin r) ℝ))
    {L : SmoothManifold (dim r) .euclidean (ULift.{u} (SO r))}
    {H : LieGroupStructure L}
    (_up : IsSmoothMap C.manifold L ULift.up)
    (F : FramePrincipal (fun q : ULift.{u} (SO r) => (q.down : Mat r))
      g (IsPositiveFrame o) L H)
    (G : FramePrincipal (fun q : ULift.{u} (SO r) => (q.down : Mat r))
      h (IsPositiveFrame o) L H),
    letI := F.topology
    letI := G.topology
    ∃ (A : ∀ p, E p →ₗ[ℝ] E p) (T : ∀ p, E p ≃ₗ[ℝ] E p)
      (e : SmoothPrincipalIso F.bundle G.bundle),
      IsMetricChange g h A T ∧
      ∀ p z, HEq ((e.toHomeomorph p).val.2.val z) (T p.val.1 (p.val.2.val z))

end Bundle

/-- The two metrics on the actual tangent bundle have smooth oriented frame
presentations for the same lifted group, and the square-root map identifies them. -/
def tangentMetricFrameIsoType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g h : P202.MetricData.RiemannianMetric S)
    (o : BundleOrientation (P202.ConnectionData.tangentBundle S))
    (C : CayleyGroupAtlas n (Matrix.specialOrthogonalGroup (Fin n) ℝ)),
    ∃ (L : SmoothManifold (dim n) .euclidean (ULift.{u} (SO n))) (H : LieGroupStructure L)
      (F : FramePrincipal (fun q : ULift.{u} (SO n) => (q.down : Mat n)) g (IsPositiveFrame o) L H)
      (G : FramePrincipal (fun q : ULift.{u} (SO n) => (q.down : Mat n)) h (IsPositiveFrame o) L H),
      letI := F.topology
      letI := G.topology
      IsSmoothMap C.manifold L ULift.up ∧ IsSmoothMap L C.manifold ULift.down ∧
        ∃ (A : ∀ p, _root_.SmoothManifolds.TangentData.TangentSpace S p →ₗ[ℝ] _root_.SmoothManifolds.TangentData.TangentSpace S p)
          (T : ∀ p, _root_.SmoothManifolds.TangentData.TangentSpace S p ≃ₗ[ℝ] _root_.SmoothManifolds.TangentData.TangentSpace S p)
          (e : SmoothPrincipalIso F.bundle G.bundle),
          IsMetricChange g h A T ∧
          ∀ p z, HEq ((e.toHomeomorph p).val.2.val z) (T p.val.1 (p.val.2.val z))

end Specs.Geo0702.Spin.MetricFrames
