import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.AdaptedCurvature
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.FlatFrame
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.LocalPrimitive
import Mathlib.LinearAlgebra.Matrix.ToLin

set_option autoImplicit false

noncomputable section

namespace Specs.Geo0702.Immersion.EuclideanDevelopment

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.ParametricTransversalityData
  _root_.SmoothManifolds.PartitionData _root_.SmoothManifolds.FrameData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open _root_.Geo0702.Immersion.LocalPrimitive (HasEuclideanDifferential)
open Specs.Geo0702.Immersion.ImmersionData (NormalData)
open Specs.Geo0702.Immersion.FundamentalData

universe u v w

/-- The Euclidean metric in the standard coordinates of the common model. -/
abbrev euclideanPairing (d : ℕ) : LinearMap.BilinForm ℝ (Euclidean d) :=
  dotProductBilin ℝ ℝ

variable {n k : ℕ} {M : Type u} [TopologicalSpace M]
  {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
  {B : SmoothVectorBundle S k ι E}

/-- A local Euclidean development, described in the standard ambient coordinates.
The two summands of `T` are the differential and the specified normal
identification. The derivative equation for pairs is the Gauss and
Weingarten formulas together, so its normal components identify the
second fundamental form and normal connection by orthogonal projection. -/
structure Development (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (N : NormalData B) (p : M) where
  U : Set M
  isOpen_U : IsOpen U
  mem_U : p ∈ U
  target : SmoothManifold (n + k) .euclidean (ULift.{u} (Euclidean (n + k)))
  target_chart : liftedEuclideanChart (n + k) ∈ target.smoothStructure.val
  f : M → Euclidean (n + k)
  smooth : ManifoldSmoothOn S.smoothStructure.val target.smoothStructure.val (ULift.up ∘ f) U
  T : (q : U) → (TangentSpace S q.val × E q.val) ≃ₗ[ℝ] Euclidean (n + k)
  isometric : ∀ q x y, euclideanPairing (n + k) (T q x) (T q y) = sumPairingValue g N q.val x y
  differential : ∀ q : U, HasEuclideanDifferential S target f q.val
    ((T q).toLinearMap.comp (thetaValue q.val))
  normal_range : ∀ q : U,
    Set.range (fun ξ : E q.val => T q (0, ξ)) =
      {z | ∀ x : TangentSpace S q.val, euclideanPairing (n + k) (T q (x, 0)) z = 0}
  smooth_pair : ∀ (Y : Field S) (ξ : Section B) (q : U) (i : Fin (n + k)),
    ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val
      (totalize (fun z : U => T z (Y.val z.val, ξ.val z.val) i)) q.val
  differentiate_pair : ∀ (X Y : Field S) (ξ : Section B) (q : U) (i : Fin (n + k)),
    scalarDerivative S (totalize (fun z : U => T z (Y.val z.val, ξ.val z.val) i))
        q.val (X.val q.val) =
      T q ((C.cov X Y).val q.val - shapeValue g N q.val (ξ.val q.val) (X.val q.val),
        (N.connection.cov X ξ).val q.val + N.form q.val (X.val q.val) (Y.val q.val)) i

def ExistsDevelopment : Prop :=
  ∀ {n k : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S))
    (hC : IsLeviCivita g C) (N : NormalData B),
    equationsValue g C hC N 0 → ∀ p : M, Nonempty (Development g C N p)

end Specs.Geo0702.Immersion.EuclideanDevelopment
