import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.EuclideanDevelopment
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.EuclideanRigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Specs.Geo0702.Immersion.C0605

open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.ParametricTransversalityData _root_.SmoothManifolds.FrameData
  _root_.SmoothManifolds.PartitionData _root_.SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData
open P202.Geometry.EuclideanSphericalModels (euclideanModel)
open Specs.Geo0702.Immersion.ImmersionData
open Specs.Geo0702.Immersion.EuclideanDevelopment (euclideanPairing)
open _root_.Geo0702.Immersion.LocalPrimitive (HasEuclideanDifferential)

universe u

variable {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}

/-- A smooth field of endomorphisms, tested by applying it to smooth fields. -/
structure ShapeField (g : RiemannianMetric S) where
  linear : (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace S p
  smooth : ∀ (X : Field S), SmoothSection (tangentBundle S) (fun p => linear p (X.val p))
  selfAdjoint : ∀ p v w, pairing g p (linear p v) w = pairing g p v (linear p w)

def applyField {g : RiemannianMetric S} (A : ShapeField g) (X : Field S) : Field S :=
  ⟨_, A.smooth X⟩

def Gauss {g : RiemannianMetric S} (C : Connection (tangentBundle S)) (A : ShapeField g) : Prop :=
  ∀ (X Y Z : Field S) (p : M),
    (P202.CurvatureData.curvature C X Y Z).val p =
      pairing g p (A.linear p (Y.val p)) (Z.val p) • A.linear p (X.val p) -
      pairing g p (A.linear p (X.val p)) (Z.val p) • A.linear p (Y.val p)

def Codazzi {g : RiemannianMetric S} (C : Connection (tangentBundle S)) (A : ShapeField g) : Prop :=
  ∀ (X Y : Field S) (p : M),
    (C.cov X (applyField A Y)).val p - A.linear p ((C.cov X Y).val p) =
      (C.cov Y (applyField A X)).val p - A.linear p ((C.cov Y X).val p)

/-- The prescribed normal and the isometric differential on an open surface patch.
The last field is the Weingarten equation in Cartesian coordinates. -/
structure LocalRealization {g : RiemannianMetric S} (A : ShapeField g) (p : M) where
  U : Set M
  isOpen_U : IsOpen U
  mem_U : p ∈ U
  target : SmoothManifold 3 .euclidean (ULift.{u} (Euclidean 3))
  target_chart : liftedEuclideanChart 3 ∈ target.smoothStructure.val
  f : M → Euclidean 3
  smooth : ManifoldSmoothOn S.smoothStructure.val target.smoothStructure.val (ULift.up ∘ f) U
  df : (q : U) → TangentSpace S q.val →ₗ[ℝ] Euclidean 3
  differential : ∀ q, HasEuclideanDifferential S target f q.val (df q)
  isometric : ∀ q x y, euclideanPairing 3 (df q x) (df q y) = pairing g q.val x y
  normal : U → Euclidean 3
  normal_smooth : ∀ (q : U) (i : Fin 3),
    ScalarContDiffAt (⊤ : ℕ∞) S.smoothStructure.val (totalize (fun z : U => normal z i)) q.val
  unit : ∀ q, euclideanPairing 3 (normal q) (normal q) = 1
  perpendicular : ∀ q x, euclideanPairing 3 (df q x) (normal q) = 0
  weingarten : ∀ (q : U) v (i : Fin 3),
    scalarDerivative S (totalize (fun z : U => normal z i)) q.val v =
      -df q (A.linear q.val v) i

def LocalExistence : Prop :=
  ∀ {M : Type u} [TopologicalSpace M] {S : SmoothManifold 2 .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)) (_ : IsLeviCivita g C)
    (A : ShapeField g), Gauss C A → Codazzi C A → ∀ p : M, Nonempty (LocalRealization A p)

/-- Cartesian Euclidean space with its standard metric. A unit section of the
orthogonal normal bundle marks the immersion. Shape is taken relative to it. -/
structure MarkedImmersion {M : Type} [TopologicalSpace M]
    {S : SmoothManifold 2 .euclidean M} {g : RiemannianMetric S} (A : ShapeField g) where
  f : M → P202.SpaceFormData.E 3
  immersion : P202.MetricData.SmoothImmersion S (euclideanModel 3).manifold f
  geometry : Geometry immersion g (euclideanModel 3).metric
  normal : letI := (normalSpace immersion geometry.ambientMetric geometry.splitting).topology
    Section (normalSpace immersion geometry.ambientMetric geometry.splitting).bundle
  unit : letI := (normalSpace immersion geometry.ambientMetric geometry.splitting).topology
    ∀ p, geometry.normalMetric.form p (normal.val p) (normal.val p) = 1
  shape : letI := (normalSpace immersion geometry.ambientMetric geometry.splitting).topology
    ∀ p, geometry.shape p (normal.val p) = A.linear p

def MarkedImmersion.cartesianNormal {M : Type} [TopologicalSpace M]
    {S : SmoothManifold 2 .euclidean M} {g : RiemannianMetric S} {A : ShapeField g}
    (F : MarkedImmersion A) (p : M) : P202.SpaceFormData.E 3 :=
  letI := (normalSpace F.immersion F.geometry.ambientMetric F.geometry.splitting).topology
  (euclideanModel 3).coordinates (F.f p) (F.normal.val p).val

def Uniqueness : Prop :=
  ∀ {M : Type} [TopologicalSpace M] [PreconnectedSpace M]
    {S : SmoothManifold 2 .euclidean M} {g : RiemannianMetric S} {A : ShapeField g}
    (F G : MarkedImmersion A),
    ∃ (L : P202.SpaceFormData.E 3 ≃ₗ[ℝ] P202.SpaceFormData.E 3) (b : P202.SpaceFormData.E 3),
      (∀ v w, inner ℝ (L v) (L w) = inner ℝ v w) ∧
      (∀ p, G.f p = L (F.f p) + b) ∧
      ∀ p, G.cartesianNormal p = L (F.cartesianNormal p)

end Specs.Geo0702.Immersion.C0605
