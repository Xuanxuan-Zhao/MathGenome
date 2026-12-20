import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.RicciScalarBianchi
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ScalarCalculus
import MathGenome.Internal.SmoothManifolds.SmoothManifolds.Tangent.Differential

set_option autoImplicit false

namespace Specs.Geo0702.Core.Metric

open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.DifferentialData
open P202.ConnectionData

universe u

def MetricType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  SmoothManifold n a M → Type u

def metricValue : MetricType.{u} := @P202.MetricData.RiemannianMetric

def PairingType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} → P202.MetricData.RiemannianMetric S →
  (p : M) → LinearMap.BilinForm ℝ (TangentSpace S p)

def pairingValue : PairingType.{u} := @P202.MetricData.pairing

def TangentNormType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} → P202.MetricData.RiemannianMetric S →
  (p : M) → TangentSpace S p → ℝ

noncomputable def tangentNormValue : TangentNormType.{u} := @P202.MetricData.tangentNorm

def IsLeviCivitaType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} → P202.MetricData.RiemannianMetric S →
  Connection (tangentBundle S) → Prop

def isLeviCivitaValue : IsLeviCivitaType.{u} := @P202.LeviCivitaData.IsLeviCivita

def LeviCivitaExistsUnique : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (g : P202.MetricData.RiemannianMetric S),
    ∃! C : Connection (tangentBundle S), P202.LeviCivitaData.IsLeviCivita g C

def CurvatureType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} → Connection (tangentBundle S) → Field S → Field S →
  Field S → Field S

noncomputable def curvatureValue : CurvatureType.{u} := @P202.CurvatureData.curvature

def CurvatureTensorType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  SmoothManifold n a M → Type u

def curvatureTensorValue : CurvatureTensorType.{u} := @P202.CurvatureData.CurvatureTensor

def RepresentsCurvatureType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} → Connection (tangentBundle S) →
  P202.CurvatureData.CurvatureTensor S → Prop

def representsCurvatureValue : RepresentsCurvatureType.{u} :=
  @P202.CurvatureData.RepresentsCurvature

def CurvatureExistsUnique : Prop :=
  ∀ {n : ℕ} {a : ModelKind} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n a M} (C : Connection (tangentBundle S)),
    ∃! R : P202.CurvatureData.CurvatureTensor S, P202.CurvatureData.RepresentsCurvature C R

def SectionalCurvatureType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} →
  P202.MetricData.RiemannianMetric S → P202.CurvatureData.CurvatureTensor S →
  (p : M) → (X Y : TangentSpace S p) → LinearIndependent ℝ ![X, Y] → ℝ

noncomputable def sectionalCurvatureValue : SectionalCurvatureType.{u} :=
  @P202.CurvatureData.sectionalCurvature

def RicciType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} → P202.CurvatureData.CurvatureTensor S →
  (p : M) → LinearMap.BilinForm ℝ (TangentSpace S p)

noncomputable def ricciValue : RicciType.{u} := @P202.RicciData.ricci

def ScalarCurvatureType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} → P202.MetricData.RiemannianMetric S →
  P202.CurvatureData.CurvatureTensor S → M → ℝ

noncomputable def scalarCurvatureValue : ScalarCurvatureType.{u} :=
  @P202.RicciData.scalarCurvature

def LaplacianType :=
  {n : ℕ} → {a : ModelKind} → {M : Type u} → [TopologicalSpace M] →
  {S : SmoothManifold n a M} → P202.MetricData.RiemannianMetric S →
  Connection (tangentBundle S) → GlobalSmooth S → M → ℝ

noncomputable def laplacianValue : LaplacianType.{u} := @P202.ScalarData.laplacian

def LocalIsometryType :=
  {n m : ℕ} → {a b : ModelKind} → {M N : Type u} →
  [TopologicalSpace M] → [TopologicalSpace N] →
  {S : SmoothManifold n a M} → {T : SmoothManifold m b N} →
  P202.MetricData.RiemannianMetric S → P202.MetricData.RiemannianMetric T →
  (M → N) → Prop

def localIsometryValue : LocalIsometryType.{u} := @P202.MetricData.IsLocalIsometry

def IsometryType :=
  {n m : ℕ} → {a b : ModelKind} → {M N : Type u} →
  [TopologicalSpace M] → [TopologicalSpace N] →
  {S : SmoothManifold n a M} → {T : SmoothManifold m b N} →
  P202.MetricData.RiemannianMetric S → P202.MetricData.RiemannianMetric T →
  Diffeomorph S.smoothStructure.val T.smoothStructure.val → Prop

def isometryValue : IsometryType.{u} := fun {_n _m _a _b _M _N} _ _ {S T} g h F =>
  P202.MetricData.IsMetricPreserving g h F.toEquiv
    (differential S T F.toEquiv F.contDiff_toFun)

def LocalIsometryDifferential : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}
    {f : M → N}, P202.MetricData.IsLocalIsometry g h f →
      ∃ e : (p : M) → TangentSpace S p ≃ₗ[ℝ] TangentSpace T (f p),
        (∀ p, IsDifferential S T f p (e p).toLinearMap) ∧
          P202.MetricData.IsMetricPreserving g h f (fun p => (e p).toLinearMap)

def IsometryIsLocal : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {g : P202.MetricData.RiemannianMetric S} {h : P202.MetricData.RiemannianMetric T}
    {F : Diffeomorph S.smoothStructure.val T.smoothStructure.val}, isometryValue g h F →
      P202.MetricData.IsLocalIsometry g h F.toEquiv

end Specs.Geo0702.Core.Metric
