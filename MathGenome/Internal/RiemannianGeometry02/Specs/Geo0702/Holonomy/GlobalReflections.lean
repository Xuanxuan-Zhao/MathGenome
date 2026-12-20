import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Reflection

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.GlobalReflections

open Set Filter
open scoped Topology
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData
  _root_.SmoothManifolds.MapData _root_.SmoothManifolds.TangentData
open P202.MetricData P202.GeodesicData P202.ExponentialData
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.Reflection

universe u

section
variable {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}

/-- Multiply the Riemannian pairing on every tangent fiber by a positive constant. -/
def scaleMetricValue (g : RiemannianMetric S) (a : ℝ) (ha : 0 < a) :
    RiemannianMetric S where
  form p := a • g.form p
  symmetric p v w := congrArg (a * ·) (g.symmetric p v w)
  positive p v hv := mul_pos ha (g.positive p v hv)
  smooth i j k := by
    intro p hp
    obtain ⟨hcont, hsmooth⟩ := g.smooth i j k p hp
    refine ⟨continuousAt_const.mul hcont, ?_⟩
    intro c hc hpc
    obtain ⟨W, hW, hpW, H, hH, hEq⟩ := hsmooth c hc hpc
    exact ⟨W, hW, hpW, fun x => a * H x, contDiffOn_const.mul hH,
      hEq.mono (fun x hx => congrArg (a * ·) hx)⟩

end

def ScaleMetricType := type_of% (@scaleMetricValue.{u})

/-- The two position curves agree wherever both t and its reversal are defined. -/
def IsometricReflectionReversesGeodesic : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {p : M}
    {s : Diffeomorph S.smoothStructure.val S.smoothStructure.val},
    Core.Metric.isometryValue g g s → HasReflectionCenterValue (S := S) s.toEquiv p →
    ∀ (I : D13Unified.OpenTimeInterval) (q : ℝ → Phase S),
      0 ∈ I.carrier → (q 0).1 = p →
      IsGeodesicOn S (leviCivitaConnectionValue g) I.carrier q →
      ∀ t ∈ I.carrier, -t ∈ I.carrier → s.toEquiv (q t).1 = (q (-t)).1

def IsometricReflectionOnNormalBall : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} {p : M}
    {s : Diffeomorph S.smoothStructure.val S.smoothStructure.val},
    Core.Metric.isometryValue g g s → HasReflectionCenterValue (S := S) s.toEquiv p →
    ∀ {E : TangentSpace S p ≃ₗ[ℝ] Euclidean n} {r : ℝ} {c : ModelChart n .euclidean M},
      IsNormalChart g (riemannianGeodesicFamilyValue g) p E r c →
      EqOn s.toEquiv (geodesicReflectionValue (riemannianGeodesicFamilyValue g) p E c) c.source

def GlobalIsometricReflectionIffCenter : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M)
    (s : Diffeomorph S.smoothStructure.val S.smoothStructure.val),
    IsGlobalIsometricReflectionValue g p s ↔
      Core.Metric.isometryValue g g s ∧ HasReflectionCenterValue (S := S) s.toEquiv p

def IsometryScaleMetric : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (a : ℝ) (ha : 0 < a)
    (s : Diffeomorph S.smoothStructure.val S.smoothStructure.val),
    Core.Metric.isometryValue (scaleMetricValue g a ha) (scaleMetricValue g a ha) s ↔
      Core.Metric.isometryValue g g s

def GlobalReflectionScaleMetric : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (a : ℝ) (ha : 0 < a) (p : M)
    (s : Diffeomorph S.smoothStructure.val S.smoothStructure.val),
    (IsGlobalIsometricReflectionValue (scaleMetricValue g a ha) p s ↔
      IsGlobalIsometricReflectionValue g p s) ∧
    (IsGlobalInvolutiveReflectionValue (scaleMetricValue g a ha) p s ↔
      IsGlobalInvolutiveReflectionValue g p s)

end Specs.Geo0702.Holonomy.GlobalReflections
