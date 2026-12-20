import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Bundles
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Metric
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.VolumeFirstVariation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

noncomputable section

namespace Specs.Geo0702.Immersion.ImmersionData

open _root_.SmoothManifolds (ModelKind differential)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
  _root_.SmoothManifolds.TangentData _root_.SmoothManifolds.BundleData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.BundleMetricData
  _root_.SmoothManifolds.MetricSplittingData _root_.SmoothManifolds.ConstantRankData
  _root_.SmoothManifolds.SectionExtensionData
open P202.ConnectionData P202.MetricData P202.LeviCivitaData P202.GaussWeingartenData

universe u v w
variable {n m : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold m b N}
  {F : M → N}

abbrev ambientBundle (i : SmoothImmersion S T F) :=
  P202.PullbackData.bundle (tangentBundle T) S F i.smooth

abbrev AmbientMetric (i : SmoothImmersion S T F) :=
  letI := (ambientBundle i).space.topology
  SmoothFiberMetric (ambientBundle i).space.bundle

/-- The actual normal subspace of the ambient tangent space at the image point. -/
abbrev NormalFiber (i : SmoothImmersion S T F) (hP : AmbientMetric i) (p : M) : Submodule ℝ (TangentSpace T (F p)) :=
  letI := (ambientBundle i).space.topology
  (hP.form p).orthogonal (tangentImage i p)

abbrev normalSpace (i : SmoothImmersion S T F) (hP : AmbientMetric i)
    (W : AdaptedSplitting i (ambientBundle i) hP) :
    BundleSpace S (m - n) M (fun p => NormalFiber i hP p) :=
  letI := (ambientBundle i).space.topology
  W.orthogonal.right

def tangentProjection (i : SmoothImmersion S T F) (hP : AmbientMetric i)
    (W : AdaptedSplitting i (ambientBundle i) hP) (p : M) :
    TangentSpace T (F p) →ₗ[ℝ] TangentSpace S p :=
  letI := (ambientBundle i).space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  (LinearMap.fst ℝ (TangentSpace S p) (NormalFiber i hP p)).comp (W.iso.equiv p).symm.toLinearMap

def normalProjection (i : SmoothImmersion S T F) (hP : AmbientMetric i)
    (W : AdaptedSplitting i (ambientBundle i) hP) (p : M) :
    TangentSpace T (F p) →ₗ[ℝ] NormalFiber i hP p :=
  letI := (ambientBundle i).space.topology
  letI := W.orthogonal.right.topology
  letI := W.sum.space.topology
  (LinearMap.snd ℝ (TangentSpace S p) (NormalFiber i hP p)).comp (W.iso.equiv p).symm.toLinearMap

/-- The metric pulled back to the source by an arbitrary smooth immersion. -/
def InducedMetricExists : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {F : M → N} (i : SmoothImmersion S T F) (h : RiemannianMetric T),
    ∃ g : RiemannianMetric S, IsMetricPreserving g h F i.differential

/-- The induced geometry for a source metric equal to the metric pullback.
The connection on the pulled back ambient tangent bundle is the pullback
of the ambient Levi-Civita connection. The normal fibers carry the
subspace metric, and the two projections come from the adapted splitting. -/
structure Geometry (i : SmoothImmersion S T F)
    (g : RiemannianMetric S) (h : RiemannianMetric T) where
  isometric : IsMetricPreserving g h F i.differential
  ambientMetric : AmbientMetric i
  ambientForm : letI := (ambientBundle i).space.topology
    ∀ p, ambientMetric.form p = h.form (F p)
  splitting : AdaptedSplitting i (ambientBundle i) ambientMetric
  ambientLeviCivita : Connection (tangentBundle T)
  isAmbientLeviCivita : IsLeviCivita h ambientLeviCivita
  ambientConnection : letI := (ambientBundle i).space.topology
    Connection (ambientBundle i).space.bundle
  isPullback : letI := (ambientBundle i).space.topology
    P202.PullbackData.IsPullback (tangentBundle T) ambientLeviCivita
      F i.smooth (ambientBundle i) ambientConnection
  normalMetric : letI := (normalSpace i ambientMetric splitting).topology
    SmoothFiberMetric (normalSpace i ambientMetric splitting).bundle
  normalForm : letI := (normalSpace i ambientMetric splitting).topology
    ∀ p (v w : NormalFiber i ambientMetric p),
    normalMetric.form p v w = h.form (F p) v.val w.val
  normalConnection : letI := (normalSpace i ambientMetric splitting).topology
    Connection (normalSpace i ambientMetric splitting).bundle
  normalMetricCompatible : letI := (normalSpace i ambientMetric splitting).topology
    P202.TorsionMetricData.MetricCompatible (normalSpace i ambientMetric splitting).bundle
      normalConnection normalMetric
  secondFundamental :
    (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] NormalFiber i ambientMetric p
  secondFundamental_smooth : letI := (normalSpace i ambientMetric splitting).topology
    ∀ X Y : Field S, SmoothSection (normalSpace i ambientMetric splitting).bundle
      (fun p => secondFundamental p (X.val p) (Y.val p))
  secondFundamental_symmetric : ∀ p v w, secondFundamental p v w = secondFundamental p w v
  secondFundamental_eq_projection : letI := (ambientBundle i).space.topology
    ∀ X Y : Field S, ∃ V : Section (ambientBundle i).space.bundle,
      (∀ p, V.val p = i.differential p (Y.val p)) ∧
      ∀ p, secondFundamental p (X.val p) (Y.val p) =
        normalProjection i ambientMetric splitting p ((ambientConnection.cov X V).val p)
  normalConnection_eq_projection : letI := (ambientBundle i).space.topology
    letI := (normalSpace i ambientMetric splitting).topology
    ∀ (X : Field S) (ξ : Section (normalSpace i ambientMetric splitting).bundle),
      ∃ U : Section (ambientBundle i).space.bundle,
        (∀ p, U.val p = (ξ.val p).val) ∧
        ∀ p, (normalConnection.cov X ξ).val p =
          normalProjection i ambientMetric splitting p ((ambientConnection.cov X U).val p)
  shape : (p : M) → NormalFiber i ambientMetric p →ₗ[ℝ]
    TangentSpace S p →ₗ[ℝ] TangentSpace S p
  shape_pairing : letI := (normalSpace i ambientMetric splitting).topology
    ∀ p ξ v w,
    pairing g p (shape p ξ v) w = normalMetric.form p (secondFundamental p v w) ξ
  shape_smooth : letI := (normalSpace i ambientMetric splitting).topology
    ∀ (ξ : Section (normalSpace i ambientMetric splitting).bundle) (X : Field S),
      SmoothSection (tangentBundle S) (fun p => shape p (ξ.val p) (X.val p))

def GeometryExists : Prop :=
  ∀ {n m : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold m b N}
    {F : M → N} (i : SmoothImmersion S T F)
    (g : RiemannianMetric S) (h : RiemannianMetric T),
    IsMetricPreserving g h F i.differential → Nonempty (Geometry i g h)

/-- Minimality is vanishing of the unnormalized metric trace in each normal fiber. -/
def IsMinimal {i : SmoothImmersion S T F} {g : RiemannianMetric S}
    {h : RiemannianMetric T} (G : Geometry i g h) : Prop :=
  ∀ p, P202.VolumeVariationData.meanCurvature g G.secondFundamental p = 0

variable {k : ℕ} {ι : Type v} {E : M → Type w}
  [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
  [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]

/-- Prescribed normal data on the source, with its metric connection and smooth
symmetric bilinear form. Smoothness is tested on smooth tangent sections. -/
structure NormalData (B : SmoothVectorBundle S k ι E) where
  metric : SmoothFiberMetric B
  connection : Connection B
  metricCompatible : P202.TorsionMetricData.MetricCompatible B connection metric
  form : (p : M) → TangentSpace S p →ₗ[ℝ] TangentSpace S p →ₗ[ℝ] E p
  symmetric : ∀ p v w, form p v w = form p w v
  smooth : ∀ X Y : Field S, SmoothSection B (fun p => form p (X.val p) (Y.val p))

def isoMorphism {B : SmoothVectorBundle S k ι E}
    {i : SmoothImmersion S T F} {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h}
    (Φ : letI := (normalSpace i G.ambientMetric G.splitting).topology
      SmoothBundleIso B (normalSpace i G.ambientMetric G.splitting).bundle) :
    letI := (normalSpace i G.ambientMetric G.splitting).topology
    SmoothBundleMorphism B (normalSpace i G.ambientMetric G.splitting).bundle := by
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  exact ⟨fun p => (Φ.equiv p).toLinearMap, Φ.smooth⟩

/-- An isometric immersion and its specified isometric identification of the
prescribed normal data with the immersion geometry. -/
structure Realization (g : RiemannianMetric S) (h : RiemannianMetric T)
    {B : SmoothVectorBundle S k ι E} (D : NormalData B) where
  map : M → N
  immersion : SmoothImmersion S T map
  geometry : Geometry immersion g h
  normalIso : letI := (normalSpace immersion geometry.ambientMetric geometry.splitting).topology
    SmoothBundleIso B (normalSpace immersion geometry.ambientMetric geometry.splitting).bundle
  isometricNormal : letI := (normalSpace immersion geometry.ambientMetric geometry.splitting).topology
    ∀ p v w, geometry.normalMetric.form p (normalIso.equiv p v)
    (normalIso.equiv p w) = D.metric.form p v w
  intertwines : letI := (normalSpace immersion geometry.ambientMetric geometry.splitting).topology
    Geo0702.BundleData.IntertwinesConnection (isoMorphism (G := geometry) normalIso)
      D.connection geometry.normalConnection
  preservesForm : letI := (normalSpace immersion geometry.ambientMetric geometry.splitting).topology
    ∀ p v w,
    normalIso.equiv p (D.form p v w) = geometry.secondFundamental p v w

/-- One ambient isometry carries both the map and the specified normal
identification. The cast identifies ambient tangent spaces over equal points. -/
def Congruent {g : RiemannianMetric S} {h : RiemannianMetric T}
    {B : SmoothVectorBundle S k ι E} {D : NormalData B}
    (R₁ R₂ : Realization g h D) : Prop :=
  ∃ I : Diffeomorph T.smoothStructure.val T.smoothStructure.val,
    Specs.Geo0702.Core.Metric.isometryValue h h I ∧
    ∃ e : ∀ p, I.toEquiv (R₁.map p) = R₂.map p,
      letI := (normalSpace R₁.immersion R₁.geometry.ambientMetric R₁.geometry.splitting).topology
      letI := (normalSpace R₂.immersion R₂.geometry.ambientMetric R₂.geometry.splitting).topology
      ∀ p ξ, cast (congrArg (TangentSpace T) (e p))
        (differential T T I.toEquiv I.contDiff_toFun (R₁.map p)
          (R₁.normalIso.equiv p ξ).val) = (R₂.normalIso.equiv p ξ).val

abbrev NormalFiberType := type_of% (@NormalFiber)
abbrev normalSpaceType := type_of% (@normalSpace)
abbrev tangentProjectionType := type_of% (@tangentProjection)
abbrev normalProjectionType := type_of% (@normalProjection)
abbrev GeometryType := type_of% (@Geometry)
def geometryValue : GeometryType := @Geometry
abbrev IsMinimalType := type_of% (@IsMinimal)
abbrev NormalDataType := type_of% (@NormalData)
def normalDataValue : NormalDataType := @NormalData
abbrev RealizationType := type_of% (@Realization)
def realizationValue : RealizationType := @Realization
abbrev CongruentType := type_of% (@Congruent)

end Specs.Geo0702.Immersion.ImmersionData
