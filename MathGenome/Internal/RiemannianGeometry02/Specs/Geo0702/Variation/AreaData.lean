import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.ImmersionData
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.SmoothMetrics
import MathGenome.Internal.TopologyRiemannianGeometry.P202.Geometry.CurvatureAlgebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Classical Topology CompactlySupported
open Filter

namespace Specs.Geo0702.Variation.AreaData

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.BundleOperationsData
  _root_.SmoothManifolds.BoundaryData _root_.SmoothManifolds.DensityIntegrationData
open P202.MetricData P202.ConnectionData P202.VolumeVariationData P202.ScalarData
open P202.CurvatureData
open P202.RicciData (ricci)
open Specs.Geo0702.Immersion.ImmersionData (Geometry normalSpace)

universe u
variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {F : M → N} {i : SmoothImmersion S T F}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

/-- A variation starting at the given immersion and fixed off a common compact
subset of the source interior throughout its open time domain. -/
structure SupportedVariation (S : SmoothManifold n a M)
    (T : SmoothManifold (n + 1) b N) (F : M → N) where
  variation : SmoothVariation S T
  initial : variation.map 0 = F
  fixed : ∃ K : Set M, IsCompact K ∧ K ⊆ (intrinsicBoundary S)ᶜ ∧
    ∀ s ∈ variation.domain, ∀ p ∉ K, variation.map s p = F p

/-- Pull back the ambient metric on the open time domain. The value outside
that domain extends the family for the real-parameter API. -/
def sliceMetric (V : SupportedVariation S T F) (h : RiemannianMetric T)
    (s : ℝ) : RiemannianMetric S :=
  if hs : s ∈ V.variation.domain then
    P202.Geometry.SmoothMetrics.pullbackMetric h (V.variation.map s)
      (V.variation.immersion s hs)
  else
    P202.Geometry.SmoothMetrics.pullbackMetric h (V.variation.map 0)
      (initialImmersion V.variation)

def affectedArea (V : SupportedVariation S T F) (h : RiemannianMetric T) : ℝ → ℝ :=
  localVolumeChange (sliceMetric V h)

/-- A global smooth unit section of the normal line of the immersion. -/
structure UnitNormal (G : Geometry i g h) where
  section_ : letI := (normalSpace i G.ambientMetric G.splitting).topology
    Section (normalSpace i G.ambientMetric G.splitting).bundle
  unit : letI := (normalSpace i G.ambientMetric G.splitting).topology
    ∀ p, G.normalMetric.form p (section_.val p) (section_.val p) = 1

def ambientNormal {G : Geometry i g h} (ν : UnitNormal G) (p : M) :
    TangentSpace T (F p) :=
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  (ν.section_.val p).val

/-- Smooth real functions whose closed support is compact and lies in the
interior, including the zero function on the empty source. -/
def NormalTest (S : SmoothManifold n a M) :=
  { f : GlobalSmooth S // HasCompactSupport f.val ∧
    tsupport f.val ⊆ (intrinsicBoundary S)ᶜ }

def HasNormalVelocity (V : SupportedVariation S T F) {G : Geometry i g h}
    (ν : UnitNormal G) (f : NormalTest S) : Prop :=
  ∀ p, cast (congrArg (TangentSpace T) (congrFun V.initial p))
    (variationVelocity V.variation p) = f.val.val p • ambientNormal ν p

def shapeOperator {G : Geometry i g h} (ν : UnitNormal G) (p : M) :
    TangentSpace S p →ₗ[ℝ] TangentSpace S p :=
  letI := (normalSpace i G.ambientMetric G.splitting).topology
  G.shape p (ν.section_.val p)

/-- The metric contraction of (v,w) ↦ g(Av,Aw), i.e. tr(A* A). -/
def shapeNormSq {G : Geometry i g h} (ν : UnitNormal G) (p : M) : ℝ :=
  metricTrace g p ((pairing g p).compl₁₂ (shapeOperator ν p) (shapeOperator ν p))

/-- The curvature tensor of the ambient Levi-Civita connection in the geometry. -/
def ambientCurvature (G : Geometry i g h) : CurvatureTensor T :=
  Classical.choose (P202.Geometry.CurvatureAlgebra.tensor_exists_unique
    G.ambientLeviCivita).exists

def normalRicci {G : Geometry i g h} (ν : UnitNormal G) (p : M) : ℝ :=
  ricci (ambientCurvature G) (F p) (ambientNormal ν p) (ambientNormal ν p)

def indexIntegrand {G : Geometry i g h} (ν : UnitNormal G) (f : NormalTest S) (p : M) : ℝ :=
  pairing g p ((gradient g f.val).val p) ((gradient g f.val).val p) -
    (shapeNormSq ν p + normalRicci ν p) * (f.val.val p)^2

def IndexIntegrandCompact : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (ν : UnitNormal G) (f : NormalTest S),
    ∃ q : C_c(M, ℝ), (q : M → ℝ) = indexIntegrand ν f

/-- Integral of the unique compact continuous representative. Its existence
is the independent obligation IndexIntegrandCompact. -/
def indexForm {G : Geometry i g h} (ν : UnitNormal G) (f : NormalTest S) : ℝ :=
  if H : ∃ q : C_c(M, ℝ), (q : M → ℝ) = indexIntegrand ν f then
    P202.VolumeData.integral g H.choose
  else 0

def IsNormallyStable {G : Geometry i g h} (ν : UnitNormal G) : Prop :=
  ∀ f : NormalTest S, 0 ≤ indexForm ν f

def IsNormallyUnstable {G : Geometry i g h} (ν : UnitNormal G) : Prop :=
  ∃ f : NormalTest S, indexForm ν f < 0

def SliceMetricsInduced : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F) (h : RiemannianMetric T),
    InducedMetrics V.variation h (sliceMetric V h)

def AreaDensityDifferenceCompact : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} (V : SupportedVariation S T F) (h : RiemannianMetric T),
    ∀ᶠ s in 𝓝 (0 : ℝ), ∃ ρ : CompactDensity S,
      ρ.field = fun p => P202.VolumeData.density (sliceMetric V h s) p -
        P202.VolumeData.density (sliceMetric V h 0) p

abbrev SupportedVariationType := type_of% (@SupportedVariation)
def supportedVariationValue : SupportedVariationType := @SupportedVariation
abbrev sliceMetricType := type_of% (@sliceMetric)
abbrev affectedAreaType := type_of% (@affectedArea)
abbrev UnitNormalType := type_of% (@UnitNormal)
def unitNormalValue : UnitNormalType := @UnitNormal
abbrev ambientNormalType := type_of% (@ambientNormal)
abbrev NormalTestType := type_of% (@NormalTest)
abbrev HasNormalVelocityType := type_of% (@HasNormalVelocity)
abbrev shapeOperatorType := type_of% (@shapeOperator)
abbrev shapeNormSqType := type_of% (@shapeNormSq)
abbrev ambientCurvatureType := type_of% (@ambientCurvature)
abbrev normalRicciType := type_of% (@normalRicci)
abbrev indexIntegrandType := type_of% (@indexIntegrand)
abbrev indexFormType := type_of% (@indexForm)
abbrev IsNormallyStableType := type_of% (@IsNormallyStable)
abbrev IsNormallyUnstableType := type_of% (@IsNormallyUnstable)

end Specs.Geo0702.Variation.AreaData
