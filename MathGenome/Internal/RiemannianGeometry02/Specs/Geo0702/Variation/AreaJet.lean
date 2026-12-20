import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Variation.AreaData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.CurveCovariantDerivative

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

noncomputable section
open scoped Classical

namespace Specs.Geo0702.Variation.AreaJet

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleOperationsData _root_.SmoothManifolds.SectionExtensionData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.VolumeVariationData
  P202.CurveConnectionData P202.ScalarData
open P202.RicciData (IsOrthonormalBasis)
open Specs.Geo0702.Immersion.ImmersionData Specs.Geo0702.Variation.AreaData

universe u
variable {n : ℕ} {a b : ModelKind} {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N]
  {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
  {F : M → N} {i : SmoothImmersion S T F}
  {g : RiemannianMetric S} {h : RiemannianMetric T}

/-- The entry in the Gram matrix in a fixed basis of the source tangent space. -/
def gramEntry (V : SupportedVariation S T F) (h : RiemannianMetric T)
    (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) (j k : Fin n) (s : ℝ) : ℝ :=
  pairing (sliceMetric V h s) p (e j) (e k)

/-- The time covariant derivative of the time velocity, identified with a
vector along the initial immersion. -/
def acceleration (G : Geometry i g h) (V : SupportedVariation S T F)
    (p : M) : TangentSpace T (F p) :=
  cast (congrArg (TangentSpace T) (congrFun V.initial p))
    (covariantDerivative G.ambientLeviCivita (fun s => V.variation.map s p)
      (fun s => P202.CurveData.velocity T (fun t => V.variation.map t p) s) 0)

/-- The first contraction in the area variation, also applicable to acceleration. -/
def derivativeTrace (G : Geometry i g h)
    (W : (q : M) → TangentSpace T (F q)) (p : M)
    (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) : ℝ :=
  letI := (ambientBundle i).space.topology
  ∑ j, pairing h (F p) (pointDerivative G.ambientConnection W p (e j))
    (i.differential p (e j))

def GramInitial : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    (G : Geometry i g h) (V : SupportedVariation S T F)
    (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
    IsOrthonormalBasis g p e →
    ∀ j k, gramEntry V h p e j k 0 = if j = k then 1 else 0

def GramFirst : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (V : SupportedVariation S T F)
    (ν : UnitNormal G) (f : NormalTest S), HasNormalVelocity V ν f →
    ∀ (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)) (j k : Fin n),
      HasDerivAt (gramEntry V h p e j k)
        (-2 * f.val.val p * pairing g p (shapeOperator ν p (e j)) (e k)) 0

def GramSecondTrace : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    {G : Geometry i g h} (V : SupportedVariation S T F)
    (ν : UnitNormal G) (f : NormalTest S), HasNormalVelocity V ν f →
    ∀ (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
      IsOrthonormalBasis g p e →
      HasDerivAt (deriv (fun s => (∑ j, gramEntry V h p e j j s) / 2))
        (pairing g p ((gradient g f.val).val p) ((gradient g f.val).val p) +
          (f.val.val p)^2 * shapeNormSq ν p - (f.val.val p)^2 * normalRicci ν p +
          derivativeTrace G (acceleration G V) p e) 0

def AccelerationSmooth : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    (G : Geometry i g h) (V : SupportedVariation S T F),
    letI := (ambientBundle i).space.topology
    SmoothSection (ambientBundle i).space.bundle (acceleration G V)

/-- The contraction of the pulled-back ambient derivative of any smooth
field along the immersion, in particular of the acceleration. -/
def DerivativeTraceSplit : Prop :=
  ∀ {n : ℕ} {a b : ModelKind} {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n a M} {T : SmoothManifold (n + 1) b N}
    {F : M → N} {i : SmoothImmersion S T F}
    {g : RiemannianMetric S} {h : RiemannianMetric T}
    (G : Geometry i g h) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    letI := (ambientBundle i).space.topology
    ∀ (W : Section (ambientBundle i).space.bundle),
    ∃ Y : Field S,
      (∀ p, Y.val p = tangentProjection i G.ambientMetric G.splitting p (W.val p)) ∧
      ∀ (p : M) (e : Module.Basis (Fin n) ℝ (TangentSpace S p)),
        IsOrthonormalBasis g p e →
        derivativeTrace G W.val p e = divergence C Y p -
          pairing h (F p) (meanCurvature (E := fun q => NormalFiber i G.ambientMetric q) g G.secondFundamental p).val (W.val p)

end Specs.Geo0702.Variation.AreaJet
