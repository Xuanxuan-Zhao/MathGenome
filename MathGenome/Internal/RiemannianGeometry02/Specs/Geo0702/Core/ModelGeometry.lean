import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Core.Models
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.ImmersionData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000

namespace Specs.Geo0702.Core.ModelGeometry

open _root_.SmoothManifolds (ModelKind)
open _root_.SmoothManifolds.ModelData _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.TangentData
  _root_.SmoothManifolds.BundleData _root_.SmoothManifolds.FrameData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.ConstantCurvaturePolarData P202.CompletenessData P202.KillingHopfData
open Specs.Geo0702.Core.Models (SpaceForm)
open Specs.Geo0702.Immersion.ImmersionData

universe u v w

/-- Constant sectional curvature determines the entire curvature operator. -/
def CurvatureFormula : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M]
    {S : SmoothManifold n .euclidean M} {g : RiemannianMetric S}
    {C : Connection (tangentBundle S)} (R : CurvatureTensor S) (c : ℝ),
    IsLeviCivita g C → RepresentsCurvature C R → ConstantSectional g R c →
    ∀ p x y z, R.val p x y z =
      c • (pairing g p y z • x - pairing g p x z • y)

/-- A complete simply connected model with the full curvature operator of the
given curvature, including the standard model identification in `SpaceForm`. -/
def ModelExists : Prop :=
  ∀ (d : ℕ), 2 ≤ d → ∀ c : ℝ, ∃ Q : SpaceForm.{u} d c,
    letI := Q.topology
    ∀ p x y z, Q.curvature.val p x y z =
      c • (pairing Q.metric p y z • x - pairing Q.metric p x z • y)

/-- Every complete simply connected target of the specified curvature is
globally isometric to the chosen standard space form. -/
def ModelIsometry : Prop :=
  ∀ {d : ℕ} {c : ℝ}, 2 ≤ d → (Q : SpaceForm.{u} d c) →
    ∀ {N : Type u} [TopologicalSpace N] [SimplyConnectedSpace N]
      {T : SmoothManifold d .euclidean N} {h : RiemannianMetric T}
      {D : Connection (tangentBundle T)} (R : CurvatureTensor T),
      IsLeviCivita h D → RepresentsCurvature D R → ConstantSectional h R c →
      LengthMetricComplete h → Nonempty (@CrossIsometry d Q.carrier N Q.topology _ Q.manifold T Q.metric h)

/-- Postcomposition with an ambient isometry transports the realization and
acts on its specified normal identification by the ambient differential. -/
def TransportRealization : Prop :=
  ∀ {n d k : ℕ} {M N P : Type u} [TopologicalSpace M] [TopologicalSpace N]
    [TopologicalSpace P]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold d .euclidean N}
    {U : SmoothManifold d .euclidean P}
    {g : RiemannianMetric S} {h : RiemannianMetric T} {j : RiemannianMetric U}
    {ι : Type v} {E : M → Type w}
    [∀ p, AddCommGroup (E p)] [∀ p, Module ℝ (E p)]
    [TopologicalSpace (Bundle.TotalSpace (Euclidean k) E)]
    {B : SmoothVectorBundle S k ι E} {D : NormalData B}
    (e : CrossIsometry T U h j) (R : Realization g h D),
    ∃ R' : Realization g j D, ∃ hmap : ∀ p, e.homeomorph (R.map p) = R'.map p,
      letI := (normalSpace R.immersion R.geometry.ambientMetric R.geometry.splitting).topology
      letI := (normalSpace R'.immersion R'.geometry.ambientMetric R'.geometry.splitting).topology
      ∀ p ξ, cast (congrArg (TangentSpace U) (hmap p))
        (e.linear (R.map p) (R.normalIso.equiv p ξ).val) =
        (R'.normalIso.equiv p ξ).val

end Specs.Geo0702.Core.ModelGeometry
