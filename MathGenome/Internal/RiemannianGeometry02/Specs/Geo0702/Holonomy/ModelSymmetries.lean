import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.QuadricReflections
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.ProductMetric

set_option autoImplicit false

namespace Specs.Geo0702.Holonomy.ModelSymmetries

open _root_.SmoothManifolds.AtlasData _root_.SmoothManifolds.MapData
open P202.SpaceFormData P202.HyperboloidData P202.MetricData
open Specs.Geo06.ProductTangentSpaces
open Specs.Geo0702.Core.Models (HyperboloidModel)
open Specs.Geo0702.Holonomy.Reflection Specs.Geo0702.Holonomy.QuadricReflections
open Specs.Geo0702.Holonomy.GlobalReflections (scaleMetricValue)
open Specs.Geo0702.Holonomy.ProductMetric (HasProductPairing)

universe u

/-- The same Euclidean point reflection works for every positive constant scaling. -/
def EuclideanReflections : Prop :=
  ∀ {n : ℕ} (A : EuclideanModel n) (p : E n),
    ∃ s : Diffeomorph A.manifold.smoothStructure.val A.manifold.smoothStructure.val,
      (∀ q, s.toEquiv q = (2 : ℕ) • p - q) ∧
      IsGlobalInvolutiveReflectionValue A.metric p s ∧
      ∀ (k : ℝ) (hk : 0 < k),
        IsGlobalInvolutiveReflectionValue (scaleMetricValue A.metric k hk) p s

/-- Each positive radius gives a round sphere carrying the prescribed symmetries. -/
def RoundSphereReflections : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a →
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A),
      ∀ p : Sphere n a,
        ∃ s : Diffeomorph B.manifold.smoothStructure.val B.manifold.smoothStructure.val,
          (∀ q, (s.toEquiv q).val = sphericalFormula a p.val q.val) ∧
          IsGlobalInvolutiveReflectionValue B.metric p s ∧
          ∀ (k : ℝ) (hk : 0 < k),
            IsGlobalInvolutiveReflectionValue (scaleMetricValue B.metric k hk) p s

/-- The future-sheet reflection works on the induced metric and its rescalings. -/
def HyperboloidReflections : Prop :=
  ∀ {n : ℕ} {a : ℝ}, 0 < a → ∀ (B : HyperboloidModel n a) (p : Hyperboloid n a),
    ∃ s : Diffeomorph B.manifold.smoothStructure.val B.manifold.smoothStructure.val,
      (∀ q, (s.toEquiv q).val = hyperbolicFormula a p.val q.val) ∧
      IsGlobalInvolutiveReflectionValue B.metric p s ∧
      ∀ (k : ℝ) (hk : 0 < k),
        IsGlobalInvolutiveReflectionValue (scaleMetricValue B.metric k hk) p s

/-- The future-sheet models exist in every dimension and positive radius. -/
def HyperboloidModelsWithReflections : Prop :=
  ∀ (n : ℕ) (a : ℝ), 0 < a →
    ∃ B : HyperboloidModel n a,
      ∀ p : Hyperboloid n a,
        ∃ s : Diffeomorph B.manifold.smoothStructure.val B.manifold.smoothStructure.val,
          (∀ q, (s.toEquiv q).val = hyperbolicFormula a p.val q.val) ∧
          IsGlobalInvolutiveReflectionValue B.metric p s ∧
          ∀ (k : ℝ) (hk : 0 < k),
            IsGlobalInvolutiveReflectionValue (scaleMetricValue B.metric k hk) p s

/-- The product map is a global geodesic reflection for the sum metric. -/
def ProductReflections : Prop :=
  ∀ {n m : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold m .euclidean N}
    {P : SmoothManifold (n + m) .euclidean (M × N)}
    (hP : IsOrdinaryProduct S T P)
    {g : RiemannianMetric S} {h : RiemannianMetric T} {G : RiemannianMetric P},
    HasProductPairing hP g h G →
    ∀ {p : M} {q : N}
      {s : Diffeomorph S.smoothStructure.val S.smoothStructure.val}
      {t : Diffeomorph T.smoothStructure.val T.smoothStructure.val},
      IsGlobalIsometricReflectionValue g p s → IsGlobalIsometricReflectionValue h q t →
      ∃ r : Diffeomorph P.smoothStructure.val P.smoothStructure.val,
        (∀ z, r.toEquiv z = (s.toEquiv z.1, t.toEquiv z.2)) ∧
        IsGlobalIsometricReflectionValue G (p, q) r ∧
        (Function.Involutive s.toEquiv → Function.Involutive t.toEquiv →
          Function.Involutive r.toEquiv)

end Specs.Geo0702.Holonomy.ModelSymmetries
