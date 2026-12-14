import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.ConnectorConvexity

set_option autoImplicit false

namespace Specs.Geo0701.UniqueAxis

open SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData P202.GeodesicData P202.LeviCivitaData
  P202.CurvatureData P202.CompletenessData P202.CompleteExponentialData P202.KillingHopfData
open Specs.Geo0701.GeodesicLines Specs.Geo0701.ConnectorConvexity

universe u

/-- The displacement comparison for iterates of the same Riemannian isometry. -/
def iterateDisplacementType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (A : M ≃ₜ M), IsRiemannianIsometry g g A →
    ∀ (x y : M) (j : ℕ),
      |lengthDistance g x ((A : M → M)^[j] x) -
        lengthDistance g y ((A : M → M)^[j] y)| ≤ 2 * lengthDistance g x y

/-- Positive translation parameters along any two unit axes agree. -/
def translationLengthType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    {S : SmoothManifold n .euclidean M} (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (A : M ≃ₜ M), IsRiemannianIsometry g g A →
    ∀ (q r : ℝ → Phase S), isUnitLineValue g C hC q → isUnitLineValue g C hC r →
    ∀ (a b : ℝ), 0 < a → 0 < b →
      (∀ t : ℝ, A (linePositionValue q t) = linePositionValue q (t + a)) →
      (∀ t : ℝ, A (linePositionValue r t) = linePositionValue r (t + b)) → a = b

/-- On a complete simply connected negatively curved manifold, the axis image is unique. -/
def uniqueImageType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S), RepresentsCurvature C R →
    StrictlyNegativeSectionalCurvature g R → LengthMetricComplete g →
    ∀ (A : M ≃ₜ M) (q r : ℝ → Phase S),
      isPositiveAxisValue g C hC A q → isPositiveAxisValue g C hC A r →
      Set.range (linePositionValue q) = Set.range (linePositionValue r)

/-- A commuting Riemannian isometry takes the parametrized axis to a positive
axis and preserves its image. -/
def centralizerType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M] [SimplyConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S)
    (C : Connection (tangentBundle S)) (hC : IsLeviCivita g C)
    (R : CurvatureTensor S), RepresentsCurvature C R →
    StrictlyNegativeSectionalCurvature g R → LengthMetricComplete g →
    ∀ (A B : M ≃ₜ M), IsRiemannianIsometry g g B →
    (∀ x : M, A (B x) = B (A x)) →
    ∀ q : ℝ → Phase S, isPositiveAxisValue g C hC A q →
      (∃ r : ℝ → Phase S, isPositiveAxisValue g C hC A r ∧
        ∀ t, linePositionValue r t = B (linePositionValue q t)) ∧
      B '' Set.range (linePositionValue q) = Set.range (linePositionValue q)

end Specs.Geo0701.UniqueAxis
