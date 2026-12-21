import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.LeviCivitaBasic
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.CurvatureDefs
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.PartnerData
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Holonomy.Reflection
import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0202

open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open P202.ConnectionData P202.MetricData
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.CurvatureDefs
open Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GenomeMetrics
open _root_.GeoEleven (RiemannianMetricData)
open _root_.GeoEleven.GenomeAtlas _root_.GeoEleven.GenomeTangent
open Specs.Geo0702.Core.Geodesics Specs.Geo0702.Holonomy.PartnerData

namespace Specs.GeoEleven.GenomeCurvature

local notation "Riem" => riemannianCurvatureValue

/-- Curvature and its derivative under the tangent identification, together with
the metric curvature identities and the comparison of both contractions. -/
structure ComparisonLaws
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E]
    {n : ℕ} {S : SmoothManifold n .euclidean M}
    (L : FiberComparison E S) (F : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) ≃ₗ[ℝ] Field S)
    (g : RiemannianMetricData (M := M) 𝓘(ℝ, E)) (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (h : RiemannianMetric S) (R : CurvatureTensorData (M := M) 𝓘(ℝ, E)) : Prop where
  represents : RepresentsAffineCurvatureValue C R
  unique : ∀ U, RepresentsAffineCurvatureValue C U → U = R
  curvature : ∀ (p : M) (x y z : TangentSpace 𝓘(ℝ, E) p),
    L p (R.val p x y z) = (Riem h).val p (L p x) (L p y) (L p z)
  derivative : ∀ (W X Y Z : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E)) (p : M),
    L p (covariantCurvatureDerivativeValue C R W X Y Z p) =
      P202.SecondBianchiData.covariantDerivative (leviCivitaConnectionValue h) (Riem h) p
        ((F W).val p) ((F X).val p) ((F Y).val p) ((F Z).val p)
  parallel : HasParallelCurvatureValue C R ↔
    Specs.Geo0702.Holonomy.Reflection.HasParallelCurvatureValue
      (leviCivitaConnectionValue h) (Riem h)
  skewAdjoint : ∀ (p : M) (x y z w : TangentSpace 𝓘(ℝ, E) p),
    g.inner p (R.val p x y z) w = -g.inner p z (R.val p x y w)
  firstBianchi : ∀ (p : M) (x y z : TangentSpace 𝓘(ℝ, E) p),
    R.val p x y z + R.val p y z x + R.val p z x y = 0
  sectional : ∀ (p : M) (x y : TangentSpace 𝓘(ℝ, E) p) (hxy : LinearIndependent ℝ ![x, y]),
    ∃ hxy' : LinearIndependent ℝ ![L p x, L p y],
      sectionalCurvatureValue g R p x y hxy =
        P202.CurvatureData.sectionalCurvature h (Riem h) p (L p x) (L p y) hxy'
  ricci : ∀ (p : M) (y z : TangentSpace 𝓘(ℝ, E) p),
    ricciValue R p y z = P202.RicciData.ricci (Riem h) p (L p y) (L p z)
  ricciSymmetric : ∀ (p : M) (y z : TangentSpace 𝓘(ℝ, E) p), ricciValue R p y z = ricciValue R p z y

/-- The comparison applies on every matching atlas and for every Levi-Civita
connection of every smooth metric on that atlas. -/
def comparisonType : Prop :=
  ∀ {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [FiniteDimensional ℝ E],
    ∀ {n : ℕ} (a : E ≃L[ℝ] Euclidean n) (S : SmoothManifold n .euclidean M),
    Matches a S →
    ∃ (L : FiberComparison E S) (F : SmoothVectorFieldValue (M := M) 𝓘(ℝ, E) ≃ₗ[ℝ] Field S)
      (D : AffineConnectionValue (M := M) 𝓘(ℝ, E) ≃ Connection (tangentBundle S))
      (e : RiemannianMetricData (M := M) 𝓘(ℝ, E) ≃ RiemannianMetric S),
      (∀ p, Evaluates p (L p)) ∧
      (∀ X p, (F X).val p = L p (X p)) ∧
      (∀ C X Y, F (C.cov X Y) = (D C).cov (F X) (F Y)) ∧
      (∀ g, PairingsAgree L g (e g)) ∧
      (∀ g C, IsLeviCivitaValue g C ↔ D C = leviCivitaConnectionValue (e g)) ∧
      ∀ g C, IsLeviCivitaValue g C →
        ∃ R, ComparisonLaws L F g C (e g) R

end Specs.GeoEleven.GenomeCurvature
