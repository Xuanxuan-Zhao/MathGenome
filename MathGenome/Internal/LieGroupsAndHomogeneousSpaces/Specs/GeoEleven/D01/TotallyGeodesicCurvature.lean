import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.D01.GenomeCurvature
import MathGenome.Internal.LieGroupsAndHomogeneousSpaces.Specs.GeoEleven.C06.GeodesicBasic
import MathGenome.Internal.RiemannianGeometry02.Specs.Geo0702.Immersion.ImmersionGeometry

open Set
open scoped ContDiff Manifold
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
open _root_.GeoEleven (RiemannianMetricData)
open _root_.GeoEleven.GenomeAtlas
open Specs.GeoEleven.AffineDefs Specs.GeoEleven.GeodesicDefs
  Specs.GeoEleven.CurvatureDefs Specs.GeoEleven.LeviCivitaBasic Specs.GeoEleven.GenomeMetrics
open P202.MetricData Specs.Geo0702.Immersion.ImmersionData

namespace Specs.GeoEleven.TotallyGeodesicCurvature

noncomputable section

universe u e f
variable {E : Type e} {F : Type f} {M N : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- Every locally defined affinely parametrized geodesic maps to a geodesic
with its given parameter and the pushed-forward velocity. -/
def TotallyGeodesicValue (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (D : AffineConnectionValue (M := N) 𝓘(ℝ, F)) (i : M → N) : Prop :=
  ∀ (c : ℝ → M) (V : (t : ℝ) → TangentSpace 𝓘(ℝ, E) (c t)) (J : Set ℝ),
    IsOpen J → IsGeodesicOnValue C c V J →
    IsGeodesicOnValue D (i ∘ c)
      (fun t => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i (c t) (V t)) J

set_option linter.checkUnivs false in
abbrev TotallyGeodesicType := type_of% @TotallyGeodesicValue.{u, e, f}

/-- A smooth immersion with its induced metric admits the corresponding
normal geometry. It is totally geodesic exactly when its second fundamental
form vanishes, in which case ambient curvature on tangent vectors agrees
as a vector with the intrinsic curvature carried by the differential. -/
def immersionType : Prop :=
  ∀ {E : Type e} {F : Type f} {M N : Type u}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace N] [T2Space N] [SecondCountableTopology N]
    [ChartedSpace F N] [IsManifold 𝓘(ℝ, F) ∞ N],
  ∀ (g : RiemannianMetricData (M := M) 𝓘(ℝ, E))
    (h : RiemannianMetricData (M := N) 𝓘(ℝ, F))
    (C : AffineConnectionValue (M := M) 𝓘(ℝ, E))
    (D : AffineConnectionValue (M := N) 𝓘(ℝ, F)),
    IsLeviCivitaValue g C → IsLeviCivitaValue h D →
  ∀ (i : M → N), ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ i →
    (∀ p, Function.Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p)) →
    (∀ p v w, g.inner p v w =
      h.inner (i p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p v)
        (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p w)) →
    ∃ (n m : ℕ) (a : E ≃L[ℝ] Euclidean n) (b : F ≃L[ℝ] Euclidean m)
      (S : SmoothManifold n .euclidean M) (T : SmoothManifold m .euclidean N)
      (L : FiberComparison E S) (K : FiberComparison F T)
      (g' : RiemannianMetric S) (h' : RiemannianMetric T)
      (j : SmoothImmersion S T i) (G : Geometry j g' h'),
      Matches a S ∧ Matches b T ∧
      (∀ p, _root_.GeoEleven.GenomeTangent.Evaluates p (L p)) ∧
      (∀ p, _root_.GeoEleven.GenomeTangent.Evaluates p (K p)) ∧
      PairingsAgree L g g' ∧ PairingsAgree K h h' ∧
      (∀ p v, j.differential p (L p v) = K (i p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p v)) ∧
      (TotallyGeodesicValue C D i ↔ ∀ p v w, G.secondFundamental p v w = 0) ∧
      (TotallyGeodesicValue C D i →
        ∀ (R : CurvatureTensorData (M := M) 𝓘(ℝ, E))
          (R' : CurvatureTensorData (M := N) 𝓘(ℝ, F)),
        RepresentsAffineCurvatureValue C R → RepresentsAffineCurvatureValue D R' →
        ∀ p v w z, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p (R.val p v w z) =
          R'.val (i p) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p v)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p w)
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) i p z))

end
end Specs.GeoEleven.TotallyGeodesicCurvature
