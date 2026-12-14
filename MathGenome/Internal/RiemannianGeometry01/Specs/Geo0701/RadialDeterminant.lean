import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.RadialData
import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.ExponentialNormalCoordinates

import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false

open scoped ENNReal
open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.GeodesicData P202.CurvatureData
  P202.LeviCivitaData P202.ExponentialData P202.ExponentialJacobiData P202.CutTimeData P202.PolarVolumeData
open MeasureTheory

namespace Geo0701Specs.RadialDeterminant

open Geo0701Specs.RadialData hiding radialDensity sphereMeasure

universe u

/-- Angular derivatives are the normal Jacobi fields with the given initial
normal velocity, transported to the geodesic fiber. -/
def angularType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)) (hF : IsMaximalFamily S C F)
      (p : M) (v : UnitDirection g p) (D : NormalJacobiSystem C R F p v),
      IsOrthonormalNormalFrame g D →
      ∀ (t : ℝ), t ∈ timeDomain F p v →
      ∀ (h : fiberExponential F p (t • v.val) = (F.curve ⟨p, v.val⟩ t).1)
        (z : Euclidean (n - 1)),
        ∃ X : angularSpace g p v, X.val = initialFrame hF D z ∧
          angularDifferentialAlong g F p v t h X = D.frame t (D.A t z)

/-- The radial derivative is the velocity on the actual maximal interval. -/
def radialType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    {g : RiemannianMetric S} (C : Connection (tangentBundle S))
    (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (t : ℝ), t ∈ timeDomain F p v →
    ∀ h : fiberExponential F p (t • v.val) = (F.curve ⟨p, v.val⟩ t).1,
      castTangent S h (fiberDifferential S F p (t • v.val) v.val) =
        (F.curve ⟨p, v.val⟩ t).2

/-- The unsigned Jacobi determinant gives the polar density even at singular
exponential differentials and on incomplete rays. -/
def densityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (R : CurvatureTensor S), RepresentsCurvature C R →
    ∀ (F : CurveFamily (Phase S)), IsMaximalFamily S C F →
    ∀ (p : M) (v : UnitDirection g p) (D : NormalJacobiSystem C R F p v),
      IsOrthonormalNormalFrame g D →
      ∀ (t : ℝ), 0 < t → t ∈ timeDomain F p v →
        Geo0701Specs.RadialData.radialDensity g F p v t = |LinearMap.det (D.A t).toLinearMap|

/-- In orthonormal tangent coordinates the polar map sends the weighted product
of positive radial Lebesgue measure and round sphere measure to Lebesgue measure. -/
def normalizationType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] {S : SmoothManifold n .euclidean M},
    0 < n → ∀ (g : RiemannianMetric S) (p : M)
      (E : TangentSpace S p ≃ₗ[ℝ] Euclidean n), IsOrthonormalCoordinates g p E →
      Measure.map (fun tv : ℝ × UnitDirection g p => tv.1 • E tv.2.val)
        (((volume.restrict (Set.Ioi (0 : ℝ))).prod (Geo0701Specs.RadialData.sphereMeasure g p)).withDensity
           (fun tv => ENNReal.ofReal (tv.1 ^ (n - 1)))) = volume

end Geo0701Specs.RadialDeterminant
