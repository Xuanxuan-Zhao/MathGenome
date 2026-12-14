import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.PolarVolumeConverse

set_option autoImplicit false

open scoped ENNReal

namespace Specs.Geo0701.C0503

open SmoothManifolds.ModelData SmoothManifolds.AtlasData SmoothManifolds.TangentData
  SmoothManifolds.MaximalFlowData
open P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.GeodesicData P202.PolarComparisonData P202.PolarIntegrationData
  P202.BishopGromovData P202.SpaceFormData P202.HyperboloidData P202.ModelPolarData
  P202.ConstantCurvaturePolarData
open Geo0701.Specs.OpenIsometry (CenteredPolarIsometryValue)

universe u v

def HasCenteredPolarIsometry {n : ℕ} {M : Type u} {X : Type v}
    [TopologicalSpace M] [TopologicalSpace X] [ConnectedSpace M] [ConnectedSpace X]
    {S : SmoothManifold n .euclidean M} {T : SmoothManifold n .euclidean X}
    (g : RiemannianMetric S) (h : RiemannianMetric T) (p : M) (o : X) (r : ℝ) : Prop :=
  ∃ (F : CurveFamily (Phase S)) (G : CurveFamily (Phase T)) (f : M → X) (j : X → M),
    CenteredPolarIsometryValue g h F G p o r f j

/-- An isometry given by corresponding polar coordinates, including the centers,
to an actual simply connected model whose ball-volume profile is `V`. -/
def IsometricToModelBall {n : ℕ} {M : Type u}
    [TopologicalSpace M] [ConnectedSpace M] {S : SmoothManifold n .euclidean M}
    (g : RiemannianMetric S) (p : M) (r k : ℝ) (V : ℝ → ℝ≥0∞) : Prop :=
  (k = 0 ∧ ∃ (B : EuclideanModel n) (hB : B.Conclusion) (o : E n),
    V = modelVolume B.metric o ∧
    letI := hB.1
    HasCenteredPolarIsometry g B.metric p o r) ∨
  (∃ a : ℝ, 0 < a ∧ k = (a ^ 2)⁻¹ ∧
    ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A) (hB : B.Conclusion)
      (o : Sphere n a),
      V = modelVolume B.metric o ∧
      letI := hB.1
      HasCenteredPolarIsometry g B.metric p o r) ∨
  (∃ a : ℝ, 0 < a ∧ k = -(a ^ 2)⁻¹ ∧
    ∃ (T : SmoothManifold n .euclidean (Hyperboloid n a))
      (h : RiemannianMetric T) (D : Connection (tangentBundle T)),
      HasProjectionChart T ∧ IsInduced h ∧ IsLeviCivita h D ∧ LengthMetricComplete h ∧
      ∃ (hX : ConnectedSpace (Hyperboloid n a)) (o : Hyperboloid n a),
        SimplyConnectedSpace (Hyperboloid n a) ∧ V = modelVolume h o ∧
        letI := hX
        HasCenteredPolarIsometry g h p o r)

/-- C05.03 for every actual profile of the comparison model. The radius is a
positive real strictly below the comparison radius. -/
def volume_rigidityType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g →
    ∀ (C : Connection (tangentBundle S)), IsLeviCivita g C →
    ∀ (Rm : CurvatureTensor S), RepresentsCurvature C Rm →
    ∀ (k : ℝ), RicciLowerBound g Rm k →
    ∀ (p : M) (r : ℝ), 0 < r → ENNReal.ofReal r < rho k →
    ∀ (V : ℝ → ℝ≥0∞), IsModelVolume n k V →
      let EqVolume := ballVolume g p r =
        omega n * ENNReal.ofReal (∫ t in (0 : ℝ)..r, s k t ^ (n - 1))
      (EqVolume ↔ IsometricToModelBall g p r k V) ∧
      (EqVolume ↔ ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < r ∧ volumeRatio g p V r₀ = volumeRatio g p V r)

end Specs.Geo0701.C0503
