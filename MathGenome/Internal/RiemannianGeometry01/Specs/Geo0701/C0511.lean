import MathGenome.Internal.TopologyRiemannianGeometry.P202Specs.Geometry.BishopGromov

set_option autoImplicit false

open scoped ENNReal Topology

namespace Geo0701Specs.C0511

open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.PolarComparisonData P202.BishopGromovData
  P202.SpaceFormData P202.ModelPolarData P202.HyperboloidData
  P202.PolarIntegrationData P202.ConstantCurvaturePolarData
open Filter

universe u

/-- The actual model profiles exist in all three signs of curvature, with the
prescribed radius for the round sphere and the induced upper sheet. -/
def model_profilesType : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ k : ℝ,
    ∃ V : ℝ → ℝ≥0∞, IsModelVolume n k V ∧
      (k = 0 → ∃ (G : EuclideanModel n) (q : E n),
        G.Conclusion ∧ V = modelVolume G.metric q) ∧
      (0 < k →
        let a := 1 / Real.sqrt |k|
        ∃ (A : EuclideanModel (n + 1)) (B : SphericalModel n a A) (q : Sphere n a),
          B.Conclusion ∧ V = modelVolume B.metric q) ∧
      (k < 0 →
        let a := 1 / Real.sqrt |k|
        ∃ (S : SmoothManifold n .euclidean (Hyperboloid n a))
          (g : RiemannianMetric S) (C : Connection (tangentBundle S))
          (q : Hyperboloid n a),
          HasProjectionChart S ∧ IsInduced g ∧ IsLeviCivita g C ∧
          LengthMetricComplete g ∧ SimplyConnectedSpace (Hyperboloid n a) ∧
          V = modelVolume g q)

/-- The denominator is the actual finite, positive model-ball volume,
including at the upper endpoint when the model is spherical. -/
def model_volume_formulaType : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ {k : ℝ} {V : ℝ → ℝ≥0∞}, IsModelVolume n k V →
    ∀ r : ℝ, 0 < r → (0 < k → r ≤ Real.pi / Real.sqrt k) →
      (V r).toReal = (omega n).toReal * (∫ t in (0 : ℝ)..r, s k t ^ (n - 1)) ∧
      0 < (V r).toReal ∧ V r < ⊤

/-- C05.11 for every complete connected Riemannian manifold in the stated
dimension and curvature range, and for every actual model profile. -/
def bishop_gromovType : Prop :=
  ∀ {n : ℕ} {M : Type u} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S), 2 ≤ n →
    LengthMetricComplete g →
    ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ k : ℝ, RicciLowerBound g R k →
    ∀ V : ℝ → ℝ≥0∞, IsModelVolume n k V → ∀ p : M,
      (∀ r : ℝ, ballVolume g p r < ⊤) ∧
      AntitoneOn (volumeRatio g p V) (comparisonInterval k) ∧
      Tendsto (volumeRatio g p V) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      ∀ _ : 0 < k,
        let b := Real.pi / Real.sqrt k
        Tendsto (volumeRatio g p V) (𝓝[<] b) (𝓝 (volumeRatio g p V b)) ∧
        ∀ r ∈ comparisonInterval k, volumeRatio g p V b ≤ volumeRatio g p V r

end Geo0701Specs.C0511
