import MathGenome.Internal.RiemannianGeometry01.Specs.Geo0701.C0511

noncomputable section
open scoped ENNReal Topology
open SmoothManifolds.ModelData SmoothManifolds.AtlasData
  P202.MetricData P202.ConnectionData P202.LeviCivitaData P202.CurvatureData
  P202.CompletenessData P202.PolarComparisonData P202.BishopGromovData
  P202.PolarIntegrationData Set Filter

namespace Specs.IndexGeometry.GEO12.VolumeComparison

def relative : Prop :=
  ∀ {n : ℕ} {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g →
    ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ k : ℝ, k ≤ 0 → RicciLowerBound g R k →
    ∃ V : ℝ → ℝ≥0∞, (2 ≤ n → IsModelVolume n k V) ∧
      (∀ r : ℝ, 0 < r → 0 < (V r).toReal ∧ V r < ⊤ ∧
        (n = 0 → (V r).toReal = 1) ∧ (n = 1 → (V r).toReal = 2 * r)) ∧
      ∀ p : M, (∀ r : ℝ, ballVolume g p r < ⊤) ∧
        AntitoneOn (volumeRatio g p V) (Ioi 0) ∧
        ∀ r : ℝ, 0 < r → (ballVolume g p r).toReal ≤ (V r).toReal

/-- The half-ball factor is uniform whenever sqrt(-k) times the outer
radius is bounded. The absolute estimate absorbs the polynomial into exp. -/
def bounds : Prop :=
  ∀ (n : ℕ), ∃ A : ℝ, 0 < A ∧
  ∀ {M : Type} [TopologicalSpace M] [ConnectedSpace M]
    (S : SmoothManifold n .euclidean M) (g : RiemannianMetric S),
    LengthMetricComplete g →
    ∀ C : Connection (tangentBundle S), IsLeviCivita g C →
    ∀ R : CurvatureTensor S, RepresentsCurvature C R →
    ∀ k : ℝ, k ≤ 0 → RicciLowerBound g R k → ∀ p : M,
    ∀ r : ℝ, 0 < r →
      (ballVolume g p r).toReal ≤
        2^n * Real.exp ((n-1 : ℕ) * (Real.sqrt (-k) * r)) *
          (ballVolume g p (r/2)).toReal ∧
      (ballVolume g p r).toReal ≤
        A * Real.exp ((n : ℝ) * (1 + Real.sqrt (-k)) * r)

end Specs.IndexGeometry.GEO12.VolumeComparison
