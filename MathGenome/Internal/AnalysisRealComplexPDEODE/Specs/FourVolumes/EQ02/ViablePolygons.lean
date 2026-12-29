import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Barrier
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.EQ02.Polygons

open Set Metric
namespace FourVolumes.EQ02.Specs

def viablePolygons : Prop :=
  ∀ {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))} {x₀ : EuclideanSpace ℝ (Fin n)}
    {ρ M T ε : ℝ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    IsClosed K → x₀ ∈ K → 0 < ρ →
    (∀ z ∈ K ∩ closedBall x₀ ρ, v z ∈ nagumoCone K z ∧ ‖v z‖ ≤ M) →
    0 < T → T < ρ / (M + 1) → 0 < ε → ε < 1 →
    ∃ p : PolygonData (EuclideanSpace ℝ (Fin n)) 0 T,
      p.path 0 = x₀ ∧
      (∀ t ∈ Icc 0 T, infDist (p.path t) K ≤ (M + 1) * ε) ∧
      ∀ i : Fin p.n, ‖p.velocity i‖ ≤ M + 1 ∧
        ∃ z ∈ K ∩ closedBall x₀ ρ, ‖p.velocity i - v z‖ < ε ∧
          ∀ t ∈ Icc (p.node i.castSucc) (p.node i.succ),
            dist (p.path t) z ≤ (M + 2) * ε

end FourVolumes.EQ02.Specs
