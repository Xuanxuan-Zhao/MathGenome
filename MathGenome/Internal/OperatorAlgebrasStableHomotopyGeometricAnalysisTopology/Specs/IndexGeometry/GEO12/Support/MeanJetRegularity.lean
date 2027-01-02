import MathGenome.Internal.OperatorAlgebrasStableHomotopyGeometricAnalysisTopology.Specs.IndexGeometry.GEO12.Support.MeanBounds

open IndexGeometry.GEO12 IndexGeometry.GEO12.MeanFlow IndexGeometry.GEO12.MeanBounds Set
namespace Specs.IndexGeometry.GEO12.MeanJetRegularity

def jetMultilinear : Prop :=
  ∀ {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m}
    {g : ℝ → RiemannianMetric M},
    closedMCF (Ico 0 T) F → normalParametrization (Ico 0 T) F → Induced F (Ico 0 T) g →
    ∀ t ∈ Ico 0 T, ∀ x N, LocalNormal F (Ico 0 T) t x N → ∀ k,
    ∃ A : MultilinearMap ℝ (fun _ : Fin (2+k) => Tangent M x) ℝ,
      ∀ V, A V = jet (g t) (F t) (N t) k x V

def regularity : Prop :=
  ∀ {M : Manifold} {m : ℕ} {T : ℝ} {F : ℝ → M → Ambient m}
    {g : ℝ → RiemannianMetric M} {y : ℕ → ℝ → M → ℝ},
    closedMCF (Ico 0 T) F → normalParametrization (Ico 0 T) F → Induced F (Ico 0 T) g →
    (∀ t ∈ Ico 0 T, ∀ x, (∃ N, LocalNormal F (Ico 0 T) t x N) ∧
      ∀ N, LocalNormal F (Ico 0 T) t x N → ∀ k, y k t x = energy (g t) (F t) (N t) k x) →
    (∀ k, ContinuousOn (Function.uncurry (y k)) (Ico 0 T ×ˢ univ)) ∧
    (∀ k t, t ∈ Ioo 0 T → ScalarOn M univ (y k t))

end Specs.IndexGeometry.GEO12.MeanJetRegularity
