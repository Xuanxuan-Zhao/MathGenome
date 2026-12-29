import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Weighted

open TopologicalSpace
namespace FourVolumes.AN05.Expected

def maximalProperties : Prop :=
  ∀ {n : ℕ} (Ω : Opens (Cn n)) (φ : Cn n → ℝ), ContinuousOn φ Ω →
    ∀ q : ℕ, (maximalDelBar Ω φ q).graph = maximalGraph Ω φ q ∧
      Dense ((maximalDelBar Ω φ q).domain : Set (WeightedL2 Ω φ q)) ∧
      IsClosed ((maximalDelBar Ω φ q).graph : Set (WeightedL2 Ω φ q × WeightedL2 Ω φ (q+1))) ∧
      (∀ u : (maximalDelBar Ω φ q).domain,
        maximalDelBar Ω φ q u ∈ (maximalDelBar Ω φ (q+1)).ker)

end FourVolumes.AN05.Expected
