import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.Maximal

open MeasureTheory TopologicalSpace
open scoped ContDiff
namespace FourVolumes.AN05.D01_GRAPH

/-- AN-05 Lemma 6.2. The form degree is q+1. The product metric
measures the maximum of the three weighted L² errors. -/
def Expected.graphDensity : Prop :=
  ∀ {n q : ℕ} (Ω : Opens (Cn n)) (r φ : Cn n → ℝ),
    q + 1 ≤ n → SmoothBoundedDomain (n := n) Ω → IsDefiningFunction ∞ Ω r →
    UpToClosure 2 Ω φ →
    ∀ (v : WeightedL2 Ω φ (q+1)) (a : WeightedL2 Ω φ q) (b : WeightedL2 Ω φ (q+2)),
    (v,a) ∈ (hilbertDelBarAdjoint Ω φ q).graph →
    (v,b) ∈ (maximalDelBar Ω φ (q+1)).graph →
    ∀ ε : ℝ, 0 < ε →
    ∃ u : Cn n → AntiFiber n (q+1),
      (∀ I, UpToClosure ∞ Ω (fun z => u z I)) ∧ adjointBoundary Ω r u ∧
      ∃ hu : MemLp u 2 (weightedMeasure Ω φ),
      ∃ c : WeightedL2 Ω φ q, ∃ d : WeightedL2 Ω φ (q+2),
        (hu.toLp u,c) ∈ (hilbertDelBarAdjoint Ω φ q).graph ∧
        (hu.toLp u,d) ∈ (maximalDelBar Ω φ (q+1)).graph ∧
        dist (hu.toLp u,c,d) (v,a,b) < ε

end FourVolumes.AN05.D01_GRAPH
