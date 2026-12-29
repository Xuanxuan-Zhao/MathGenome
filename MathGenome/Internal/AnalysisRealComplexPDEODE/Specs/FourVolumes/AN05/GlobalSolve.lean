import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.SmoothSolve
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.PSH

open TopologicalSpace
namespace FourVolumes.AN05.GlobalSolve.Expected

/-- The input degree is q+1, including top degree. -/
def solve : Prop :=
  ∀ {n q : ℕ} (D : Opens (Cn n)) (φ : Cn n → ℝ),
    q + 1 ≤ n → IsPseudoconvex (D : Set (Cn n)) →
    ContDiffOn ℝ 2 φ D → (∀ z ∈ D, SmoothSolve.HessianLower φ z) →
    ∀ f : WeightedL2 D φ (q+1), (f,0) ∈ maximalGraph D φ (q+1) →
    ∃ u : WeightedL2 D φ q, (u,f) ∈ maximalGraph D φ q ∧
      ‖u‖ ^ 2 ≤ SmoothSolve.inverseEnergy f

def continuousPSH : Prop :=
  ∀ {n q : ℕ} (D : Opens (Cn n)) (ψ : Cn n → ℝ),
    q + 1 ≤ n → IsPseudoconvex (D : Set (Cn n)) →
    ContinuousOn ψ D → IsPlurisubharmonicOn D (fun z => (ψ z : EReal)) →
    let φ := fun z => euclideanLength z ^ 2 + ψ z
    ∀ f : WeightedL2 D φ (q+1), (f,0) ∈ maximalGraph D φ (q+1) →
    ∃ u : WeightedL2 D φ q, (u,f) ∈ maximalGraph D φ q ∧ ‖u‖ ≤ ‖f‖

end FourVolumes.AN05.GlobalSolve.Expected
