import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN05.GlobalSolve

open MeasureTheory TopologicalSpace
open scoped ContDiff
namespace FourVolumes.AN05.D01_L2.Expected

/-- Input degree q+1, including top degree. -/
def solve : Prop := GlobalSolve.Expected.solve

def continuousPSH : Prop := GlobalSolve.Expected.continuousPSH

/-- Applies to every degree-zero solution, in particular to the same
solution satisfying either estimate. Smoothness is interior. -/
def smoothRepresentative : Prop :=
  ∀ {n : ℕ} (D : Opens (Cn n)) (φ : Cn n → ℝ), ContinuousOn φ D →
    ∀ (u : WeightedL2 D φ 0) (f : WeightedL2 D φ 1),
    (u,f) ∈ maximalGraph D φ 0 →
    (∃ a : Cn n → AntiFiber n 1, ContDiffOn ℝ ∞ a D ∧ a =ᵐ[weightedMeasure D φ] ⇑f) →
    ∃ b : Cn n → AntiFiber n 0, ContDiffOn ℝ ∞ b D ∧ b =ᵐ[weightedMeasure D φ] ⇑u

end FourVolumes.AN05.D01_L2.Expected
