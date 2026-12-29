import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.LittlewoodData
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace Specs.FourVolumes.AN01.Littlewood

def samplingError : Prop :=
  ∀ (δ η : ℝ), 0 < δ → δ < min b (1 - b) → 0 < η →
  ∀ P : Polynomial ℝ,
    (∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x - H x| ≤
      (if b - δ ≤ x ∧ x ≤ b + δ then 1 else 0) + 2 * η * x * (1 - x)) →
  ∀ N : {N : ℕ // 0 < N},
    let α := -Real.log (b + δ)
    let β := -Real.log (b - δ)
    0 < α ∧ ∃ h : Summable (errorTerm P N),
      E P N h ≤ (β - α) / α + 1 / (α * N.val) + 2 * η

end Specs.FourVolumes.AN01.Littlewood
