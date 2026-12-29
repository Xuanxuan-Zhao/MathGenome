import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.LittlewoodData

namespace Specs.FourVolumes.AN01.Littlewood

def polynomialSandwich : Prop :=
  ∀ (δ η : ℝ), 0 < δ → δ < min b (1 - b) → 0 < η →
    ∃ L U : Polynomial ℝ,
      L.eval 0 = 0 ∧ L.eval 1 = 1 ∧ U.eval 0 = 0 ∧ U.eval 1 = 1 ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        L.eval x ≤ H x ∧ H x ≤ U.eval x ∧
        |L.eval x - H x| ≤ (if x ∈ Set.Icc (b - δ) (b + δ) then 1 else 0) + 2 * η * x * (1 - x) ∧
        |U.eval x - H x| ≤ (if x ∈ Set.Icc (b - δ) (b + δ) then 1 else 0) + 2 * η * x * (1 - x)

end Specs.FourVolumes.AN01.Littlewood
