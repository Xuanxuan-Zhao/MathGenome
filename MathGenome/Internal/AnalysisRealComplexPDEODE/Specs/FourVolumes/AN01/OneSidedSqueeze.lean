import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.LittlewoodData
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.Series

open SingleVariableAnalysis
namespace Specs.FourVolumes.AN01.Littlewood

def oneSidedSqueeze : Prop :=
  ∀ (a : ℕ → ℝ) (M : ℝ) (_hM : 0 ≤ M)
    (_ha : ∀ n : ℕ, 1 ≤ n → -M ≤ (n : ℝ) * a n)
    (L U : Polynomial ℝ)
    (_hL : ∀ x ∈ Set.Icc (0 : ℝ) 1, L.eval x ≤ H x)
    (_hU : ∀ x ∈ Set.Icc (0 : ℝ) 1, H x ≤ U.eval x)
    (_hL1 : L.eval 1 = 1) (_hU1 : U.eval 1 = 1)
    (N : {N : ℕ // 0 < N})
    (qL : Summable (weightedTerm a L N)) (qU : Summable (weightedTerm a U N))
    (eL : Summable (errorTerm L N)) (eU : Summable (errorTerm U N)),
    Q a L N qL - M * E L N eL ≤ realPartialSum a N.val ∧
    realPartialSum a N.val ≤ Q a U N qU + M * E U N eU

end Specs.FourVolumes.AN01.Littlewood
