import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.LittlewoodData
import MathGenome.Internal.AnalysisRealComplexPDEODE.Specs.FourVolumes.AN01.D03_01
import Mathlib.Algebra.Polynomial.Eval.Degree

open SingleVariableAnalysis Filter
open scoped Topology

namespace Specs.FourVolumes.AN01.Littlewood

/-- Use an arbitrary witness A of the real Abel sum. -/
def polynomialAbelLimit : Prop :=
  ∀ (a : ℕ → ℝ) (S : ℝ) (A : ℝ → ℝ),
    (∀ r : ℝ, 0 < r → r < 1 → RealSeriesHasSum (fun n => a n * r ^ n) (A r)) →
    Tendsto A (𝓝[<] (1 : ℝ)) (𝓝 S) →
    ∀ P : Polynomial ℝ, P.eval 0 = 0 → P.eval 1 = 1 →
    let J := (Finset.range (P.natDegree + 1)).erase 0
    (∀ (N : {N : ℕ // 0 < N}) (j : ℕ), 0 < j → t j N ∈ Set.Ioo (0 : ℝ) 1) ∧
    (∑ j ∈ J, P.coeff j) = 1 ∧
    (∀ N, RealSeriesAbsolutelyConverges (weightedTerm a P N)) ∧
    ∃ h : ∀ N, Summable (weightedTerm a P N),
      (∀ N, Q a P N (h N) = ∑ j ∈ J, P.coeff j * A (t j N)) ∧
      Tendsto (fun N => Q a P N (h N)) atTop (𝓝 S)

end Specs.FourVolumes.AN01.Littlewood
