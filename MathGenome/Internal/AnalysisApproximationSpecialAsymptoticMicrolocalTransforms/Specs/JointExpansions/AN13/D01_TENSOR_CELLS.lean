import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.Grid
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory
open scoped ENNReal
namespace JointExpansions.AN13.Grid.Expected

def tensorCells : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : Point d → E) (s L : ℝ), 0 < s → s ≤ 1 →
    (∀ x ∈ omega d, ∀ y ∈ omega d, ‖f x - f y‖ ≤ L * dist x y ^ s) →
    (∀ J : ℕ, (fullGrid d J).card = 2 ^ (J*d) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (f - gridAverage J f) p (domainMeasure d) ≤
          ENNReal.ofReal ((d : ℝ) ^ (s/2) * L * (2 : ℝ) ^ (-(J : ℝ)*s))) ∧
    (∀ n : ℕ, 0 < n → ∃ J : ℕ, (fullGrid d J).card ≤ n ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        eLpNorm (f - gridAverage J f) p (domainMeasure d) ≤
          ENNReal.ofReal ((d : ℝ) ^ (s/2) * L * (2 : ℝ) ^ s * (n : ℝ) ^ (-s/d)))

end JointExpansions.AN13.Grid.Expected
