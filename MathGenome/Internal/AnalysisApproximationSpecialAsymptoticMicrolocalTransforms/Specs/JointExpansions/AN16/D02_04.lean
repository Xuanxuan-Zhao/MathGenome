import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D02_01
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.D02_03

open JointExpansions.AN19
open scoped ContDiff
namespace JointExpansions.AN16.D02_04.Expected

def compactRange : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ g : Direction n → ℝ → ℂ,
    smoothHyperplaneData g → uniformCompactHyperplane g →
    ((∃! f : E n → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ g = R f) ↔
      hyperplaneRangeConditions g) ∧
    (∀ f : E n → ℂ, ContDiff ℝ ∞ f → HasCompactSupport f → g = R f →
      ∀ K : Set (E n), IsSupportSet K →
        (∀ w : Direction n, ∀ s : ℝ, Disjoint {x | dot x w.val = s} K → g w s = 0) →
        tsupport f ⊆ K)

end JointExpansions.AN16.D02_04.Expected
