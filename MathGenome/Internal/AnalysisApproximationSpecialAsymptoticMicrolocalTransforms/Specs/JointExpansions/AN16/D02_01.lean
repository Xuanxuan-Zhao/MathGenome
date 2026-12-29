import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN16.NecessaryMoments

open JointExpansions.AN19
namespace JointExpansions.AN16.D02_01.Expected

/-- The Schwartz range theorem for full oriented hyperplane data. -/
def schwartzRange : Prop :=
  ∀ {n : ℕ}, 2 ≤ n → ∀ g : Direction n → ℝ → ℂ, uniformSchwartzHyperplane g →
    ((∃! f : SchwartzMap (E n) ℂ, g = R f) ↔ hyperplaneRangeConditions g)

end JointExpansions.AN16.D02_01.Expected
