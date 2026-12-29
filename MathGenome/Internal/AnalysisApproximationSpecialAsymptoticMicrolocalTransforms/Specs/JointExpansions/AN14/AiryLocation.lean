import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_AIRY

namespace JointExpansions.AN14.Expected
open JointExpansions.AN15.Airy

def airyLocation : Prop :=
  (∀ z : ℂ, Ai z = 0 → z.im = 0 ∧ z.re < 0 ∧ deriv Ai z ≠ 0) ∧
  (∀ z : ℂ, deriv Ai z = 0 → z.im = 0 ∧ z.re < 0 ∧ deriv (deriv Ai) z ≠ 0) ∧
  (∀ x : ℝ, Bi x = 0 → x < 0 ∧ deriv Bi x ≠ 0) ∧
  (∀ x : ℝ, deriv Bi x = 0 → x < 0 ∧ deriv (deriv Bi) x ≠ 0) ∧
  0 < AiReal 0 ∧ deriv AiReal 0 < 0 ∧
  Bi 0 = (Real.sqrt 3 : ℂ) * Ai 0 ∧
  deriv Bi 0 = -(Real.sqrt 3 : ℂ) * deriv Ai 0 ∧
  0 < BiReal 0 ∧ 0 < deriv BiReal 0

end JointExpansions.AN14.Expected
