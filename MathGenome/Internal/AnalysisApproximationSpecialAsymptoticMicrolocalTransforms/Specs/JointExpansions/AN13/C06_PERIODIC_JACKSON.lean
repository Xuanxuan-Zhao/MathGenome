import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicError

open scoped ENNReal
namespace Specs.JointExpansions.AN13.Periodic

/-- Theorem 6.2, with one constant for finite exponents and the continuous endpoint. -/
def periodicJackson : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)] [Fact (p < ∞)],
      (∀ f : XLp ℝ p, realErrorLp p n f ≤ C * modulusLp p r f (1 / n)) ∧
      (∀ f : XLp ℂ p, complexErrorLp p n f ≤ C * modulusLp p r f (1 / n))) ∧
    (∀ f : XSup ℝ, realErrorSup n f ≤ C * modulusSup r f (1 / n)) ∧
    (∀ f : XSup ℂ, complexErrorSup n f ≤ C * modulusSup r f (1 / n))

end Specs.JointExpansions.AN13.Periodic
