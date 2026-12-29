import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicSum

open scoped ENNReal
namespace Specs.JointExpansions.AN13.Periodic

/-- Explicit big-O bounds on positive degrees and on the whole interval (0,1]. -/
def inverseRates (α : ℝ) (E : ℕ → ℝ) (ω : ℝ → ℝ) : Prop :=
  (∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 1 ≤ n → E n ≤ A * (1 / (n : ℝ)) ^ α) ↔
  (∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ω t ≤ B * t ^ α)

def periodicInverse : Prop :=
  periodicSum ∧
  ∀ r : ℕ, 1 ≤ r → ∀ α : ℝ, 0 < α → α < r →
    (∀ f : XSup ℝ, inverseRates α (fun k => realErrorSup k f) (modulusSup r f)) ∧
    (∀ f : XSup ℂ, inverseRates α (fun k => complexErrorSup k f) (modulusSup r f)) ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)],
      (∀ f : XLp ℝ p, inverseRates α (fun k => realErrorLp p k f) (modulusLp p r f)) ∧
      (∀ f : XLp ℂ p, inverseRates α (fun k => complexErrorLp p k f) (modulusLp p r f))

end Specs.JointExpansions.AN13.Periodic
