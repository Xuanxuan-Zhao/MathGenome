import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicError

open scoped ENNReal
namespace Specs.JointExpansions.AN13.Periodic

def periodicSum : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
    (∀ f : XSup ℝ, modulusSup r f (1 / (n : ℝ)) ≤ D * (1 / (n : ℝ)) ^ r *
      ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) * realErrorSup k f) ∧
    (∀ f : XSup ℂ, modulusSup r f (1 / (n : ℝ)) ≤ D * (1 / (n : ℝ)) ^ r *
      ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) * complexErrorSup k f) ∧
    ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)],
      (∀ f : XLp ℝ p, modulusLp p r f (1 / (n : ℝ)) ≤ D * (1 / (n : ℝ)) ^ r *
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) * realErrorLp p k f) ∧
      (∀ f : XLp ℂ p, modulusLp p r f (1 / (n : ℝ)) ≤ D * (1 / (n : ℝ)) ^ r *
        ∑ k ∈ Finset.range (n + 1), ((k : ℝ) + 1) ^ (r - 1) * complexErrorLp p k f)

end Specs.JointExpansions.AN13.Periodic
