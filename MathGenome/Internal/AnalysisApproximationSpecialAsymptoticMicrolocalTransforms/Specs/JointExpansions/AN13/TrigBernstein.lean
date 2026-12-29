import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.PeriodicError
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open MeasureTheory
open scoped ENNReal
namespace Specs.JointExpansions.AN13.Periodic

def complexTrigBernstein : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → ∀ T : XSup ℂ, T ∈ complexTrigDegree n →
    ∃ D : XSup ℂ, (∀ t : ℝ, iteratedDeriv r (fun u : ℝ => T (u : Circle)) t = D (t : Circle)) ∧
      ‖D‖ ≤ (10 * (n : ℝ)) ^ r * ‖T‖ ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)],
        ‖ContinuousMap.toLp p haar ℂ D‖ ≤ (10 * (n : ℝ)) ^ r * ‖ContinuousMap.toLp p haar ℂ T‖

def realTrigBernstein : Prop :=
  ∀ n r : ℕ, 1 ≤ n → 1 ≤ r → ∀ T : XSup ℝ, T ∈ realTrigDegree n →
    ∃ D : XSup ℝ, (∀ t : ℝ, iteratedDeriv r (fun u : ℝ => T (u : Circle)) t = D (t : Circle)) ∧
      ‖D‖ ≤ (10 * (n : ℝ)) ^ r * ‖T‖ ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (p < ∞)],
        ‖ContinuousMap.toLp p haar ℝ D‖ ≤ (10 * (n : ℝ)) ^ r * ‖ContinuousMap.toLp p haar ℝ T‖

end Specs.JointExpansions.AN13.Periodic
