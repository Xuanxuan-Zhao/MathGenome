import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.LegendreExterior
noncomputable section
open Polynomial Filter Topology Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN14

def ferrersQ (n : ℕ) (x : ℝ) : ℝ :=
  (legendre n).eval x / 2 * Real.log ((1+x)/(1-x)) +
    1/2 * ∫ u in (-1 : ℝ)..1, ((legendre n).eval u - (legendre n).eval x)/(x-u)

def ferrersQType : Type := ℕ → ℝ → ℝ

def legendreSecondSolutionType : Prop :=
  legendreQ_holomorphicType ∧ legendreQ_equationType ∧
  ∀ (n : ℕ) (x : ℝ), x ∈ Set.Ioo (-1 : ℝ) 1 →
    Tendsto (fun ε : ℝ => 1/2 *
      ((∫ u in (-1 : ℝ)..x-ε, (legendre n).eval u / (x-u)) +
       (∫ u in x+ε..1, (legendre n).eval u / (x-u)))) (𝓝[>] 0) (𝓝 (ferrersQ n x)) ∧
    DifferentiableAt ℝ (ferrersQ n) x ∧ DifferentiableAt ℝ (deriv (ferrersQ n)) x ∧
    (1-x^2)*deriv (deriv (ferrersQ n)) x - 2*x*deriv (ferrersQ n) x +
      n*((n : ℝ)+1)*ferrersQ n x = 0 ∧
    (legendre n).eval x * deriv (ferrersQ n) x -
      deriv (fun y => (legendre n).eval y) x * ferrersQ n x = 1/(1-x^2)
end Specs.JointExpansions.AN14
