import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN13.JacobiParts

noncomputable section
open Specs.JointExpansions.AN13
namespace Specs.JointExpansions.AN14

def associatedLegendreType : Type := ℕ → ℕ → ℝ → ℝ

def associatedLegendre (n m : ℕ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^m * (1-x^2)^((m : ℝ)/2) *
    iteratedDeriv m (fun t => (legendre n).eval t) x

def associatedLegendreEquation : Prop :=
  ∀ n m : ℕ, m ≤ n → ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
    deriv (fun t => (1-t^2) * deriv (associatedLegendre n m) t) x +
      ((n : ℝ)*(n+1) - (m : ℝ)^2/(1-x^2)) * associatedLegendre n m x = 0

def associatedLegendreOrthogonal : Prop :=
  ∀ n k m : ℕ, m ≤ n → m ≤ k → n ≠ k →
    (∫ x in (-1 : ℝ)..1, associatedLegendre n m x * associatedLegendre k m x) = 0

def associatedLegendreNorm : Prop :=
  ∀ n m : ℕ, m ≤ n →
    (∫ x in (-1 : ℝ)..1, associatedLegendre n m x ^ 2) =
      2 / (2*(n : ℝ)+1) * ((n+m).factorial : ℝ) / (n-m).factorial

end Specs.JointExpansions.AN14
