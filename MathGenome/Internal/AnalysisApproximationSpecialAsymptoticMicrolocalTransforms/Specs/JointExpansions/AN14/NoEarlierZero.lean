import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_FIRST

open Complex Filter
namespace JointExpansions.AN14.Specs

def noEarlierZero : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : ℝ, 0 < x → x ≤ Real.sqrt ((n : ℝ)^2 - 1/4) →
    besselJ n x ≠ 0

def turningOverlap : Prop :=
  ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) - (n : ℝ) ^ (1/3 : ℝ) ∧
    (n : ℝ) - (n : ℝ) ^ (1/3 : ℝ) < Real.sqrt ((n : ℝ)^2 - 1/4)

end JointExpansions.AN14.Specs
