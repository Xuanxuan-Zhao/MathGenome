import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C03_BESSEL_SECOND

open scoped Real
noncomputable section
namespace JointExpansions.AN14

def farA (ν : ℝ) (k : ℕ) : ℝ :=
  (∏ j ∈ Finset.range k, (4 * ν^2 - (2 * (j : ℝ) + 1)^2)) /
    (8^k * k.factorial)

namespace Specs

def farA_type := ℝ → ℕ → ℝ

def besselK_far : Prop :=
  ∀ (a b δ : ℝ), 0 < δ → δ < π → ∀ N : ℕ, 1 ≤ N →
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ ν ∈ Set.Icc a b, ∀ z : ℂ, R ≤ ‖z‖ → |z.arg| ≤ π - δ →
        ∃ r : ℂ, ‖r‖ ≤ C / ‖z‖^N ∧
          besselK ν z = ((π : ℂ) / (2*z)) ^ (1/2 : ℂ) * Complex.exp (-z) *
            ((∑ k ∈ Finset.range N, (farA ν k : ℂ) / z^k) + r)

end Specs
end JointExpansions.AN14
