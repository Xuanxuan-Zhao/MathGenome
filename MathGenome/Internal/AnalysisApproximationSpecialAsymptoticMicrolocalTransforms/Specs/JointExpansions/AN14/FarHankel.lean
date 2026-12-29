import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FarK

open Complex
open scoped Real
namespace JointExpansions.AN14.Specs

def besselK_hankel : Prop :=
  ∀ (ν : ℂ) (x : ℝ), 0 < x →
    besselK ν (-I * x) = (π : ℂ) * I / 2 * exp (I * π * ν / 2) * hankelH1 ν x

def hankelH1_far : Prop :=
  ∀ (a b : ℝ) (N : ℕ), 1 ≤ N →
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ ν ∈ Set.Icc a b, ∀ x : ℝ, R ≤ x →
        ∃ r : ℂ, ‖r‖ ≤ C / x^N ∧
          let χ := x - π * ν / 2 - π / 4
          let w := (Real.sqrt (2 / (π * x)) : ℂ) * exp (I * χ) *
            ((∑ k ∈ Finset.range N, I^k * (farA ν k : ℂ) / (x : ℂ)^k) + r)
          hankelH1 ν x = w ∧ besselJ ν x = (w.re : ℂ) ∧ besselY ν x = (w.im : ℂ)

end JointExpansions.AN14.Specs
