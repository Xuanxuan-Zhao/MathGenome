import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.FarK

open scoped Real
namespace JointExpansions.AN14.Specs

def besselI_far : Prop :=
  ∀ (a b : ℝ) (N : ℕ), 1 ≤ N →
    ∃ C R : ℝ, 0 < C ∧ 0 < R ∧
      ∀ ν ∈ Set.Icc a b, ∀ x : ℝ, R ≤ x →
        ∃ r : ℂ, ‖r‖ ≤ C / x^N ∧
          besselI ν x = (↑(Real.exp x / Real.sqrt (2*π*x)) : ℂ) *
            ((∑ k ∈ Finset.range N, (-1 : ℂ)^k * farA ν k / (x : ℂ)^k) + r)

end JointExpansions.AN14.Specs
