import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.TricomiIntegral
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.KummerRemainder

open Set
namespace JointExpansions.AN14.Specs

/-- Uniform error inside the principal power prefactor, valid from radius one. -/
def kummerWatson : Prop :=
  ∀ K : Set (ℂ × ℂ), IsCompact K → (∀ p ∈ K, 0 < p.1.re) →
  ∀ N : ℕ, 1 ≤ N → ∀ δ : ℝ, 0 < δ → δ < Real.pi / 2 →
  ∃ C : ℝ, 0 < C ∧ ∀ a b : ℂ, (a,b) ∈ K → ∀ z : ℂ,
    1 ≤ ‖z‖ → |z.arg| ≤ Real.pi / 2 - δ →
    ∃ e : ℂ, ‖e‖ ≤ C * ‖z‖ ^ (-(N : ℝ)) ∧
      tricomiU a b z = z ^ (-a) *
        ((∑ n ∈ Finset.range N, (-1 : ℂ)^n * rising a n * rising (1+a-b) n /
          ((n.factorial : ℂ) * z^n)) + e)

end JointExpansions.AN14.Specs
