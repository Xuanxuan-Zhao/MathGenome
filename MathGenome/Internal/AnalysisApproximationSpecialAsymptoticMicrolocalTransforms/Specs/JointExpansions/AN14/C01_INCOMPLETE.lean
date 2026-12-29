import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.GammaCut
import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.C01_BETA

open Complex MeasureTheory Set
namespace JointExpansions.AN14

noncomputable def incompleteBeta (a b : ℂ) (x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x, (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1)

namespace Specs

def incompleteGamma_identities : Prop :=
  upperGamma_integrable ∧ upperGamma_entire ∧ partialGamma_add_upperGamma ∧
    upperGamma_add_one ∧ lowerGamma_add_one

def upperGamma_expansion : Prop :=
  ∀ (N : ℕ), 1 ≤ N → ∀ K : Set ℂ, IsCompact K →
    ∃ C X : ℝ, 0 < C ∧ 0 < X ∧ ∀ x : ℝ, X ≤ x → ∀ a ∈ K,
      ‖upperGamma a x - (Real.exp (-x) * (x : ℂ) ^ (a - 1)) *
        ∑ k ∈ Finset.range N, ((x : ℂ) ^ k)⁻¹ *
          ∏ j ∈ Finset.range k, (a - (j + 1 : ℂ))‖ ≤
        C * (Real.exp (-x) * x ^ (a.re - 1)) * (x ^ N)⁻¹

def incompleteBeta_identities : Prop :=
  ∀ (a b : ℂ) (x : ℝ), 0 < a.re → 0 < b.re → 0 < x → x < 1 →
    IntervalIntegrable (fun t : ℝ => (t : ℂ) ^ (a - 1) * (1 - (t : ℂ)) ^ (b - 1))
      volume 0 x ∧
    incompleteBeta a b x + incompleteBeta b a (1-x) = betaIntegral a b ∧
    incompleteBeta a b x = incompleteBeta (a+1) b x + incompleteBeta a (b+1) x ∧
    a * incompleteBeta a (b+1) x - b * incompleteBeta (a+1) b x =
      (x : ℂ) ^ a * (1 - (x : ℂ)) ^ b

end Specs
end JointExpansions.AN14
