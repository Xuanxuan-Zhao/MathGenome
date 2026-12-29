import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.AiryInterlace

namespace JointExpansions.AN14
open JointExpansions.AN15.Airy
open Filter Real

/-- Phase index with shift c, for the enumeration starting at one. -/
def AiryPhaseIndex (a : ℕ → ℝ) (c : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop,
    |2 * (a k) ^ (3/2 : ℝ) / 3 - (k - c) * π| ≤ C / k

def Expected.airyZeros : Prop :=
  Expected.airyLocation ∧
  ∃ a a' b b' : ℕ → ℝ,
    ZeroSequence AiReal a ∧ ZeroSequence (deriv AiReal) a' ∧
    ZeroSequence BiReal b ∧ ZeroSequence (deriv BiReal) b' ∧
    (∀ k, 1 ≤ k →
      (b k < a k ∧ a k < b (k+1)) ∧
      (a' k < a k ∧ a k < a' (k+1)) ∧
      (b k < b' k ∧ b' k < b (k+1))) ∧
    AiryPhaseIndex a (1/4) ∧ AiryPhaseIndex a' (3/4) ∧
    AiryPhaseIndex b (3/4) ∧ AiryPhaseIndex b' (1/4)

end JointExpansions.AN14
