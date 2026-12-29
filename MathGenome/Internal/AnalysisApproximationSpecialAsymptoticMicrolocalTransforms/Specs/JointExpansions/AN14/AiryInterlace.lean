import MathGenome.Internal.AnalysisApproximationSpecialAsymptoticMicrolocalTransforms.Specs.JointExpansions.AN14.AiryLocation

namespace JointExpansions.AN14
open JointExpansions.AN15.Airy
open Filter Set

def ZeroSequence (f : ℝ → ℝ) (a : ℕ → ℝ) : Prop :=
  StrictMonoOn a (Ici 1) ∧ Tendsto a atTop atTop ∧
  (∀ k, 1 ≤ k → 0 < a k) ∧
  ∀ x : ℝ, f (-x) = 0 ↔ ∃ k, 1 ≤ k ∧ a k = x

def Expected.airyInterlace : Prop :=
  ∃ a a' b b' : ℕ → ℝ,
    ZeroSequence AiReal a ∧ ZeroSequence (deriv AiReal) a' ∧
    ZeroSequence BiReal b ∧ ZeroSequence (deriv BiReal) b' ∧
    ∀ k, 1 ≤ k →
      (b k < a k ∧ a k < b (k+1)) ∧
      (a' k < a k ∧ a k < a' (k+1)) ∧
      (b k < b' k ∧ b' k < b (k+1))

end JointExpansions.AN14
