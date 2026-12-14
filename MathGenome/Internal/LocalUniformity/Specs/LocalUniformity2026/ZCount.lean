import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Eis
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LocalUniformity.Eisenstein

noncomputable section

/-- Nonzero ideals in the closed norm range up to a real cutoff. -/
def idealsUpTo (Y : ℝ) : Set NonzeroIdeal :=
  {I | (idealNorm I : ℝ) ≤ Y}

namespace ZCountSpec

def finiteStatement : Prop :=
  ∀ Y : ℝ, (idealsUpTo Y).Finite

def countStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    |(Nat.card (idealsUpTo Y) : ℝ) - Real.pi / (3 * Real.sqrt 3) * Y|
      ≤ C * (1 + Real.sqrt Y)

def divisorPowerStatement : Prop :=
  ∀ (k ε : ℝ), 0 ≤ k → 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ I : NonzeroIdeal,
    (idealDivisorCount I : ℝ) ^ k ≤ C * (idealNorm I : ℝ) ^ ε

def reciprocalSumStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    (∑ᶠ I : idealsUpTo Y, ((idealNorm I.val : ℝ)⁻¹)) ≤ C * Real.log (2 + Y)

def divisorReciprocalSumStatement : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
    (∑ᶠ I : idealsUpTo Y, (idealDivisorCount I.val : ℝ) / idealNorm I.val)
      ≤ C * Real.log (2 + Y) ^ 2

end ZCountSpec
end
end LocalUniformity.Eisenstein
