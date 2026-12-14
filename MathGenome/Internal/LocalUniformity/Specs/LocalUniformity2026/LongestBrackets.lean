import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.InvMinimal

namespace LocalUniformity.LongestBracketsSpec

universe u v

/-- Lemma O.1. The ambient class is positive and exact. At each fixed
filtration degree, number of variables and class, the loss and length
exponents are uniform in the model, trajectory and vertical observable. -/
def horizontalStatement : Prop :=
  ∀ k r s : ℕ, 0 < s → InvMinimalSpec.HorizontalAtClass.{u,v} k r s

end LocalUniformity.LongestBracketsSpec
