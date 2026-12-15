import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.EquivalentCriteria

open Filter
open LocalUniformity.EquivalentCriteriaSpec
open scoped Topology

namespace OrdinaryV89.LocalTaylorSpec

/-- Corollary 1.13, (iii) implies (iv). The Taylor argument applies to any
one-bounded sequence of functions. The scales are real and the convergence
in (iv) is uniform over all characters in the indicated modulus range. -/
def polynomialToTwistsStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j → ∀ (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
    (∀ m, OneBounded (f m)) →
    Tendsto X atTop atTop → Tendsto H atTop atTop →
    (∀ᶠ m in atTop, H m ≤ X m) →
    PolynomialVanishing j f X H →
    TwistVanishing false j f X H

end OrdinaryV89.LocalTaylorSpec
