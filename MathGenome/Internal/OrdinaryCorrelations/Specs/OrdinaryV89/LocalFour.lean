import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.EquivalentCriteria

open Filter
open LocalUniformity (ShortAdmissible)
open LocalUniformity.EquivalentCriteriaSpec

namespace OrdinaryV89.LocalFourSpec

/-- The twist criterion implies vanishing against every fixed nilmanifold test.
The primitive restriction uses complete multiplicativity. -/
def fixedTestsStatement.{u,v} : Prop :=
  LocalUniformity.EquivalentCriteriaSpec.fixedTestsStatement.{u,v}

/-- Corollary 1.13 on real windows, including the convention that the
zero function is allowed. The nilsequence criterion here uses real coordinate
models. The fixed-test implication also holds in arbitrary model universes. -/
def equivalentCriteriaStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∀ (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
      (∀ m, OneBounded (f m)) →
      (∀ m, Multiplicative (f m) ∨ ZeroOnPositive (f m)) →
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ m in atTop, ShortAdmissible (X m) (H m)) →
        (GowersVanishing j f X H ↔ NilsequenceVanishing.{0,0} j f X H) ∧
        (GowersVanishing j f X H ↔ PolynomialVanishing j f X H) ∧
        (GowersVanishing j f X H ↔ TwistVanishing false j f X H) ∧
        ((∀ m, CompletelyMultiplicative (f m) ∨ ZeroOnPositive (f m)) →
          (GowersVanishing j f X H ↔ TwistVanishing true j f X H))

end OrdinaryV89.LocalFourSpec
