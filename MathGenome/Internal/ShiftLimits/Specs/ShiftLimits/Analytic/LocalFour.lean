import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.EquivalentCriteria

open Filter
open LocalUniformity (ShortAdmissible)
open LocalUniformity.EquivalentCriteriaSpec
open OrdinaryV89 (ArithmeticSequence OneBounded Multiplicative CompletelyMultiplicative
  ZeroOnPositive)

namespace ShiftLimits.Analytic.LocalFourSpec

/-- Corollary 6.4. The nilsequence criterion includes the real coordinate models
and all fixed models in the indicated universes. The modulus and height maximum
is expressed by its uniform epsilon criterion. -/
def equivalentCriteriaStatement.{u,v} : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∀ (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
      (∀ m, OneBounded (f m)) →
      (∀ m, Multiplicative (f m) ∨ ZeroOnPositive (f m)) →
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ m in atTop, ShortAdmissible (X m) (H m)) →
        (GowersVanishing j f X H ↔
          NilsequenceVanishing.{0,0} j f X H ∧ NilsequenceVanishing.{u,v} j f X H) ∧
        (GowersVanishing j f X H ↔ PolynomialVanishing j f X H) ∧
        (GowersVanishing j f X H ↔ TwistVanishing false j f X H) ∧
        ((∀ m, CompletelyMultiplicative (f m) ∨ ZeroOnPositive (f m)) →
          (GowersVanishing j f X H ↔ TwistVanishing true j f X H))

/-- Uniform twist vanishing implies cancellation against every fixed test.
With pointwise complete multiplicativity or zero, primitive twists suffice. -/
def fixedTestsStatement.{u,v} : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∀ (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
      (∀ m, OneBounded (f m)) →
      (∀ m, Multiplicative (f m) ∨ ZeroOnPositive (f m)) →
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ m in atTop, ShortAdmissible (X m) (H m)) →
      ∀ primitiveOnly : Bool,
        (primitiveOnly = true →
          ∀ m, CompletelyMultiplicative (f m) ∨ ZeroOnPositive (f m)) →
        TwistVanishing primitiveOnly j f X H → NilsequenceVanishing.{u,v} j f X H

end ShiftLimits.Analytic.LocalFourSpec
