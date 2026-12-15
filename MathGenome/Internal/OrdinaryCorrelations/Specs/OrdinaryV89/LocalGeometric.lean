import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ArithDefs
import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.EquivalentCriteria

open Filter
open LocalUniformity (ShortAdmissible)
open LocalUniformity.EquivalentCriteriaSpec

namespace OrdinaryV89.LocalGeometricSpec

/-- Corollary 1.13 (i) and (ii), on real windows with a varying arithmetic input.
The tests range over fixed filtered real nilmanifolds and fixed observables. -/
def meanGowersIffFixedNilTestsStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∀ (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
      (∀ m, OneBounded (f m)) →
      (∀ m, Multiplicative (f m) ∨ ZeroOnPositive (f m)) →
      Tendsto X atTop atTop → Tendsto H atTop atTop →
      (∀ᶠ m in atTop, ShortAdmissible (X m) (H m)) →
      (GowersVanishing j f X H ↔ NilsequenceVanishing.{0,0} j f X H)

/-- Corollary 1.13 (ii) to (iii). The polynomial supremum allows every real
coefficient and degree strictly below the order. -/
def polynomialVanishingOfFixedNilTestsStatement : Prop :=
  ∀ (j : ℕ), 2 ≤ j →
    ∀ (f : ℕ → ArithmeticSequence) (X H : ℕ → ℝ),
      (∀ᶠ m in atTop, ShortAdmissible (X m) (H m)) →
      NilsequenceVanishing.{0,0} j f X H → PolynomialVanishing j f X H

end OrdinaryV89.LocalGeometricSpec
