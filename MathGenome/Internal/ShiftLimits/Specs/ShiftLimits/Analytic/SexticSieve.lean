import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticSieveDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.SexticIdealSizes

namespace ShiftLimits.Analytic.SexticSieve.Spec

open LocalUniformity.Eisenstein
open OrdinaryV89.SexticSieveDefs.Spec (columnsValue sieveNormValue)
open OrdinaryV89.SexticIdealSizes.Spec (elementsUpTo)

/-- Appendix B, Lemma B.3, with good sixth-power-free ideal rows and columns. -/
def restrictedStatement : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ A B : ℝ, 1 ≤ A → 1 ≤ B →
        sieveNormValue S A B ≤ C * (2 * A * B) ^ ε *
          (A + B + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) +
            A ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ))

/-- Appendix B, Lemma B.3, with all nonzero lattice rows and the same columns. -/
def allRowsStatement : Prop :=
  ∀ (S : Set (Ideal Integer)), ValidExclusions ∅ S →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (A B : ℝ), 1 ≤ A → 1 ≤ B → ∀ z : columnsValue S B → ℂ,
        (∑ᶠ k : elementsUpTo A,
          ‖∑ᶠ b : columnsValue S B, z b * sexticSymbol b.val k.val‖ ^ 2) ≤
          C * (2 * A * B) ^ ε *
            ((A + B * A ^ (1 / 6 : ℝ) + A ^ (5 / 6 : ℝ) * B ^ (1 / 3 : ℝ) +
              A ^ (1 / 3 : ℝ) * B ^ (5 / 6 : ℝ)) *
              ∑ᶠ b : columnsValue S B, ‖z b‖ ^ 2)

def columnsFiniteStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (B : ℝ), (columnsValue S B).Finite

def elementRowsFiniteStatement : Prop :=
  ∀ A : ℝ, (elementsUpTo A).Finite

def emptyNormStatement : Prop :=
  ∀ (S : Set (Ideal Integer)) (A B : ℝ),
    (IsEmpty (columnsValue S A) ∨ IsEmpty (columnsValue S B)) → sieveNormValue S A B = 0

end ShiftLimits.Analytic.SexticSieve.Spec
