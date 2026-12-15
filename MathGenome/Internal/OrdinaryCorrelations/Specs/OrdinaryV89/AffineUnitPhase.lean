import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.AffineConvolutions

namespace OrdinaryV89.AffineUnitPhaseSpec

open AffineConvolutionsSpec (unitPhase)

def unitPhaseCompletelyMultiplicativeStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    CompletelyMultiplicative (unitPhase b)

def normUnitPhaseStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    ∀ n : ℕ, 0 < n → ‖unitPhase b n‖ = 1

def normSubUnitPhasePrimeStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    ∀ p : ℕ, p.Prime → ‖b p - unitPhase b p‖ = 1 - ‖b p‖

end OrdinaryV89.AffineUnitPhaseSpec
