import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConvolutionRules

namespace ArithmeticShiftLaws.CharASpec

open CoreSpec ConvolutionRulesSpec

/-- The four descriptions of the class in Theorem A. -/
def characterizationStatement : Prop :=
  ∀ F : ℕ → ℂ,
    (coprimeRank F < ⊤ ↔ InScalarClass F) ∧
    (coprimeRank F < ⊤ ↔ InPrimePowerConvolutionClass F) ∧
    (coprimeRank F < ⊤ ↔ InGeneratedConvolutionClass F)

/-- The common class is closed under pointwise multiplication. -/
def pointwiseMulStatement : Prop :=
  ∀ {F G : ℕ → ℂ}, InScalarClass F → InScalarClass G →
    InScalarClass (fun n => F n * G n)

/-- The zero function is in the common class, has rank zero, and has least
positive representing dimension one. -/
def zeroStatement : Prop :=
  ∀ {F : ℕ → ℂ}, EqOnPositive F 0 →
    coprimeRank F = 0 ∧ minimumDimension F = 1 ∧ InScalarClass F

end ArithmeticShiftLaws.CharASpec
