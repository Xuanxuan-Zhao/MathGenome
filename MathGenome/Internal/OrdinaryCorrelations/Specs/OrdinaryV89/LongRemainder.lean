import MathGenome.Internal.LocalUniformity.Specs.LocalUniformity2026.Power

namespace OrdinaryV89.LongRemainderSpec

open LocalUniformity ModelSpec PrimePowersSpec

/-- The model has the original prime-power correction on smooth indices. -/
def convolutionModelStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    CoprimeMultiplicative f → ¬ ZeroOnPositive f →
    ∀ n : ℕ, 0 < n →
      model f X a n =
        dirichletConvolution (smoothCorrection (modelCutoff X) f) (complete f X a) n

/-- The full remainder is the sum of the two correction convolutions. -/
def convolutionResidualStatement : Prop :=
  ∀ (f : ArithmeticSequence) (X : ℝ) (a : ModelPair),
    CoprimeMultiplicative f → ¬ ZeroOnPositive f →
    ∀ n : ℕ, 0 < n →
      remainder f X a n =
        3 * dirichletConvolution (primePowerCorrection f) (PowerSpec.centered f X a) n +
          coefficient f X a * dirichletConvolution
            (fun d => primePowerCorrection f d - smoothCorrection (modelCutoff X) f d)
            (complete f X a) n

/-- The long twisted-sum estimate for the full remainder, including zero input. -/
def remainderLongSumsStatement : Prop := PowerSpec.remainderLongSumsStatement

end OrdinaryV89.LongRemainderSpec
