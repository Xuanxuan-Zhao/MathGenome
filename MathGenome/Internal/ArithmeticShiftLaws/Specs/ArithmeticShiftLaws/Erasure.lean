import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ErasureSuffices
import MathGenome.Internal.ArithmeticShiftLaws.Specs.ArithmeticShiftLaws.ConditionalLaw

open MeasureTheory
open ShiftLimits.ProcessSpec
open ShiftLimits.EntropySpec (symbolCoding)

namespace ArithmeticShiftLaws.ErasureSpecs

open ConditionalLawSpec ErasureSufficesSpecs EntropyRatesSpecs

universe u v

/-- A conditional-product witness, with a background of any universe,
implies equality of prediction and erasure entropy. -/
def Necessary : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), hasConditionalProductValue.{u,v} μ → ErasureEquality μ

/-- The finite-alphabet entropy test for stationary process laws. -/
def FiniteCriterion : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A]
    (μ : ProcessLaw A), Stationary μ →
    (hasConditionalProductValue.{u,u} μ ↔ ErasureEquality μ)

/-- On a standard Borel alphabet a refining generating sequence of one-site
quantizations tests the property. Both fields in each entropy equality use
the same quantized path. -/
def QuantizedCriterion : Prop :=
  ∀ {A : Type u} [MeasurableSpace A] [StandardBorelSpace A]
    (μ : ProcessLaw A), Stationary μ →
    ∀ {b : ℕ → ℕ+} (q : (n : ℕ) → A → Fin (b n : ℕ)), IsRefiningGenerator q →
    (hasConditionalProductValue.{u,u} μ ↔
      ∀ n, ErasureEquality (μ.map (symbolCoding (q n))))

end ArithmeticShiftLaws.ErasureSpecs
