import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.OrdinaryClassical
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PrimitiveForms
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.PartialLog

namespace OrdinaryV89.AffineMomentsSpec

universe v

/-- An odd total exponent on a primitive form gives cancellation for the
original product, including when its input forms are proportional. -/
def oddAffineMomentsStatement : Prop :=
  ∀ {k : ℕ} (L : Fin k → AffineForm) (f : Fin k → ClassicalFactor) (e : Fin k → ℕ),
    (∀ i, 0 < e i) →
    (∃ P ∈ primitiveGroups L, Odd (groupedExponent L e P)) →
    let B : ArithmeticSequence := fun n =>
      affineProduct L (fun i m => (f i).sequence m ^ e i) (n : ℤ)
    OrdinaryClassicalSpec.ProductConclusion.{v} B ∧
      ∀ a : ArithmeticSequence, BoundedPeriodic a →
        ∀ ε : ℝ, 0 < ε → ∃ W₀ : ℝ, 2 ≤ W₀ ∧
          ∀ X W : ℝ, W₀ ≤ W → W ≤ X →
            ‖logAverage X W (fun n => a n * B n)‖ < ε ∧
            ‖LocalUniformity.logAverage X W (fun n => a n * B n)‖ < ε

end OrdinaryV89.AffineMomentsSpec
