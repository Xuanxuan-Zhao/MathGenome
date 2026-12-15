import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.BalancedFromE
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CharacterDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.ProductDefs

namespace OrdinaryV89.SixConditionsSpec

universe v

/-- The six tests and their product, balanced, and polynomial-height extensions. -/
def sixConditionsStatement : Prop :=
  ∀ b : ArithmeticSequence, OneBounded b → Multiplicative b →
    (D b ↔ U b) ∧ (D b ↔ C b) ∧ (D b ↔ O.{v} b) ∧
    (D b ↔ M.{v} b) ∧ (D b ↔ E b) ∧ (D b ↔ J.{v} b) ∧
    (D b ↔ B b) ∧ (D b ↔ BalancedCorrelations b) ∧
    ((∀ n : ℕ, 0 < n → (b n).im = 0) → (D b ↔ EvenOrderCorrelations b)) ∧
    (D b ↔ T b) ∧ (∀ A : ℝ, 1 ≤ A → (D b ↔ DAtHeight A b))

/-- The zero sequence satisfies every test. Every affine product with (b) in
the first slot also vanishes identically, independently of the other factors. -/
def zeroConditionsStatement : Prop :=
  ∀ b : ArithmeticSequence, ZeroOnPositive b →
    D b ∧ U b ∧ C b ∧ O.{v} b ∧ M.{v} b ∧ E b ∧ J.{v} b ∧ B b ∧
    BalancedCorrelations b ∧ EvenOrderCorrelations b ∧ T b ∧
    (∀ A : ℝ, 1 ≤ A → DAtHeight A b) ∧
    (∀ (k : ℕ) (hk : 0 < k) (L : Fin k → AffineForm)
      (f : Fin k → ArithmeticSequence), f ⟨0, hk⟩ = b →
      ∀ n : ℤ, affineProduct L f n = 0)

end OrdinaryV89.SixConditionsSpec
