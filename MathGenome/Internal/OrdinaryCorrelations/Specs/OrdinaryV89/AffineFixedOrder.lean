import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.FormsDefs
import MathGenome.Internal.OrdinaryCorrelations.Specs.OrdinaryV89.CubesDefs

namespace OrdinaryV89.AffineFixedOrderSpec

/-- Theorem 1.2, including the identically zero factors allowed by the paper's
convention. Only the distinguished factor is tested, at the arity of the product. -/
def fixedOrderStatement : Prop :=
  ∀ (k : ℕ) (hk : 2 ≤ k) (b : Fin k → ArithmeticSequence),
    (∀ i, OneBounded (b i)) →
    (∀ i, LocalUniformity.CoprimeMultiplicative (b i)) →
    C_s k (b ⟨0, Nat.zero_lt_of_lt hk⟩) →
    ∀ L : Fin k → AffineForm, Function.Injective (fun i => (L i).ratio) →
      WeightedAffineCancellation L b

end OrdinaryV89.AffineFixedOrderSpec
