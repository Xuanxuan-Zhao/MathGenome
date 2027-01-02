import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.PartBridge

namespace PC2D1.FND05

/-- Acceptability in FND-05, Chapter 1. Equality in Part includes divergence. -/
def Acceptable (ψ : ℕ → ℕ → Part ℕ) : Prop :=
  (∀ f : ℕ → Part ℕ, Partrec f → ∃ e, ψ e = f) ∧
  Partrec₂ ψ ∧
  ∃ s : ℕ → ℕ → ℕ, Computable₂ s ∧
    ∀ e a x, ψ (s e a) x = ψ e (FND04.PairData.pairT a x)

def Acceptable.predicateType : Type := (ℕ → ℕ → Part ℕ) → Prop

end PC2D1.FND05
