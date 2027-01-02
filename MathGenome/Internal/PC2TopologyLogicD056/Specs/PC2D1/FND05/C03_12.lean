import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ArithmeticForcing

namespace PC2D1.FND05.C03_12.Expected
open FND04.Arithmetic Hierarchy

/-- Free numerical variables receive fixed values independently of G. -/
def addison : Prop :=
  ¬ ∃ (θ : Fm [1]) (r : ℕ → ℕ), ∀ G : Set ℕ,
    (letI := expansion G
     θ.toFOL.Realize r) ↔ ∃ a : Fm [1], defines ∅ a (unary G)

end PC2D1.FND05.C03_12.Expected
