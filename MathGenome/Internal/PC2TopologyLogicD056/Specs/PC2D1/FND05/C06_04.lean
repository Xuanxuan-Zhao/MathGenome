import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Monadic
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C06_03

namespace PC2D1.FND05.C06_04
open GraphTags
universe u

/-- Even a decision procedure required to work only on closed graph formulas
would suffice for the contradiction. -/
def binarySpec : Prop :=
  ¬ ∃ b : ℕ → Bool, Computable b ∧ ∀ p : GraphF, p.closedIn [] →
    (b p.code = true ↔
      ∃ (V : Type u) (_ : Nonempty V) (E : V → V → Prop) (a : Name → V), p.holds E a)

def boundarySpec : Prop :=
  Monadic.smallSpec.{u} ∧ Monadic.injectiveSpec ∧ Monadic.computableSpec ∧
  Monadic.algorithmSpec.{u} ∧ Function.Injective GraphF.code ∧ binarySpec.{u}

end PC2D1.FND05.C06_04
