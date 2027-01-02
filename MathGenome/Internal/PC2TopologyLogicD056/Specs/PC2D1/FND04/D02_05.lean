import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.InductionOrders
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.CantorType

namespace PC2D1.FND04.D02_05.Expected
open Arithmetic HilbertSyntax InductionOrders Ordinal

def bounded : Prop :=
  ∀ (p : Presentation) (h : p.Ordered), Proves PAX p.test → p.otp h < ε₀

def exactOrdinal : Prop := inductionOrdinal = ε₀

def fullOrder : Prop :=
  ∀ p : Presentation, (∀ i, i ∈ p.domain ↔ Cantor.Term i) →
    (∀ i j, Cantor.Term i → Cantor.Term j → (p.precedes i j ↔ Cantor.Lt i j)) →
    ¬ Proves PAX p.test

end PC2D1.FND04.D02_05.Expected
