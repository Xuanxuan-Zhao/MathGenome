import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaStructural

namespace PC2D1.FND04.OmegaAlpha.Expected
open OmegaCalc Arithmetic

def alpha_nnf : Prop := ∀ {d} (ρ : Nat → Term d) (a b : Fm [1]),
    a.Alpha b → nnf ρ a = nnf ρ b

end PC2D1.FND04.OmegaAlpha.Expected
