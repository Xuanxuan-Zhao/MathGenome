import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Acceptable
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Register

namespace PC2D1.FND05.C01_06
open Register FND04.PairData

def padding (e b : ℕ) := pairT (fstT e) (pairT (sndT e) b)

namespace Spec

def specialization : Prop :=
  ∃ freeze : ℕ → ℕ → ℕ, Primrec₂ freeze ∧ Computable₂ freeze ∧
    (∀ e a, sndT (freeze e a) = 0) ∧
    ∀ e a x, phi (freeze e a) x = phi e (pairT a x)

def paddingProperties : Prop :=
  Primrec₂ padding ∧ Computable₂ padding ∧ Function.Injective (Function.uncurry padding) ∧
    ∀ e b, phi (padding e b) = phi e

def acceptable : Prop := Acceptable phi

end Spec
end PC2D1.FND05.C01_06
