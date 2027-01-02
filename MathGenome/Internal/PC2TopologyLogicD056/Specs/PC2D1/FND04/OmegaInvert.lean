import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.OmegaCalc

namespace PC2D1.FND04.OmegaInvert.Expected
open OmegaCalc
open scoped Classical
universe u

def invert : Prop :=
  ∀ {P : Option Progression} {r : Nat} {α : Ordinal.{u}} {Γ : Sequent}
    {C : Closed} {I : Type} {f : I → Closed}, Components true C I f →
    Deriv P r α (insert C Γ) → ∀ j : I, Deriv P r α (insert (f j) Γ)

end PC2D1.FND04.OmegaInvert.Expected
