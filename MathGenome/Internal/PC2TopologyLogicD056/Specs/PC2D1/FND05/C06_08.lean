import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.FullSecondOrder
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.C06_08
open FND04.Arithmetic FullSecondOrder Enumeration
universe u

/-- The assignment supplies numerical parameters at the finitely many
free variables other than the argument variable. -/
def Arithmetical (A : Set ℕ) : Prop :=
  ∃ (a : Fm []) (x : ℕ) (ρ : ℕ → ℕ), ∀ n,
    TrueInNat a (Function.update ρ x n) ↔ n ∈ A

def Spec.validity : Prop :=
  ¬ Arithmetical {n | Valid.{u} n} ∧ ¬ CE {n | Valid.{u} n}

end PC2D1.FND05.C06_08
