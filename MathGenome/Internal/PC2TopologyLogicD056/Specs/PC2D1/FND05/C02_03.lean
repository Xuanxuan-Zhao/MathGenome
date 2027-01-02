import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration

namespace PC2D1.FND05.C02_03

def myhillSpec : Prop :=
  ∀ A B : Set ℕ, Enumeration.OneOne A B → Enumeration.OneOne B A →
    ∃ e : Equiv.Perm ℕ, Computable e ∧ Computable e.symm ∧ e '' A = B

end PC2D1.FND05.C02_03
