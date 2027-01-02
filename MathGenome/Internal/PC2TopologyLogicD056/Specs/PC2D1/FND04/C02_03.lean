import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Beta

namespace PC2D1.FND04.Beta
open PC2D1.FND04.Binding

/-- A self-contraction also rules out normality. -/
def Normal (m : Lam) : Prop := ∀ n, ¬ Step m n

namespace ChurchRosserExpected

def confluence : Prop := ∀ {m n p : Lam}, Many m n → Many m p →
  ∃ q, Many n q ∧ Many p q

def churchRosser : Prop := ∀ {m n : Lam}, Zigzag m n ↔ ∃ q, Many m q ∧ Many n q

def normalUnique : Prop := ∀ {m n : Lam}, Zigzag m n → Normal m → Normal n → m.Alpha n

end ChurchRosserExpected
end PC2D1.FND04.Beta
