import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.AckBound
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Register

namespace PC2D1.FND05.C01_05.Spec

def equations : Prop :=
  (∀ n, ack 0 n = n + 1) ∧
  (∀ m, ack (m+1) 0 = ack m 1) ∧
  (∀ m n, ack (m+1) (n+1) = ack m (ack (m+1) n)) ∧
  (∀ n, ack 1 n = n + 2) ∧ (∀ n, ack 2 n = 2*n + 3)

def total : Prop :=
  ∃ e, ∀ m n, Register.phiTuple e [m,n] = Part.some (ack m n)

def outside : Prop :=
  ¬ ∃ s : FND04.PRScheme 2, ∀ x : Fin 2 → ℕ, s.eval x = ack (x 0) (x 1)

end PC2D1.FND05.C01_05.Spec
