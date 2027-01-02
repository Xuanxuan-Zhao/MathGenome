import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Lightface
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C02_02

namespace PC2D1.FND05.C05_09
open Lightface Enumeration

/-- The output integer precedes the numerical parameters. -/
def Selects {m r} (P Q : Lightface.Relation (m+1) r) : Prop :=
  (∀ a x, Q a x → P a x) ∧
  ∀ (a : Numbers m) (x : Reals r),
    (∃ n, P (Fin.cons n a) x) → ∃! n, Q (Fin.cons n a) x

def haltBit (n b : ℕ) : Prop :=
  (n ∈ K ∧ b = 1) ∨ (n ∉ K ∧ b = 0)

namespace Expected
def selection : Prop := ∀ {m r} (z : Base) (P : Lightface.Relation (m+1) r),
  Pi11 z P → ∃ Q, Pi11 z Q ∧ Selects P Q

def obstruction : Prop :=
  Arithmetic (m := 2) (r := 0) none (fun a _ => haltBit (a 1) (a 0)) ∧
  (∀ n, ∃! b, haltBit n b) ∧
  ¬ ∃ f : ℕ → ℕ, Computable f ∧ ∀ n, haltBit n (f n)
end Expected
end PC2D1.FND05.C05_09
