import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.RMLogic
import Mathlib.Algebra.Order.Monoid.Canonical.Defs
import Mathlib.Order.SuccPred.Basic

namespace PC2D1.FND05.RMLogic.Order.Expected
open PC2D1.FND04 TwoSort Function
universe w

def bounded : Prop := RMLogic.Expected.bounded
def order : Prop := RMLogic.Expected.order.{w}
def bounds : Prop := RMLogic.Expected.bounds.{w}

/-- Identify the two interpreted operations used in comparisons.
The rest of the structure and the family of sets remain arbitrary. -/
def ordered : Prop :=
  ∀ {M : Type w} [A : (Arithmetic.lang []).Structure M] [Nonempty M]
    [LinearOrder M] [AddCommMonoid M] [CanonicallyOrderedAdd M]
    [SuccOrder M] [NoMaxOrder M],
  (∀ u v : M, A.funMap Arithmetic.Op.add (fun i => if i.val = 0 then u else v) = u + v) →
  (∀ u : M, A.funMap Arithmetic.Op.succ (fun _ => u) = _root_.Order.succ u) →
  ∀ (S : Set (Set M)) [Nonempty S] (d : Bool) (s t : Tm)
    (x : Nat) (a : Formula) (ρ : Nat → M) (η : Nat → S),
  let guard := fun m : M => if d then m < t.realize ρ else m ≤ t.realize ρ
  ((comparison d s t).Realize S ρ η ↔ guard (s.realize ρ)) ∧
  (x ∉ t.varFinset →
    ((boundedAll d x t a).Realize S ρ η ↔ ∀ m, guard m → a.Realize S (update ρ x m) η) ∧
    ((boundedEx d x t a).Realize S ρ η ↔ ∃ m, guard m ∧ a.Realize S (update ρ x m) η))
end PC2D1.FND05.RMLogic.Order.Expected
