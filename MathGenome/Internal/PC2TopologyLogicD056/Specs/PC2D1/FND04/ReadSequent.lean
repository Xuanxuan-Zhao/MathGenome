import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Sequents
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND04.Deductions

namespace PC2D1.FND04.ReadSequent
open FirstOrder FOL Sequents Deductions
universe u v
variable {L : Language.{u,v}}

def disjunction : List (Pure L) → Pure L
  | [] => .bot
  | [A] => A
  | A :: B :: xs => .disj A (disjunction (B :: xs))

def assumptions [DecidableEq (Pure L)] (Γ Δ : Finset (Pure L)) :=
  Γ ∪ Δ.image Formula.neg

namespace Expected
def lj : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {cuts : Bool}
    {Γ : Finset (Pure L)} {C : Pure L}, LJ cuts Γ C → Derives false ↑Γ C

def lk : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] {cuts : Bool}
    {Γ Δ : Finset (Pure L)}, LK cuts Γ Δ → Derives (L := L) (e := false) true ↑(assumptions Γ Δ) .bot

def reading : Prop :=
  ∀ {L : Language.{u,v}} [DecidableEq (Pure L)] (Γ Δ : Finset (Pure L))
    (xs : List (Pure L)), xs.toFinset = Δ →
    (Derives (L := L) (e := false) true ↑(assumptions Γ Δ) .bot ↔ Derives (L := L) (e := false) true ↑Γ (disjunction xs))
end Expected
end PC2D1.FND04.ReadSequent
