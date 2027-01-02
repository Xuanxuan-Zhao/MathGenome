import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.ColumnConstraints

namespace PC2D1.FND05.RegisterCertificate
open Register ColumnConstraints

/-- Arrival at a halt instruction precedes execution of that instruction. -/
def expected : Prop :=
  ∀ (p : Program) (R : Finset ℕ) (entry t : ℕ) (a : Registers) (z : ↥R → ℕ),
    Covers p R →
    ((∃ x : Coord p R → ℕ, constraints p R entry x ∧ x (.inl 1) = t ∧
      (∀ r : ↥R, x (.inr (.inl r)) = a r.val) ∧
      (∀ r : ↥R, x (.inr (.inr (.inl r))) = z r)) ↔
    (let c := run p (start entry a) t
     p[c.pc]? = some .halt ∧ ∀ r : ↥R, c.regs r.val = z r))

end PC2D1.FND05.RegisterCertificate
