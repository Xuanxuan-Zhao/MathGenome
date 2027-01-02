import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Enumeration
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.Oracle

namespace PC2D1.FND05.C02_02
open Enumeration

/-- Ask about the input, clear it on either branch, increment only on a no. -/
def negateProgram : Oracle.Program :=
  [.query 0 1 2, .ordinary (.dec 0 1 4), .ordinary (.dec 0 2 3),
   .ordinary (.inc 0 4), .ordinary .halt]

def SingleQueryComplement (A : Set ℕ) : Prop :=
  ∀ x, ∃ s,
    let z := Oracle.run negateProgram (Oracle.full A) (Oracle.initial x) s
    z.cfg.tag = .halted ∧ z.log = [(x, Oracle.bit A x)] ∧
      z.cfg.regs 0 = Oracle.characteristic Aᶜ x

def Claims (A : Set ℕ) : Prop :=
  OneOneComplete A ∧ ¬ DecidableSet A ∧ SingleQueryComplement A ∧ ¬ ManyOne Aᶜ A

namespace Spec
def diagonal : Prop := Claims K
def zeroInput : Prop := Claims K₀
def paired : Prop := Claims H
end Spec
end PC2D1.FND05.C02_02
