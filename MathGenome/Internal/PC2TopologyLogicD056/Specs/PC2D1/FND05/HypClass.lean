import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_05
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.C05_02

namespace PC2D1.FND05.HypClass
open Lightface Oracle JumpHierarchy KBOrder SequenceTrees C05_05

def Describes (z : Base) (e d : ℕ) (x : Baire) : Prop :=
  ∃ c ∈ WO, computes e (oracle z) (characteristic (name c)) ∧
    ∀ H, Hierarchy z c H → computes d (fullJoin z H) x

namespace Expected
def DescribesType := Base → ℕ → ℕ → Baire → Prop
def indexed : Prop := ∀ z x, x ∈ HYP z ↔ ∃ e d, Describes z e d x
def nonvacuous : Prop := ∀ z e c, c ∈ WO →
  computes e (oracle z) (characteristic (name c)) → ∃! H, Hierarchy z c H
def single : Prop := ∀ z e d x y, Describes z e d x → Describes z e d y → x = y
def uniform : Prop := ∀ z, Pi11 (m := 2) (r := 1) z
  (fun a x => Describes z (a 1) (a 0) (x 0))
def coanalytic : Prop := ∀ z, Pi11 z (C05_02.reals (HYP z))
def countable : Prop := ∀ z, (HYP z).Countable
end Expected
end PC2D1.FND05.HypClass
