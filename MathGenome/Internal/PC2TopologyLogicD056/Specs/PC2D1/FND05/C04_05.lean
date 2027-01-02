import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.UniformDLO
import MathGenome.Internal.PC2TopologyLogicD056.Specs.PC2D1.FND05.InsertGaps

open FirstOrder FirstOrder.Language
namespace PC2D1.FND05.C04_05
open EffectiveSyntax Presentation

inductive Fn : ℕ → Type
  | succ : Fn 1

def expanded : Language := ⟨Fn, InsertGaps.Symbol⟩

def standard : expanded.Structure ℕ where
  funMap | .succ => fun a => Nat.succ (a 0)
  RelMap | .lt => fun a => a 0 < a 1

namespace Expected
def dense : Prop := UniformDLO.Expected.uniform
def pureOrder : Prop := InsertGaps.Expected.obstruction
def successor : Prop := Nonempty (Signature expanded) ∧
  ∀ S : Signature expanded, computablyCategorical S standard
end Expected
end PC2D1.FND05.C04_05
